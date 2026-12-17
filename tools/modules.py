"""Build the Lean targets declared in Modules/*.lean and record reproducible checks."""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
LIB = LEAN / "ErdosStraus"
EVIDENCE = ROOT / "verification"
TRACKER = ROOT / "docs/module-tracker.md"
PINS = [LEAN / name for name in ("lakefile.toml", "lean-toolchain", "lake-manifest.json")]
IMPORT = re.compile(r"^import\s+(ErdosStraus(?:\.\w+)*)\s*$", re.M)
LABEL = re.compile(r"^-- (M\d+\.(?:\d+|T)) (.+)$", re.M)
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


@dataclass
class Check:
    title: str
    targets: list[str]
    scripts: list[Path]
    files: set[Path]
    requires: tuple[str, ...] = ()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    return path.read_text(encoding="utf-8-sig")


def local(path):
    return path.relative_to(ROOT).as_posix()


def proof_path(target):
    return LEAN.joinpath(*target.split(".")).with_suffix(".lean")


def dependencies(targets, scripts, imports):
    """Follow proof imports and the sibling checkers loaded by run_path."""
    seen = set()
    pending = [*map(proof_path, targets), *scripts]
    while pending:
        path = pending.pop()
        if path in seen:
            continue
        seen.add(path)
        if path.suffix == ".lean":
            pending.extend(imports[path])
        else:
            helpers = re.findall(r"""with_name\(["']([\w-]+\.py)["']\)""", read(path))
            pending.extend(path.with_name(name) for name in helpers)
    return seen


def prerequisites(checks, imports):
    """Label the nearest public roots encountered on each actual Lean import path."""
    owner = {}
    for key, check in checks.items():
        for name in check.targets:
            root = proof_path(name)
            require(root not in owner, f"Two submodules claim {name}")
            owner[root] = key
    for key, check in checks.items():
        queue = list(map(proof_path, check.targets))
        seen, needed = set(), set()
        while queue:
            path = queue.pop()
            if path in seen:
                continue
            seen.add(path)
            if path in owner and owner[path] != key:
                needed.add(owner[path])
            else:
                queue.extend(imports[path])
        check.requires = tuple(sorted(needed))


def catalogue():
    sources = [LEAN / "ErdosStraus.lean", *LIB.rglob("*.lean")]
    imports = {p: [proof_path(t) for t in IMPORT.findall(read(p))] for p in sources}
    topics, checks = {}, {}
    entries = imports[LIB / "ProjectAudit.lean"]
    require(entries and set(entries) == set((LIB / "Modules").glob("*.lean")),
            "Check ProjectAudit imports")
    for path in entries:
        code = read(path)
        match = re.match(r"-- (M\d+) (.+)", code)
        require(match, f"Missing topic heading in {path}")
        topic, title = match.groups()
        require(topic not in topics, f"Duplicate module ID {topic}")
        topics[topic] = title
        labels = list(LABEL.finditer(code))
        require(len(labels) > 1 and labels[-1][1] == topic + ".T", f"Missing final {topic}.T")
        require(re.search(r"^example\b", code, re.M) and "#print axioms " in code,
                f"Missing caller example or audit in {path}")
        assigned = []
        for index, label in enumerate(labels):
            key, task = label.groups()
            end = labels[index+1].start() if index+1 < len(labels) else len(code)
            block = code[label.end():end]
            require(key.startswith(topic + ".") and key not in checks, f"Invalid check {key}")
            scripts = []
            if key.endswith(".T"):
                targets = ["ErdosStraus.Modules." + path.stem]
                for name in re.findall(r"^-- check (.+)$", block, re.M):
                    require(re.fullmatch(r"(computations|structure|shifts)/[\w-]+\.py", name),
                            f"Invalid checker path {name}")
                    scripts.append(ROOT / name)
            else:
                targets = IMPORT.findall(block)
                require(targets, f"No import under {key}")
                assigned.extend(proof_path(t) for t in targets)
            checks[key] = Check(task, targets, scripts, dependencies(targets, scripts, imports))
        require(assigned == imports[path], f"Untagged import in {path}")
    prerequisites(checks, imports)
    scripts = list(dict.fromkeys(s for check in checks.values() for s in check.scripts))
    files = dependencies(["ErdosStraus"], scripts, imports)
    missing = set(sources) - files
    require(not missing, "Unreachable Lean sources " + ", ".join(map(local, missing)))
    checks["all"] = Check("Default build and all independent checks", [], scripts, files)
    return topics, checks


def fingerprints(checks):
    common = {*PINS, Path(__file__).resolve()}
    hashes = {p: sha256(p.read_bytes()).hexdigest() for p in checks["all"].files | common}
    result = {}
    for key, check in checks.items():
        inputs = {local(p): hashes[p] for p in check.files | common}
        manifest = [check.targets, list(map(local, check.scripts)), inputs]
        result[key] = sha256(json.dumps(manifest, sort_keys=True).encode()).hexdigest()
    return result


def audit(log, files):
    completed = re.search(r"Build completed successfully \((\d+) jobs\)", log)
    require(completed and "sorryAx" not in log, "Incomplete build or sorryAx")
    require(not re.search(r"^warning: .*ErdosStraus.*uses 'sorry'", log, re.M),
            "Local proof placeholder")
    reported = set()
    for name, used in re.findall(r"'([\w.']+)' depends on axioms:\s*\[([^\]]*)\]", log):
        extra = {a.strip() for a in used.split(",") if a.strip()} - ALLOWED
        require(not extra, f"{name} uses unexpected axioms {extra}")
        reported.add(name)
    reported.update(re.findall(r"'([\w.']+)' does not depend on any axioms", log))
    for path in files:
        if path.parent == LIB / "Modules":
            required = set(re.findall(r"^#print axioms (\S+)", read(path), re.M))
            require(required <= reported, f"Missing axiom reports {sorted(required - reported)}")
    return {"jobs": int(completed[1]), "audited": len(reported)}


def run(command, cwd, output):
    print("Running", " ".join(map(str, command)), flush=True)
    with output.open("wb") as stream:
        subprocess.run(command, cwd=cwd, stdout=stream, stderr=subprocess.STDOUT, check=True)


def verify(key, checks, digests):
    selected = checks[key]
    keys = [key]
    if key == "all":
        keys = list(checks)
    elif key.endswith(".T"):
        keys = [k for k in checks if k.startswith(key[:-1])]
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    folder = EVIDENCE / stamp
    folder.mkdir(parents=True)
    record = {"id": key, "started": stamp, "state": "Interrupted",
              "fingerprints": {k: digests[k] for k in keys},
              "toolchain": read(LEAN / "lean-toolchain").strip(),
              "python": sys.version.split()[0], "lake": ["build", *selected.targets],
              "pins": {p.name: sha256(p.read_bytes()).hexdigest() for p in PINS},
              "checks": list(map(local, selected.scripts))}
    report = folder / "result.json"

    def save():
        temp = report.with_suffix(".tmp")
        temp.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
        temp.replace(report)

    save()
    try:
        lake = shutil.which("lake") or Path.home() / ".elan/bin/lake.exe"
        run([lake, *record["lake"]], LEAN, folder / "lake.log")
        record.update(audit(read(folder / "lake.log"), selected.files))
        print(f"Lake passed {record['jobs']} jobs, {record['audited']} distinct axiom reports.")
        record["passed"] = []
        for path in selected.scripts:
            run([sys.executable, "-I", "-B", local(path)], ROOT, folder / (path.stem + ".log"))
            record["passed"].append(local(path))
        latest = fingerprints(catalogue()[1])
        require(all(latest[k] == digests[k] for k in keys), "Inputs changed during the run")
        record["state"] = "Verified"
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        record.update(state="Failed", error=str(error))
        print(error, file=sys.stderr)
    finally:
        record["finished"] = datetime.now(timezone.utc).isoformat()
        save()
        print(local(report))
    return record["state"] == "Verified"


def status(topics, checks, digests, focus, write):
    history = {}
    for result in sorted(EVIDENCE.glob("*/result.json")):
        run_info = json.loads(read(result))
        for key, previous in run_info["fingerprints"].items():
            state = run_info["state"] if previous == digests.get(key) else "Changed"
            if state == "Verified" or key == run_info["id"] or state == "Changed":
                history[key] = state, result
        failed = run_info["id"]
        if failed in checks and run_info["state"] != "Verified":
            roots = set(map(proof_path, checks[failed].targets))
            for other, check in checks.items():
                if other != failed and check.files & roots and other in history:
                    history[other] = "Recheck", result
    lines = ["# Module verification", "",
             "Run `./modules.ps1 status` "
             "for a fresh comparison. [Module guide](modules.md) · [Open research](research-frontiers.md)", ""]
    lines += ["The **Uses** column follows Lean imports to the nearest numbered submodules. "
              "A T row checks the combined interface and runs the linked independent scripts. "
              "Each evidence record points to the exact source fingerprints and build command.", ""]
    for topic, title in topics.items():
        whole = checks[topic + ".T"]
        entry = local(proof_path(whole.targets[0]))
        lines += [f"## {topic} · [{title}](../{entry})", "",
                  "| Check | Acceptance | Uses | Build targets or scripts | Last evidence |",
                  "| --- | --- | --- | --- | --- |"]
        for key, check in checks.items():
            if not key.startswith(topic + "."):
                continue
            state, result = history.get(key, ("Pending", None))
            if focus in ("all", topic + ".T", key):
                print(f"{key:7} {state:12} {check.title}")
            links = [f"[{name.split('.')[-1]}](../{local(proof_path(name))})"
                     for name in check.targets]
            links.extend(f"[{path.stem}](../{local(path)})" for path in check.scripts)
            evidence = f"[{state}](../{local(result)})" if result else state
            needed = ", ".join(check.requires) or "—"
            lines.append(f"| {key} | {check.title} | {needed} | {' · '.join(links)} | {evidence} |")
        lines.append("")
    state, result = history.get("all", ("Pending", None))
    if result:
        evidence = f"**Full suite** · [{state}](../{local(result)})"
        if (result.parent / "lake.log").is_file():
            evidence += f" · [Lake log](../{local(result.parent)}/lake.log)"
        lines.insert(2, evidence + "\n")
    if focus == "all":
        print(f"all     {state:12} {checks['all'].title}")
    if write:
        temp = TRACKER.with_suffix(f".{os.getpid()}.tmp")
        temp.write_text("\n".join(lines), encoding="utf-8")
        temp.replace(TRACKER)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("status", "verify"), nargs="?", default="status")
    parser.add_argument("id", nargs="?", default="all", help="e.g. M17, M17.4 or M17.T")
    args = parser.parse_args()
    topics, checks = catalogue()
    key = args.id + ".T" if args.id in topics else args.id
    if key not in checks:
        parser.error(f"Unknown check {key}. Run status to list the check IDs.")
    digests = fingerprints(checks)
    write = args.action == "verify"
    success = not write or verify(key, checks, digests)
    status(topics, checks, fingerprints(checks) if write else digests, key, write)
    return 0 if success else 1


if __name__ == "__main__":
    sys.exit(main())
