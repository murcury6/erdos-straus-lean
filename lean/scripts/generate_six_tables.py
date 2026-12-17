"""Regenerate the tables for primes 503 through 4999 using the handoff search.

The Python search locates witnesses. A fresh Lake build checks the generated
data with the same Lean kernel proofs as the distributed tables.
"""
from math import lcm, prod
from pathlib import Path
from runpy import run_path

PROJECT = Path(__file__).resolve().parents[1]
SOURCE = PROJECT.parent / "structure" / "verify-six-fresh-prime-lifts.py"
OUTPUT = PROJECT / "ErdosStraus" / "SixTables"
SEARCH = run_path(str(SOURCE))
PARENT = SEARCH["PARENT"]


def certificates(prime):
    """Record one partition per nonidentity residue, including the zero class."""
    found = {}
    check_prime = SEARCH["check_prime"]
    scope = check_prime.__globals__
    verify_base = scope["verify_base"]
    verify_row = scope["verify_row"]

    def record_base(q, terms):
        if 0 not in found:
            found[0] = (lcm(*terms), list(terms), [])
        return verify_base(q, terms)

    def record_row(q, residue, parent, inverse, terms, mask):
        selected = [d for i, d in enumerate(terms) if mask >> i & 1]
        other = [d for i, d in enumerate(terms) if not (mask >> i & 1)]
        found[residue] = (lcm(*terms), selected, other)
        return verify_row(q, residue, parent, inverse, terms, mask)

    try:
        scope["verify_base"] = record_base
        scope["verify_row"] = record_row
        check_prime(prime, PARENT)
    finally:
        scope["verify_base"] = verify_base
        scope["verify_row"] = verify_row
    return [found[(1 + PARENT * i) % prime] for i in range(1, prime)]


def encode(rows):
    digits = []
    for common, left, right in rows:
        digits.extend([len(left), common, *left, *right])
    bits = max(d.bit_length() for d in digits)
    word = 0
    for digit in reversed(digits):
        word = (word << bits) + digit
    return f"(sixChunk% {2**bits} {len(rows)} 0x{word:x})"


def declarations(q, rows):
    leaves = [encode(rows[i:i + 16]) for i in range(0, len(rows), 16)]
    while len(leaves) > 1:
        leaves = [
            "(" + leaves[i] + " ++\n      " + leaves[i + 1] + ")" if i + 1 < len(leaves)
            else leaves[i] for i in range(0, len(leaves), 2)
        ]
    return f"""
private def rows{q} : List Row :=
    {leaves[0]}

theorem prime_{q} {{n : ℕ}} (hn : 2 ≤ n) (hf : ¬ Egyptian 6 n 5)
    (hp : parent ∣ n-1) : {q} ∣ n-1 :=
  liftPrime hn hf hp rows{q} (by decide) (by decide +kernel) (by decide +kernel)
"""


def combine_proofs(proofs):
    if len(proofs) == 1:
        return proofs[0]
    cut = len(proofs) // 2
    return f"(Nat.lcm_dvd {combine_proofs(proofs[:cut])} {combine_proofs(proofs[cut:])})"


def main():
    OUTPUT.mkdir(exist_ok=True)
    groups = []
    current = []
    for q in SEARCH["primes_to"](4999):
        if q <= 499:
            continue
        current.append(q)
        if sum(current) >= 10000 or q == 503:
            groups.append(current)
            current = []
    if current:
        groups.append(current)

    for i, group in enumerate(groups):
        last = group[-1]
        # Seven dependency chains keep a clean Lake build within a desktop memory budget.
        imports = ""
        if i >= 7:
            imports += f"import ErdosStraus.SixTables.P{groups[i-7][-1]}\n"
        body = imports + "import ErdosStraus.SixCertificates\n\nnamespace ErdosStraus.Certificate.Six\n\n"
        body += "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
        for q in group:
            body += declarations(q, certificates(q))
        proof = combine_proofs([f"(prime_{q} hn hf hp)" for q in group])
        body += f"\ntheorem block_{last} {{n : ℕ}} (hn : 2 ≤ n) (hf : ¬ Egyptian 6 n 5)\n"
        body += f"    (hp : parent ∣ n-1) : {prod(group)} ∣ n-1 :=\n  {proof}\n\n"
        body += "end ErdosStraus.Certificate.Six\n"
        dest = OUTPUT / f"P{last}.lean"
        if not dest.exists() or dest.read_text(encoding="utf8") != body:
            dest.write_text(body, encoding="utf8")
        print(f"Generated through {last}", flush=True)


if __name__ == "__main__":
    main()

