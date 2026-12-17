"""Exercise the verification tracker without modifying the project or running Lake."""
from contextlib import redirect_stdout
import io
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import modules as m


class TrackerTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.topics, cls.checks = m.catalogue()
        cls.baseline = m.fingerprints(cls.checks)

    def edits(self, filename):
        read = Path.read_bytes

        def simulate(path):
            return read(path) + (b"\n" if path.name == filename else b"")

        with patch.object(Path, "read_bytes", simulate):
            now = m.fingerprints(self.checks)
        return {k for k in now if now[k] != self.baseline[k]}

    def test_proof_changes_reopen_dependent_targets(self):
        changed = self.edits("PrimePositionFlatTail.lean")
        self.assertEqual(changed, {"M17.1", "M17.2", "M17.3", "M17.4", "M17.5", "M17.T", "all"})

    def test_shared_checker_changes_reopen_whole_modules(self):
        changed = self.edits("check-paired-discrepancies.py")
        self.assertEqual(changed, {"M15.T", "M16.T", "M17.T", "all"})

    def test_pin_changes_reopen_everything(self):
        self.assertEqual(self.edits("lean-toolchain"), set(self.checks))

    def test_incomplete_build_and_untrusted_proofs(self):
        ok = "Build completed successfully (1 jobs)"
        for log in ("", ok + "\nsorryAx", ok + "\n'bad' depends on axioms: [unproved]",
                    ok + "\nwarning: ErdosStraus/Test.lean uses 'sorry'"):
            with self.subTest(log=log), self.assertRaises(ValueError):
                m.audit(log, set())
        with self.assertRaisesRegex(ValueError, "Missing axiom reports"):
            m.audit(ok, self.checks["M17.T"].files)

    def test_attempts_preserve_failure_until_rechecked(self):
        with TemporaryDirectory(dir=m.ROOT) as directory, patch.object(m, "EVIDENCE", Path(directory)):
            def record(name, key, state):
                folder = m.EVIDENCE / name
                folder.mkdir()
                subset = self.baseline if key == "all" else {key: self.baseline[key]}
                data = {"id": key, "state": state, "fingerprints": subset}
                (folder / "result.json").write_text(json.dumps(data), encoding="utf-8")
                out = io.StringIO()
                with redirect_stdout(out):
                    m.status(self.topics, self.checks, self.baseline, "all", False)
                return {row.split()[0]: row.split()[1] for row in out.getvalue().splitlines()}

            record("01", "all", "Verified")
            failed = record("02", "M17.1", "Failed")
            self.assertEqual(failed["M17.1"], "Failed")
            self.assertEqual(failed["M17.T"], "Recheck")
            self.assertEqual(failed["all"], "Recheck")
            self.assertEqual(failed["M04.T"], "Verified")
            fixed = record("03", "M17.1", "Verified")
            self.assertEqual(fixed["M17.1"], "Verified")
            self.assertEqual(fixed["M17.T"], "Recheck")
            self.assertEqual(set(record("04", "all", "Verified").values()), {"Verified"})


if __name__ == "__main__":
    unittest.main()
