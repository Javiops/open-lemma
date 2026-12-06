import json
from pathlib import Path
import tempfile
import unittest

from check_contribution import InvalidSubmission, InfrastructureError, KERNELS, check, judge, load_submission, verify_record


class ContributionCheckTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        repo = Path(__file__).resolve().parents[1]
        self.data = json.loads((repo / "examples/contributions/refutation.json").read_bytes())

    def load(self):
        path = self.root / "manifest.json"
        path.write_text(json.dumps(self.data))
        return load_submission(path)

    def test_isolated_challenge_uses_canonical_target_and_polarity(self):
        self.data["files"][0]["content"] = "import Mathlib\n-- source supplied by the contributor"
        project = self.root / "isolated"
        module, kind, sources = self.load()
        self.assertEqual(check(project, module, kind, sources, prepare_only=True)[0], "prepared")
        package = project / "Problems" / module
        self.assertEqual((package / "Solution.lean").read_text(), sources["Solution.lean"])
        self.assertIn("solution : ¬ statement", (package / "Challenge.lean").read_text())
        self.assertEqual({f.name for f in package.iterdir()}, {"Challenge.lean", "Statement.lean", "Solution.lean"})
        config = json.loads((project / "comparator.json").read_bytes())
        self.assertEqual(config["theorem_names"], ["Problems.A2606_12880_04.solution"])
        self.assertEqual(config["permitted_axioms"], ["propext", "Quot.sound", "Classical.choice"])
        self.assertFalse((project / ".lake").exists())

    def test_rejects_reserved_file_or_import_outside_own_package(self):
        self.data["files"].append({"name": "Statement.lean", "content": "import Mathlib"})
        with self.assertRaises(InvalidSubmission):
            self.load()
        self.data["files"].pop()
        self.data["files"][0]["content"] = "import Problems.Other.Statement"
        with self.assertRaisesRegex(InvalidSubmission, "outside"):
            check(self.root / "isolated", *self.load(), prepare_only=True)

    def test_proof_on_core_statement_needs_no_mathlib(self):
        self.data.update(kind="proof", target="0000.00000-00", files=[{
            "name": "Solution.lean", "content": "import Problems.A0000_00000_00.Statement",
        }])
        project = self.root / "core"
        check(project, *self.load(), prepare_only=True)
        self.assertEqual(json.loads((project / "lake-manifest.json").read_bytes())["packages"], [])
        self.assertIn("solution : statement", (project / "Problems/A0000_00000_00/Challenge.lean").read_text())

    def test_record_digest_matches_workerd_and_binds_author_and_content(self):
        record = {"id": "6b1dc8c04cc4c314ef64d784cdc65d2fbdfbad1531c48bff682fd827ce5a1ae6",
                  "author": "integration-user", "manifest": {
                      "schemaVersion": 1, "kind": "problem", "title": "Smoke test", "summary": "Local integration",
                      "target": "", "source": {"url": "https://example.org/", "quote": "Source text"}, "files": []}}
        verify_record(record, record["id"])
        with self.assertRaises(InfrastructureError):
            verify_record({**record, "author": "someone-else"}, record["id"])
        record["manifest"]["title"] += "!"
        with self.assertRaises(InfrastructureError):
            verify_record(record, record["id"])

    def test_sandbox_and_all_kernels_required(self):
        report = {"sandboxed": True, "judgement": "accepted", "report": {
            k: {"judgement": "success"} for k in ("resolve_dependencies", "build_challenge", "export_challenge",
                                                  "build_solution", "export_solution", "compare_statements", "check_axioms")
        }}
        report["report"]["kernel_reports"] = {k: {"judgement": "success"} for k in KERNELS}
        judge(0, report)
        with self.assertRaises(InfrastructureError):
            judge(0, {**report, "sandboxed": False})
        del report["report"]["kernel_reports"]["nanoda"]
        with self.assertRaises(InfrastructureError):
            judge(0, report)
        report["judgement"] = "failure"
        report["report"]["compare_statements"] = {
            "judgement": "failure", "output": {"str": {"string": "Challenge and solution theorem statement do not match"}}
        }
        with self.assertRaises(InvalidSubmission):
            judge(1, report)
        report["report"]["build_challenge"] = {"judgement": "failure"}
        with self.assertRaises(InfrastructureError):
            judge(1, report)


if __name__ == "__main__":
    unittest.main()
