"""tools/unregistered_reductions.py: the read-only scan, on a fixture main tree and fixture exports."""
import contextlib
import importlib.util
import io
import json
import os
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("unregistered_reductions", ROOT / "tools/unregistered_reductions.py")
tool = importlib.util.module_from_spec(spec)
spec.loader.exec_module(tool)

MAIN = {
    "reductions": ["Green14.W.R1.H3.R1.lean", "Green14.W.R1.H3.R1.H1.R1.lean", "mo-1.R1.lean", "README.md"],
    "proofs": ["Green14.W.R1.H3.R1.H1.R1.H1.lean", "Green14.W.R1.H3.R1.H1.R1.H4.lean", "Green14.W.R1.H3.R1.H2.lean",
               "mo-1.R1.H2.lean", "mo-2.lean", "Green14.W.R1.H3.R1.H1.R1.H4.R1.H1.lean"],
}


class Scan(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.dir = Path(self.tmp.name)
        for sub, files in MAIN.items():
            (self.dir / "main" / sub).mkdir(parents=True)
            for name in files:
                (self.dir / "main" / sub / name).write_text("-- fixture\n")

    def tearDown(self):
        self.tmp.cleanup()

    def export(self, ids, total=None, suffix=".csv"):
        path = self.dir / f"registered{suffix}"
        rows = [{"id": i, "n_total": len(ids) if total is None else total} for i in ids]
        if suffix == ".json":
            path.write_text(json.dumps(rows))
        else:
            path.write_text("id,n_total\n" + "".join(f"{r['id']},{r['n_total']}\n" for r in rows))
        return str(path)

    def run_tool(self, *args):
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            rc = tool.main(list(args))
        return rc, out.getvalue(), err.getvalue()

    def test_lists_unregistered_reductions_and_the_proofs_under_them(self):
        reg = self.export(["Green14.W.R1.H3.R1", "mo-1.R1", "other.R1"])
        rc, out, err = self.run_tool("scan", "--registered", reg, "--main", str(self.dir / "main"))
        self.assertEqual(rc, 1)
        self.assertEqual(out.splitlines(), [
            "kind\tid\tpath\tparent",
            "reduction\tGreen14.W.R1.H3.R1.H1.R1\treductions/Green14.W.R1.H3.R1.H1.R1.lean\t",
            "proof\tGreen14.W.R1.H3.R1.H1.R1.H1\tproofs/Green14.W.R1.H3.R1.H1.R1.H1.lean\tGreen14.W.R1.H3.R1.H1.R1",
            "proof\tGreen14.W.R1.H3.R1.H1.R1.H4\tproofs/Green14.W.R1.H3.R1.H1.R1.H4.lean\tGreen14.W.R1.H3.R1.H1.R1",
        ])
        self.assertIn("3 reductions on main, 2 registered, 1 unregistered, 2 proofs under them", err)

    def test_all_registered_is_exit_0_and_json_exports_work(self):
        reg = self.export(["Green14.W.R1.H3.R1", "Green14.W.R1.H3.R1.H1.R1", "mo-1.R1"], suffix=".json")
        rc, out, err = self.run_tool("scan", "--registered", reg, "--main", str(self.dir / "main"))
        self.assertEqual((rc, out.splitlines()), (0, ["kind\tid\tpath\tparent"]))

    def test_unreadable_inputs_stop_with_a_fixed_code(self):
        main = str(self.dir / "main")
        cases = [
            (self.export(["a.R1", "b.R1"], total=3), "registered_partial"),     # a cut export
            (self.export([], suffix=".json"), "registered_empty"),
            (str(self.dir / "absent.csv"), "registered_unreadable"),
        ]
        bad = self.dir / "noid.csv"
        bad.write_text("id,n_total\n,1\n")
        cases.append((str(bad), "registered_unreadable"))
        for path, code in cases:
            rc, out, err = self.run_tool("scan", "--registered", path, "--main", main)
            self.assertEqual(rc, 2, code)
            self.assertIn(f"unregistered_reductions: {code}:", err)
            self.assertEqual(out, "")
        rc, out, err = self.run_tool("scan", "--registered", self.export(["a.R1"]), "--main", str(self.dir))
        self.assertEqual(rc, 2)
        self.assertIn("main_unreadable", err)

    def test_sql_is_one_read_only_select(self):
        rc, out, err = self.run_tool("sql")
        self.assertEqual(rc, 0)
        self.assertTrue(out.startswith("SET TRANSACTION READ ONLY;"))
        self.assertEqual(out.count("SELECT"), 1)
        self.assertNotRegex(out.upper(), r"\b(INSERT|UPDATE|DELETE|DROP|ALTER|GRANT)\b")


if __name__ == "__main__":
    unittest.main()
