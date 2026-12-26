"""Read-only scan: reductions on main that the credit store has not registered, and the proofs under them.

A step proof (proofs/<reduction>.H<k>.lean) is credited only once its reduction (reductions/<reduction>.lean) is
registered in the credit store (public.oma_reductions, Supabase Postgres; app/api/verdict registerReduction). When the
reduction file is on main but its registration is missing, every credit call for those proofs answers
step_not_registered_yet (or unknown_step), and the proofs show no credit on the site while they sit on main.

The registered ids come from Postgres the same way tools/credit_check.py reads its awards: this tool prints ONE
read-only SELECT, you run it (Supabase SQL editor and export the result as CSV, or psql:
`psql "$URL" -X -q -1 --csv -v ON_ERROR_STOP=1 -f registered.sql > registered.csv`; the file starts with SET
TRANSACTION READ ONLY, which applies inside the one transaction -1 opens), and pass the CSV (or a JSON array of the
same rows) to scan. Nothing is written anywhere.

  python3 tools/unregistered_reductions.py sql > registered.sql
  python3 tools/unregistered_reductions.py scan --registered registered.csv [--main DIR]

scan prints a TSV on stdout: kind (reduction | proof), id, path, parent (the proof's reduction id; empty for a
reduction), and the counts on stderr. --main is a checkout of main (default: the current directory); only file
names under reductions/ and proofs/ are read.

Exit codes: 0 nothing unregistered, 1 unregistered reductions found, 2 a fixed error code on stderr:
  registered_unreadable  the export cannot be read or a row has no id
  registered_partial     fewer rows than n_total (a cut export), or n_total missing or not one value
  registered_empty       no row at all (the store is never empty: an empty export is a failed read)
  main_unreadable        --main has no reductions/ directory
"""
import argparse, csv, json, os, re, sys

# lib/steps.ts STEP_RE and REDUCTION_FILE_RE
REDUCTION_FILE = re.compile(r"^(.+\.R[0-9]{1,2})\.lean$")
STEP_FILE = re.compile(r"^((.+\.R[0-9]{1,2})\.H[1-4])\.lean$")

SQL = """SET TRANSACTION READ ONLY;
-- tools/unregistered_reductions.py sql: every registered reduction id, with n_total (the same statement) so a cut
-- export is caught; READ ONLY.
SELECT r.id, count(*) OVER () AS n_total FROM public.oma_reductions r ORDER BY r.id;
"""


class ScanError(Exception):
    def __init__(self, code, msg):
        super().__init__(msg)
        self.code = code


def load_registered(path):
    """The registered reduction ids of an export of SQL (CSV with a header, or a JSON array of rows)."""
    try:
        if path.endswith(".json"):
            with open(path) as f:
                rows = json.load(f)
        else:
            with open(path, newline="") as f:
                rows = list(csv.DictReader(f))
    except (OSError, ValueError, csv.Error) as e:
        raise ScanError("registered_unreadable", f"--registered: {type(e).__name__}") from None
    if not isinstance(rows, list) or not all(isinstance(r, dict) for r in rows):
        raise ScanError("registered_unreadable", "--registered is not a list of rows")
    if not rows:
        raise ScanError("registered_empty", "--registered has no row")
    ids, totals = set(), set()
    for i, r in enumerate(rows):
        rid = r.get("id")
        if not isinstance(rid, str) or not rid.strip():
            raise ScanError("registered_unreadable", f"row {i + 1} has no id")
        ids.add(rid.strip())
        totals.add(str(r.get("n_total", "")).strip())
    if len(totals) != 1 or not next(iter(totals)).isdigit():
        raise ScanError("registered_partial", "n_total missing or not one value")
    if len(rows) != int(next(iter(totals))) or len(ids) != len(rows):
        raise ScanError("registered_partial", f"{len(rows)} rows ({len(ids)} ids), n_total {next(iter(totals))}")
    return ids


def names(directory):
    try:
        return sorted(n for n in os.listdir(directory) if os.path.isfile(os.path.join(directory, n)))
    except FileNotFoundError:
        return []
    except OSError as e:
        raise ScanError("main_unreadable", f"{directory}: {type(e).__name__}") from None


def scan(main, registered):
    """(rows, counts): rows (kind, id, path, parent), reductions first, each followed by its proofs."""
    if not os.path.isdir(os.path.join(main, "reductions")):
        raise ScanError("main_unreadable", "--main has no reductions/ directory")
    on_main = [m.group(1) for n in names(os.path.join(main, "reductions")) if (m := REDUCTION_FILE.match(n))]
    missing = sorted(r for r in on_main if r not in registered)
    wanted, under = set(missing), {}
    for n in names(os.path.join(main, "proofs")):
        m = STEP_FILE.match(n)
        if m and m.group(2) in wanted:
            under.setdefault(m.group(2), []).append((m.group(1), f"proofs/{n}"))
    rows = []
    for rid in missing:
        rows.append(("reduction", rid, f"reductions/{rid}.lean", ""))
        rows += [("proof", sid, path, rid) for sid, path in sorted(under.get(rid, []))]
    counts = dict(on_main=len(on_main), registered=len(on_main) - len(missing), unregistered=len(missing),
                  proofs=sum(len(v) for v in under.values()))
    return rows, counts


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("sql")
    p = sub.add_parser("scan")
    p.add_argument("--registered", required=True, help="the sql result: CSV with a header, or a JSON array")
    p.add_argument("--main", default=".", help="a checkout of main (default: the current directory)")
    a = ap.parse_args(argv)
    if a.cmd == "sql":
        print(SQL, end="")
        return 0
    try:
        rows, counts = scan(a.main, load_registered(a.registered))
    except ScanError as e:
        print(f"unregistered_reductions: {e.code}: {e}", file=sys.stderr)
        return 2
    print("kind\tid\tpath\tparent")
    for row in rows:
        print("\t".join(row))
    print(f"unregistered_reductions: {counts['on_main']} reductions on main, {counts['registered']} registered, "
          f"{counts['unregistered']} unregistered, {counts['proofs']} proofs under them", file=sys.stderr)
    return 1 if counts["unregistered"] else 0


if __name__ == "__main__":
    sys.exit(main())
