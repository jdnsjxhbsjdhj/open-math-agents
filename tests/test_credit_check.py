#!/usr/bin/env python3
"""tools/credit_check.py (credited exactly once, Julian 19 Dec 2026 21:09Z) against a synthetic D1 (SQLite, the real
sub_accept / sub_accept_double migrations and sub_queue / sub_receipts DDL) and a synthetic
credit store export (the rows tools/credit_check.py awards-sql selects from Supabase). Codex's four cases, which the
shadow scorecard reported as "agreement", must each come back bad; a clean window must come back clean; a missing award
whose credit is still pending is reported, not bad; a receipt first evaluated before the window but credited inside it
is checked; --mode shadow checks the would-credit side against pull request awards. Problem ids, handles, links: EXAMPLES.
Run: python3 -I tests/test_credit_check.py
"""
import csv, json, os, sqlite3, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
TOOL = os.path.join(ROOT, "tools", "credit_check.py")
SINCE = "2026-12-19T14:43:00.000Z"
IN, BEFORE = "2026-12-19T16:00:00.000Z", "2026-12-18T10:00:00.000Z"
SITE, REPO = "https://lefttosolve.com", "https://github.com/example/open-math-agents"
FAILS = []


def fail(msg):
    FAILS.append(msg)
    print(f"FAIL: {msg}", file=sys.stderr)


def d1(path, rows, landings=()):
    """rows: (seq, path, would_credit, accepted_at, credit_at or None, state, credit); state None: no sub_queue row.
    landings: (seq, path, landed_at, state, credit), with no sub_accept row."""
    con = sqlite3.connect(path)
    for migration in ("0002_sub_accept.sql", "0011_pr_ledger_c9.sql"):
        with open(os.path.join(ROOT, "migrations", "submissions", migration)) as f:
            con.executescript(f.read())
    # The store's CREATE TABLE statements, copied verbatim from ref/submitstore.ts.
    con.executescript("""CREATE TABLE IF NOT EXISTS sub_receipts (seq INTEGER PRIMARY KEY, received_at TEXT NOT NULL, handle TEXT NOT NULL, path TEXT NOT NULL,
     git_blob TEXT NOT NULL, sha256 TEXT NOT NULL, submission TEXT NOT NULL, sig_digest TEXT NOT NULL, prev_hash TEXT NOT NULL,
     entry_hash TEXT NOT NULL);""")
    con.executescript("""CREATE TABLE IF NOT EXISTS sub_queue (seq INTEGER PRIMARY KEY, submission TEXT NOT NULL, state TEXT NOT NULL,
     claim TEXT, claim_until TEXT, attempts INTEGER NOT NULL DEFAULT 0, reason TEXT, landed_sha TEXT, landed_at TEXT,
     credit TEXT, credit_due TEXT, retry_at TEXT, updated_at TEXT NOT NULL);""")

    def receipt(seq, p, at):
        submission = f"submission-{seq}"
        con.execute("""INSERT INTO sub_receipts
          (seq, received_at, handle, path, git_blob, sha256, submission, sig_digest, prev_hash, entry_hash)
          VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)""",
                    (seq, at, "example", p, "%040x" % seq, "%064x" % seq, submission, "0" * 64, "0" * 64, "0" * 64))
        return submission

    for seq, p, wc, at, cat, state, credit in rows:
        submission = receipt(seq, p, at)
        con.execute("""INSERT INTO sub_accept (seq, path, sha256, accepted_at, updated_at, would_credit, would_credit_sans_ledger)
          VALUES (?, ?, ?, ?, ?, ?, ?)""", (seq, p, "%064x" % seq, at, cat or at, wc, wc))
        if cat:
            con.execute("INSERT INTO sub_accept_double (seq, credit_at) VALUES (?, ?)", (seq, cat))
        if state is not None:
            con.execute("INSERT INTO sub_queue (seq, submission, state, credit, landed_at, updated_at) VALUES (?, ?, ?, ?, ?, ?)",
                        (seq, submission, state, credit,
                         (cat or at) if state == "landed" else None, at))
    for seq, p, at, state, credit in landings:
        submission = receipt(seq, p, IN)
        con.execute("INSERT INTO sub_queue (seq, submission, state, credit, landed_at, updated_at) VALUES (?, ?, ?, ?, ?, ?)",
                    (seq, submission, state, credit, at, IN))
    con.commit()
    con.close()


def awards_csv(path, rows, log=True, log_rows=None, full="t", marker_last=True):
    """rows: (award_id, source, problem_id, link[, created_at]); log: the export carries the award log's marker row
    (awards-sql), as psql --csv writes it: the LAST row, with log_rows (default: the rows written) and log_full_view"""
    with open(path, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["award_id", "source", "problem_id", "link", "created_at", "log_rows", "log_full_view"])
        mark = ["origin:log", "origin", "log", "", IN, str(len(rows) if log_rows is None else log_rows), full]
        if log and not marker_last:
            w.writerow(mark)
        for r in rows:
            if len(r) == 5:
                w.writerow([*r, "", ""])
            else:
                w.writerow([*r, IN, "", ""])
        if log and marker_last:
            w.writerow(mark)


def check(db, aw, mode):
    out = subprocess.run([sys.executable, "-I", TOOL, "check", "--since", SINCE, "--mode", mode, "--d1-sqlite", db,
                          "--awards", aw, "--json"], capture_output=True, text=True, timeout=60)
    rows = [json.loads(x) for x in out.stdout.splitlines() if x.strip()]
    return out.returncode, rows, out.stderr


def bad(rows):
    return sorted((r["scope"], r["path"], r["seq"]) for r in rows if r["bad"])


def rcpt(seq, path):
    return f"{SITE}/r/{seq}#{path}"


tmp = tempfile.mkdtemp()
db, aw = os.path.join(tmp, "d1.sqlite"), os.path.join(tmp, "awards.csv")

# --- live: Codex's four planted cases, each beside a clean receipt -------------------------------------------------
d1(db, [
    (1, "proofs/clean.lean", 1, IN, IN, "accepted", "ok"),        # clean: one award, its receipt's
    (2, "proofs/twice.lean", 1, IN, IN, "accepted", "ok"),        # (a) one receipt credited twice
    (3, "proofs/both.lean", 1, IN, IN, "accepted", "ok"),         # (b) a pull request AND the receipt credited
    (4, "proofs/nocredit.lean", 1, IN, IN, "landed", "ok"),       # (c) landed, credit 'ok', no award written
    (5, "proofs/pair.lean", 1, IN, IN, "accepted", "ok"),         # (d) two credited receipts for one path
    (6, "proofs/pair.lean", 1, IN, IN, "accepted", "ok"),
    (7, "proofs/refused.lean", 0, IN, None, "landed", "ok"),      # refused at acceptance, but later landed: checked
])
awards_csv(aw, [
    ("solution:1", "solution", "clean", rcpt(1, "proofs/clean.lean")),
    ("solution:2a", "solution", "twice", rcpt(2, "proofs/twice.lean")),
    ("solution:2b", "solution", "twice", rcpt(2, "proofs/twice.lean")),
    ("solution:3", "solution", "both", rcpt(3, "proofs/both.lean")),
    ("solution:3pr", "solution", "both", f"{REPO}/pull/77"),
    ("solution:5", "solution", "pair", rcpt(5, "proofs/pair.lean")),
    ("solution:6", "solution", "pair", rcpt(6, "proofs/pair.lean")),
    ("solution:7", "solution", "refused", rcpt(7, "proofs/refused.lean")),
    ("event:1", "shorter", "clean", f"{REPO}/pull/90"),            # a shorter proof: excluded on purpose
])
rc, rows, err = check(db, aw, "live")
want = [("path", "proofs/both.lean", None), ("path", "proofs/nocredit.lean", None), ("path", "proofs/pair.lean", None),
        ("path", "proofs/twice.lean", None), ("receipt", "proofs/nocredit.lean", 4), ("receipt", "proofs/twice.lean", 2)]
if rc != 1 or bad(rows) != want:
    fail(f"live, the four cases: rc {rc}, bad {bad(rows)}; {err}")
caught = {"(a) a receipt credited twice": ("receipt", "proofs/twice.lean", 2),
          "(b) a pull request and a receipt both credited for one path": ("path", "proofs/both.lean", None),
          "(c) a landed receipt with no credit": ("receipt", "proofs/nocredit.lean", 4),
          "(d) two credited receipts for one path": ("path", "proofs/pair.lean", None)}
for name, key in caught.items():
    print(("ok: caught " if key in bad(rows) else "MISSED ") + name)
    if key not in bad(rows):
        fail(f"missed {name}")
if any(r["path"] in ("proofs/clean.lean", "proofs/refused.lean") and r["bad"] for r in rows):
    fail(f"live: a clean row bad: {rows}")
if not any(r["seq"] == 7 and r["kind"] == "landing" and r["status"] == "ok" for r in rows):
    fail("live: a receipt refused at acceptance but later landed was not checked as a landing")

# --- a clean window: exit 0 --------------------------------------------------------------------------------------------
db2, aw2 = os.path.join(tmp, "d1b.sqlite"), os.path.join(tmp, "awb.csv")
d1(db2, [(1, "proofs/clean.lean", 1, IN, IN, "accepted", "ok"), (2, "statements/S.lean", 1, IN, IN, "accepted", "ok"),
         (3, "reductions/P.R1.lean", 1, IN, IN, "accepted", "ok")])
awards_csv(aw2, [("solution:1", "solution", "clean", rcpt(1, "proofs/clean.lean")),
                 ("event:9", "formalized", "S", rcpt(2, "statements/S.lean")),
                 ("reduction:P.R1", "reduction", "P.R1", rcpt(3, "reductions/P.R1.lean"))])
rc, rows, err = check(db2, aw2, "live")
if rc != 0 or bad(rows) or len(rows) != 6 or any(r.get("status") != "ok" for r in rows):
    fail(f"clean window: rc {rc}, {rows}; {err}")
else:
    print("ok: a clean window (a proof, a statement, a reduction) passes, 3 receipt rows and 3 path rows")
awards_csv(aw2, [("solution:1", "solution", "clean", rcpt(1, "proofs/clean.lean")),
                 ("event:9", "formalized", "S", rcpt(2, "statements/S.lean")),
                 ("reduction:P.R1", "reduction", "P.R1", rcpt(3, "reductions/P.R1.lean"))], log=False)
rc, rows, err = check(db2, aw2, "live")
if rc != 3 or bad(rows):
    fail(f"clean window from the award tables (no log): rc {rc}; {err}")
else:
    print("ok: the same window read from the award tables (no award log) is not proven: exit 3")

# --- pending: a missing award while the credit is owed is reported, not bad; once 'ok', bad ------------------------
db3, aw3 = os.path.join(tmp, "d1c.sqlite"), os.path.join(tmp, "awc.csv")
d1(db3, [(1, "proofs/owed.lean", 1, IN, IN, "accepted", "owed"), (2, "proofs/q.lean", 1, IN, IN, "claimed", None)])
awards_csv(aw3, [])
rc, rows, err = check(db3, aw3, "live")
if rc != 3 or not all(r.get("status") == "pending" for r in rows) or any(r["bad"] for r in rows):
    fail(f"pending: rc {rc}, {rows}")
else:
    print("ok: a missing award with the credit still owed (or the receipt still claimed) is pending: reported, exit 3, never clean")
con = sqlite3.connect(db3); con.execute("UPDATE sub_queue SET credit = 'ok' WHERE seq = 1"); con.commit(); con.close()
rc, rows, err = check(db3, aw3, "live")
if rc != 1 or ("receipt", "proofs/owed.lean", 1) not in bad(rows):
    fail(f"pending then ok: rc {rc}, {bad(rows)}")

# --- first evaluated before the window, credited inside it: checked (the scorecard dropped it) -----------------------
db4, aw4 = os.path.join(tmp, "d1d.sqlite"), os.path.join(tmp, "awd.csv")
d1(db4, [(1, "proofs/early.lean", 1, BEFORE, IN, "landed", "ok"), (2, "proofs/old.lean", 1, BEFORE, BEFORE, "landed", "ok")])
awards_csv(aw4, [])
rc, rows, err = check(db4, aw4, "live")
if [(r["scope"], r["seq"]) for r in rows] != [("path", None), ("receipt", 1)] or rc != 1:
    fail(f"early: rc {rc}, {rows}")
else:
    print("ok: a receipt first evaluated before the window and credited inside it is checked; one credited before is not")

# --- shadow: the would-credit side against the REAL awards only (no made-up award fills a gap) -------------------------
db5, aw5 = os.path.join(tmp, "d1e.sqlite"), os.path.join(tmp, "awe.csv")
d1(db5, [(1, "proofs/alone.lean", 1, IN, IN, "queued", None), (2, "proofs/prtoo.lean", 1, IN, IN, "landed", "ok"),
         (3, "proofs/landed.lean", 1, IN, IN, "landed", "ok"), (4, "proofs/two.lean", 1, IN, IN, "queued", None),
         (5, "proofs/two.lean", 1, IN, IN, "queued", None)])
awards_csv(aw5, [("solution:2", "solution", "prtoo", f"{REPO}/pull/12#proofs/prtoo.lean"),   # a [batch] pull request's file
                 ("solution:3", "solution", "landed", rcpt(3, "proofs/landed.lean"))])      # landed the normal way: its one award
rc, rows, err = check(db5, aw5, "shadow")
st = {(r["scope"], r["path"], r["seq"]): r.get("status") for r in rows}
if rc != 1 or bad(rows) != [("path", "proofs/prtoo.lean", None), ("path", "proofs/two.lean", None), ("receipt", "proofs/prtoo.lean", 2)] \
        or st.get(("receipt", "proofs/alone.lean", 1)) != "pending" or st.get(("receipt", "proofs/landed.lean", 3)) != "ok":
    fail(f"shadow: rc {rc}, {bad(rows)}, {st}; {err}")
else:
    print("ok: shadow: a would-credit receipt whose path a pull request got, and two would-credit receipts of one path, are bad; a queued one is pending; a landed one with its award is ok")

# --- the a4ebb677 review (Codex + Neon): each of these passed before (a made-up award, or real keys misread) ---------
# (1) shadow, missing: a would-credit receipt landed, credit 'ok', and no award anywhere
# (2) shadow, eligible then refused: first evaluation would credit (credit_at), a later one refused it, then rejected
# (3) shadow, first eligible inside the window (first evaluated before it): still queued, so pending, not clean
db6, aw6 = os.path.join(tmp, "d1f.sqlite"), os.path.join(tmp, "awf.csv")
d1(db6, [(1, "proofs/missing.lean", 1, IN, IN, "landed", "ok"),
         (2, "proofs/reversed.lean", 0, IN, IN, "rejected", None),
         (3, "proofs/firstin.lean", 0, BEFORE, IN, "queued", None)])
awards_csv(aw6, [])
rc, rows, err = check(db6, aw6, "shadow")
st = {(r["scope"], r["seq"] or r["path"]): r.get("status") for r in rows}
if rc != 1 or st.get(("receipt", 1)) != "bad" or st.get(("receipt", 2)) != "bad" or st.get(("receipt", 3)) != "pending":
    fail(f"review, shadow missing / reversed / first-in-window: rc {rc}, {st}; {err}")
else:
    print("ok: shadow: a missing award and an eligible-then-refused receipt are bad, one first eligible in the window is pending")
d1(os.path.join(tmp, "d1g.sqlite"), [(3, "proofs/firstin.lean", 0, BEFORE, IN, "queued", None)])
rc, rows, err = check(os.path.join(tmp, "d1g.sqlite"), aw6, "shadow")
if rc == 0:
    fail(f"review, shadow: a window with only a pending would-credit receipt passed: {rows}")
else:
    print("ok: shadow: a window whose would-credit receipt has no award yet cannot pass (exit 3)")

# (4) a reduction credited by its receipt AND by a pull request: the store's oma_reductions keeps ONE row (keyed by id,
#     on conflict do nothing), so from the tables the double is invisible; the award log has both events
db7, aw7 = os.path.join(tmp, "d1h.sqlite"), os.path.join(tmp, "awh.csv")
d1(db7, [(1, "reductions/Q.R1.lean", 1, IN, IN, "accepted", "ok")])
awards_csv(aw7, [("log:1", "reduction", "Q.R1", rcpt(1, "reductions/Q.R1.lean")),
                 ("log:2", "reduction", "Q.R1", f"{REPO}/pull/31#reductions/Q.R1.lean")])
rc, rows, err = check(db7, aw7, "live")
if rc != 1 or ("path", "reductions/Q.R1.lean", None) not in bad(rows):
    fail(f"review, reduction PR + receipt from the log: rc {rc}, {bad(rows)}; {err}")
else:
    print("ok: a reduction credited by a receipt and a pull request (two award log events) is bad")
awards_csv(aw7, [("reduction:Q.R1", "reduction", "Q.R1", rcpt(1, "reductions/Q.R1.lean"))], log=False)
rc, rows, err = check(db7, aw7, "live")
if rc == 0:
    fail("review, reduction from the tables only (one row, the double hidden) passed")
else:
    print("ok: the same from the award tables (one row) is not proven (no award log): exit %d" % rc)

# (5) a reduction's '#closed' parent credit (oma_verdict2: <the reduction's pr_url>#closed) is the parent's first solve,
#     proofs/<parent>.lean, from no receipt: with a receipt credited for that file too, the path is credited twice
db8, aw8 = os.path.join(tmp, "d1i.sqlite"), os.path.join(tmp, "awi.csv")
d1(db8, [(1, "proofs/parent.lean", 1, IN, IN, "accepted", "ok"), (2, "proofs/other.lean", 1, IN, IN, "accepted", "ok")])
awards_csv(aw8, [("log:1", "solution", "parent", rcpt(1, "proofs/parent.lean")),
                 ("log:2", "closed", "parent", f"{REPO}/pull/40#closed"),
                 ("log:3", "solution", "other", rcpt(2, "proofs/other.lean")),
                 ("log:4", "solution", "other", rcpt(7, "reductions/other.R1.lean") + "#closed")])
rc, rows, err = check(db8, aw8, "live")
if rc != 1 or bad(rows) != [("path", "proofs/other.lean", None), ("path", "proofs/parent.lean", None)]:
    fail(f"review, '#closed' parent credits: rc {rc}, {bad(rows)}; {err}")
else:
    print("ok: a '#closed' parent credit (a pull request's or a receipt's) counts for proofs/<parent>.lean: twice is bad")

# (6) an expected receipt with NO sub_queue row and no award: unknown, bad (it read as bad = NULL, i.e. clean)
db9, aw9 = os.path.join(tmp, "d1j.sqlite"), os.path.join(tmp, "awj.csv")
d1(db9, [(1, "proofs/noqueue.lean", 1, IN, IN, None, None)])
awards_csv(aw9, [])
rc, rows, err = check(db9, aw9, "live")
if rc != 1 or ("receipt", "proofs/noqueue.lean", 1) not in bad(rows) or any(r.get("status") != "unknown" for r in rows):
    fail(f"review, no sub_queue row: rc {rc}, {rows}; {err}")
else:
    print("ok: an expected receipt with no sub_queue row is unknown, counted bad")

# --- awards-sql: one read-only SELECT, limited to the expected paths' problems ----------------------------------------
out = subprocess.run([sys.executable, "-I", TOOL, "awards-sql", "--since", SINCE, "--d1-sqlite", db], capture_output=True, text=True)
sql = out.stdout
if out.returncode != 0 or not sql.startswith("SET TRANSACTION READ ONLY;") or "'twice'" not in sql or "'refused'" not in sql \
        or "public.oma_credit_awards" not in sql or "'origin'" not in sql \
        or any(w in sql.upper() for w in ("INSERT", "UPDATE ", "DELETE", "DROP", "ALTER")):
    fail(f"awards-sql: {out.returncode} {sql} {out.stderr}")
else:
    print("ok: awards-sql is one read-only SELECT over the award log, for the expected paths' problems")
out = subprocess.run([sys.executable, "-I", TOOL, "awards-sql", "--from", "tables", "--since", SINCE, "--d1-sqlite", db],
                     capture_output=True, text=True)
if out.returncode != 0 or "public.oma_reductions" not in out.stdout or "'origin'" in out.stdout:
    fail(f"awards-sql --from tables: {out.returncode} {out.stdout} {out.stderr}")

# --- --since as milliseconds on both sides (Julian, 20 Dec): a --since without seconds never drops same-minute rows ---
def check_since(db, aw, since, extra=()):
    out = subprocess.run([sys.executable, "-I", TOOL, "check", "--since", since, "--mode", "live", *extra, "--awards", aw,
                          "--json"], capture_output=True, text=True, timeout=60)
    return out.returncode, [json.loads(x) for x in out.stdout.splitlines() if x.strip()], out.stderr


def seqs(rows):
    return sorted(r["seq"] for r in rows if r["scope"] == "receipt")


dbm, awm = os.path.join(tmp, "d1m.sqlite"), os.path.join(tmp, "awm.csv")
m_times = {1: "2026-12-19T14:42:59.999Z", 2: "2026-12-19T14:43:00.000Z",
           3: "2026-12-19T14:43:05.000Z", 4: "2026-12-19T14:43:59.999Z"}
d1(dbm, [(i, f"proofs/m{i}.lean", 1, m_times[i], None, "accepted", "ok") for i in (1, 2, 3, 4)])
awards_csv(awm, [(f"log:{i}", "solution", f"m{i}", rcpt(i, f"proofs/m{i}.lean"), m_times[i]) for i in (1, 2, 3, 4)])
djson = os.path.join(tmp, "d1m.json")   # (the same rows as a wrangler --json export, unfiltered: the in-memory check's own filter)
con = sqlite3.connect(dbm); con.row_factory = sqlite3.Row
with open(djson, "w") as f:
    json.dump([{"success": True, "results": [dict(r) for r in con.execute(
        "SELECT a.seq, a.path, a.would_credit, a.accepted_at, NULL AS credit_at, q.state, q.credit, 'accept' AS kind, COUNT(*) OVER () AS n_total, 4 AS base_tables FROM sub_accept a "
        "JOIN sub_queue q ON q.seq = a.seq ORDER BY a.seq")]}], f)
con.close()
for since, want in (("2026-12-19T14:43Z", [2, 3, 4]), ("2026-12-19T14:43:05Z", [3, 4]),
                    ("2026-12-19T14:43:05.000Z", [3, 4]), ("2026-12-19T14:43:05.001Z", [4]), ("2026-12-19T14:43:5.1Z", None)):
    for src, extra in (("D1 SELECT", ["--d1-sqlite", dbm]), ("in-memory check", ["--d1-json", djson])):
        rc, rows, err = check_since(dbm, awm, since, extra)
        if want is None:
            if rc != 2 or rows:
                fail(f"since {since} ({src}): a malformed --since must stop the check (exit 2): rc {rc}; {err}")
        elif rc != 0 or seqs(rows) != want:
            fail(f"since {since} ({src}): rc {rc}, receipts {seqs(rows)} (want {want}); {err}")
print("ok: --since compared as milliseconds (minutes, seconds, ms forms), in D1's SELECT and in the in-memory check:"
      " same-minute rows are in, earlier ones out")
for since in ("2026-12-19 14:43", "2026-12-19T14:43", "2026-13-19T14:43Z", "2026-12-19T24:43Z", "yesterday", ""):
    rc, rows, err = check_since(dbm, awm, since, ["--d1-sqlite", dbm])
    if rc != 2 or rows:
        fail(f"bad --since {since!r}: rc {rc} (want 2, red); {err}")
print("ok: a bad --since is an error (exit 2), never a window")
# a D1 row whose credit time does not parse: returned by the SELECT anyway, and the check stops naming its seq
dbu = os.path.join(tmp, "d1u.sqlite")
d1(dbu, [(1, "proofs/m1.lean", 1, "2026-12-19T15:00:00.000Z", None, "accepted", "ok"),
         (8, "proofs/m2.lean", 1, "not a time", None, "accepted", "ok")])
rc, rows, err = check_since(dbu, awm, "2026-12-19T14:43Z", ["--d1-sqlite", dbu])
if rc != 2 or rows or "seq 8" not in err:
    fail(f"a D1 row with an unparsable credit time: rc {rc}, {rows}; {err}")
else:
    print("ok: a D1 row whose credit time does not parse stops the check (exit 2), its seq named")

# --- one award row credit_check cannot read: still red (exit 2), its award_id and the reason printed, nothing else ----
dbr, awr = os.path.join(tmp, "d1r.sqlite"), os.path.join(tmp, "awr.csv")
d1(dbr, [(1, "proofs/clean.lean", 1, IN, IN, "accepted", "ok")])
for bad_row, why in ((("log:77", "bogus", "clean", "https://example.invalid/PRIVATE-LINK-1"), "unknown award source"),
                     (("log:78", "solution", "clean", "https://example.invalid/r/9#notes/PRIVATE-LINK-2.txt"), "names no file")):
    awards_csv(awr, [("log:1", "solution", "clean", rcpt(1, "proofs/clean.lean")), bad_row])
    rc, rows, err = check(dbr, awr, "live")
    if rc != 2 or rows or bad_row[0] not in err or why not in err or "PRIVATE-LINK" in err or "example.invalid" in err:
        fail(f"an unreadable award row ({bad_row[0]}): rc {rc}, {rows}; {err!r}")
awards_csv(awr, [("log:1", "solution", "clean", rcpt(1, "proofs/clean.lean")), ("", "solution", "clean", "PRIVATE-LINK-3")])
rc, rows, err = check(dbr, awr, "live")
if rc != 2 or "no award_id" not in err or "PRIVATE-LINK" in err:
    fail(f"an award row without an id: rc {rc}; {err!r}")
print("ok: an award row credit_check cannot read stops the check (exit 2), printing its award_id and the reason only")

# --- review round 2, P1 1: partial D1 rows are never a false green (exit 2, d1_rows_partial) ---------------------------
dbp, awp = os.path.join(tmp, "d1p.sqlite"), os.path.join(tmp, "awp.csv")
d1(dbp, [(1, "proofs/p1.lean", 1, IN, IN, "accepted", "ok"), (2, "proofs/p2.lean", 1, IN, IN, "accepted", "ok")])
awards_csv(awp, [("log:1", "solution", "p1", rcpt(1, "proofs/p1.lean")), ("log:2", "solution", "p2", rcpt(2, "proofs/p2.lean"))])
rc, rows, err = check(dbp, awp, "live")
if rc != 0:
    fail(f"partial-rows baseline: the whole window must pass: rc {rc}; {err}")
def D1_SQL_OF(since):   # (the tool's own D1 SELECT, as `d1-sql` prints it)
    return subprocess.run([sys.executable, "-I", TOOL, "d1-sql", "--since", since], capture_output=True, text=True,
                          check=True).stdout.strip().rstrip(";")


con = sqlite3.connect(dbp); con.row_factory = sqlite3.Row
full = [dict(r) for r in con.execute(D1_SQL_OF(SINCE))]
con.close()
PARTIAL = {
    "a row without its credit_at / would_credit columns": [full[0], {k: v for k, v in full[1].items() if k not in ("credit_at", "would_credit")}],
    "a row cut from the export (n_total says 2)": [full[0]],
    "a row whose seq is text": [full[0], {**full[1], "seq": "2"}],
    "a row twice": [full[0], full[0]],
    "no n_total (an older D1_SQL)": [{k: v for k, v in r.items() if k != "n_total"} for r in full],
    "a row with a path of the wrong type": [full[0], {**full[1], "path": None}],
}
for name, data in PARTIAL.items():
    pj = os.path.join(tmp, "d1p.json")
    with open(pj, "w") as f:
        json.dump([{"success": True, "results": data}], f)
    rc, rows, err = check_since(dbp, awp, SINCE, ["--d1-json", pj])
    if rc != 2 or rows or "d1_rows_partial" not in err:
        fail(f"partial D1 rows ({name}): rc {rc} (want 2), {rows}; {err}")
print("ok: partial D1 rows (a column missing, a row cut, a seq off type, a row twice, no n_total) stop the check: exit 2")
pj = os.path.join(tmp, "d1empty.json")
with open(pj, "w") as f:
    json.dump([{"success": True, "results": []}], f)
rc, rows, err = check_since(dbp, awp, SINCE, ["--d1-json", pj])
if rc != 3 or "no expected receipt" not in err:
    fail(f"an empty D1 window must not pass: rc {rc}; {err}")
else:
    print("ok: an empty window is not proven (exit 3), never clean")

# --- review round 3, P1 1: a D1 error beside success:true, at either level, or no envelope, is never clean (exit 2) ------
# p2 credited twice: the whole window is bad; the partial result (row p1 alone, n_total 1) must never read as clean
awd = os.path.join(tmp, "awd.csv")
awards_csv(awd, [("log:1", "solution", "p1", rcpt(1, "proofs/p1.lean")), ("log:2", "solution", "p2", rcpt(2, "proofs/p2.lean")),
                 ("log:3", "solution", "p2", rcpt(2, "proofs/p2.lean"))])
pj = os.path.join(tmp, "d1w.json")
with open(pj, "w") as f:
    json.dump({"success": True, "errors": [], "messages": [], "result": [{"success": True, "results": full, "meta": {}}]}, f)
rc, rows, err = check_since(dbp, awd, SINCE, ["--d1-json", pj])
if rc != 1 or not any(r.get("status") != "ok" for r in rows):
    fail(f"envelope baseline: the whole window (the API's answer shape) must show the double credit: rc {rc}; {rows} {err}")
cut = [{**full[0], "n_total": 1}]
E = [{"code": 7500, "message": "SECRET-MSG"}]
ENVELOPES = {
    "errors beside success:true, per statement (wrangler)": [{"success": True, "errors": E, "results": cut}],
    "errors beside success:true, top level (API)": {"success": True, "errors": E, "result": [{"success": True, "results": cut}]},
    "errors beside success:true, per statement (API)": {"success": True, "errors": [], "result": [{"success": True, "errors": E, "results": cut}]},
    "errors null (API)": {"success": True, "errors": None, "result": [{"success": True, "results": cut}]},
    "no success flag (wrangler)": [{"results": cut}],
    "success false (wrangler)": [{"success": False, "results": cut}],
    "no statement success flag (API)": {"success": True, "errors": [], "result": [{"results": cut}]},
    "no top-level success flag (API)": {"errors": [], "result": [{"success": True, "results": cut}]},
    "a bare row list": cut,
    "two statements": [{"success": True, "results": cut}, {"success": True, "results": cut}],
}
for name, data in ENVELOPES.items():
    with open(pj, "w") as f:
        json.dump(data, f)
    rc, rows, err = check_since(dbp, awd, SINCE, ["--d1-json", pj])
    if rc != 2 or rows or "d1_unreadable" not in err or "SECRET-MSG" in err:
        fail(f"D1 envelope ({name}): rc {rc} (want 2, d1_unreadable, codes only), {rows}; {err}")
print("ok: a D1 error beside success:true (top level or per statement), no or a false success flag, a bare row list or two "
      "statements stop the check (exit 2, d1_unreadable), never a clean partial window")

# --- review round 3 follow-up: a view swapped in for a D1 source never reads green (exit 2, d1_rows_partial) ----------------
dbv = os.path.join(tmp, "d1v.sqlite")
d1(dbv, [(1, "proofs/p1.lean", 1, IN, IN, "accepted", "ok"), (2, "proofs/p2.lean", 1, IN, IN, "accepted", "ok")])
con = sqlite3.connect(dbv)
con.executescript("ALTER TABLE sub_accept_double RENAME TO sad_base; "
                  "CREATE VIEW sub_accept_double AS SELECT * FROM sad_base WHERE seq <> 2;")
con.commit(); con.close()
rc, rows, err = check_since(dbv, awd if os.path.exists(awd) else awp, SINCE, ["--d1-sqlite", dbv])
if rc != 2 or rows or "d1_rows_partial" not in err or "base tables" not in err:
    fail(f"a view in place of sub_accept_double must stop the check: rc {rc}; {rows} {err}")
else:
    print("ok: a view swapped in for a D1 source stops the check (exit 2, d1_rows_partial: not all base tables)")
cut_bt = [{**r, "base_tables": 3} for r in full]
pj = os.path.join(tmp, "d1bt.json")
with open(pj, "w") as f:
    json.dump([{"success": True, "results": cut_bt}], f)
rc, rows, err = check_since(dbp, awp, SINCE, ["--d1-json", pj])
if rc != 2 or "d1_rows_partial" not in err:
    fail(f"an export whose base_tables is not 4 must stop the check: rc {rc}; {err}")

# --- review round 2, P1 2: a partly visible award log never counts as complete (exit 2, award_log_incomplete) -----------
two = [("log:1", "solution", "p1", rcpt(1, "proofs/p1.lean")), ("log:2", "solution", "p2", rcpt(2, "proofs/p2.lean"))]
for name, kw, rows_in in (("a truncated export (the statement selected 3 rows, 2 arrived)", {"log_rows": 3}, two),
                          ("a cut export: the second award and nothing after it", {"log_rows": 2}, two[:1]),
                          ("a login that does not see every row (RLS)", {"full": "f"}, two),
                          ("a marker that is not the last row", {"marker_last": False}, two),
                          ("a marker without log_rows (an older awards-sql)", {"log_rows": ""}, two)):
    awards_csv(awp, rows_in, **kw)
    rc, rows, err = check(dbp, awp, "live")
    if rc != 2 or rows or "award_log_incomplete" not in err:
        fail(f"partial award log ({name}): rc {rc} (want 2), {rows}; {err}")
print("ok: a truncated, cut, partly visible or out-of-order award log export stops the check: exit 2, never complete")
awards_csv(awp, two)
with open(awp, "a", newline="") as f:
    csv.writer(f).writerow(["origin:log", "origin", "log", "", IN, "2", "t"])
rc, rows, err = check(dbp, awp, "live")
if rc != 2 or "award_log_incomplete" not in err:
    fail(f"two marker rows: rc {rc}; {err}")
aj = os.path.join(tmp, "awp.json")
with open(aj, "w") as f:
    json.dump([{"award_id": a, "source": b, "problem_id": c, "link": d} for a, b, c, d in two]
              + [{"award_id": "origin:log", "source": "origin", "problem_id": "log", "log_rows": 2, "log_full_view": True}], f)
rc, rows, err = check(dbp, aj, "live")
if rc != 0:
    fail(f"a whole award log as JSON must pass: rc {rc}; {err}")
with open(aj, "w") as f:
    json.dump([{"award_id": a, "source": b, "problem_id": c, "link": d} for a, b, c, d in two]
              + [{"award_id": "origin:log", "source": "origin", "problem_id": "log", "log_rows": 2, "log_full_view": False}], f)
rc, rows, err = check(dbp, aj, "live")
if rc != 2 or "award_log_incomplete" not in err:
    fail(f"a partly visible award log as JSON: rc {rc}; {err}")
print("ok: the award log's marker is checked in CSV and JSON exports alike (two markers, a partial view: exit 2)")
out = subprocess.run([sys.executable, "-I", TOOL, "awards-sql", "--since", SINCE, "--d1-sqlite", dbp], capture_output=True, text=True)
if out.returncode != 0 or "log_rows" not in out.stdout or "log_full_view" not in out.stdout or "relrowsecurity" not in out.stdout \
        or "ORDER BY u.log_rows IS NOT NULL, u.award_id" not in out.stdout:
    fail(f"awards-sql: the marker must carry log_rows and log_full_view, and come last: {out.stdout} {out.stderr}")
# review round 3, P1 2: a view never counts as the full log; catalog names are pg_catalog-qualified
if "c.relkind IN ('r', 'p') AND (" not in out.stdout or "FROM pg_catalog.pg_class c JOIN pg_catalog.pg_roles r" not in out.stdout \
        or " pg_policies" in out.stdout.replace("pg_catalog.pg_policies", "") or "::pg_catalog.regclass" not in out.stdout \
        or " pg_has_role(" in out.stdout or " unnest(" in out.stdout:
    fail(f"awards-sql: log_full_view must require a real table (relkind r/p) and name pg_catalog objects qualified: {out.stdout}")
else:
    print("ok: log_full_view requires a real table (relkind r or p) before any RLS branch, pg_catalog names qualified")

# --- ordinary landings (no accept row): at most one new award per receipt/path ---------------------------------------
def landing_award(i, seq, problem="ordinary", source="solution"):
    return (f"log:{i}", source, problem, rcpt(seq, f"proofs/{problem}.lean"))


ordinary = (501, "proofs/ordinary.lean", IN, "landed", "ok")
ordinary_cases = [
    ("one award", [ordinary], [landing_award(1, 501)], 0, [], "ok"),
    ("credited then requeued", [(501, "proofs/ordinary.lean", IN, "queued", "ok")],
     [landing_award(1, 501)], 0, [], "ok"),
    ("credited then rejected", [(501, "proofs/ordinary.lean", IN, "rejected", "ok")],
     [landing_award(1, 501)], 0, [], "ok"),
    ("requeued without a new award", [(501, "proofs/ordinary.lean", IN, "queued", "ok")], [], 3, [], "pending"),
    ("rejected without a new award", [(501, "proofs/ordinary.lean", IN, "rejected", "ok")], [], 0, [], "ok"),
    ("two new awards for one receipt", [ordinary], [landing_award(1, 501), landing_award(2, 501)], 1,
     [("path", "proofs/ordinary.lean", None), ("receipt", "proofs/ordinary.lean", 501)], "bad"),
    ("two new awards on one path", [ordinary, (502, *ordinary[1:])],
     [landing_award(1, 501), landing_award(2, 502)], 1, [("path", "proofs/ordinary.lean", None)], None),
    ("pending credit", [(501, "proofs/ordinary.lean", IN, "landed", "owed")], [], 3, [], "pending"),
    ("pending credit unset", [(501, "proofs/ordinary.lean", IN, "landed", None)], [], 3, [], "pending"),
    ("two owed landings before any award", [(seq, *ordinary[1:4], "owed") for seq in (501, 502)],
     [], 3, [], "pending"),
    ("no new award", [ordinary], [], 0, [], "ok"),
    ("new plus shorter", [ordinary], [landing_award(1, 501), landing_award(2, 501, source="shorter")], 0, [], "ok"),
    ("shorter only", [ordinary], [landing_award(1, 501, source="shorter")], 0, [], "ok"),
    ("shorter with original award on earlier receipt", [ordinary],
     [landing_award(1, 500), landing_award(2, 501, source="shorter")], 0, [], "ok"),
    ("two landings sharing one original award", [ordinary, (502, *ordinary[1:])],
     [landing_award(1, 501), landing_award(2, 502, source="shorter")], 0, [], "ok"),
    ("receipt plus PR", [ordinary], [landing_award(1, 501), ("log:2", "solution", "ordinary", f"{REPO}/pull/99")], 1,
     [("path", "proofs/ordinary.lean", None)], None),
    ("receipt plus closed parent", [ordinary], [landing_award(1, 501), ("log:2", "closed", "ordinary", f"{REPO}/pull/99#closed")], 1,
     [("path", "proofs/ordinary.lean", None)], None),
]
for i, (name, landings, award_rows, expected_rc, expected_bad, status) in enumerate(ordinary_cases):
    dbl, awl = os.path.join(tmp, f"landing-{i}.sqlite"), os.path.join(tmp, f"landing-{i}.csv")
    d1(dbl, [], landings)
    awards_csv(awl, award_rows)
    before_read = open(dbl, "rb").read()
    rc, rows, err = check(dbl, awl, "live")
    if rc != expected_rc or bad(rows) != expected_bad or not rows or any(r["kind"] != "landing" for r in rows) \
            or (status is not None and any(r["status"] != status for r in rows)) or open(dbl, "rb").read() != before_read:
        fail(f"ordinary landing ({name}): rc {rc}, {rows}; {err}")
    else:
        print(f"ok: ordinary landing: {name} (read-only, kind landing)")

# One receipt selected through acceptance AND landing is not counted twice. Different receipts share one path check.
dbmix, awmix = os.path.join(tmp, "mixed.sqlite"), os.path.join(tmp, "mixed.csv")
d1(dbmix, [(501, "proofs/ordinary.lean", 1, IN, IN, "landed", "ok")], [(502, *ordinary[1:])])
awards_csv(awmix, [landing_award(1, 501), landing_award(2, 502)])
rc, rows, err = check(dbmix, awmix, "live")
if rc != 1 or len(rows) != 3 or bad(rows) != [("path", "proofs/ordinary.lean", None)] \
        or {r["seq"]: r["kind"] for r in rows if r["scope"] == "receipt"} != {501: "accept", 502: "landing"} \
        or any(r["expected"] != 2 or r["kind"] != "landing" for r in rows if r["scope"] == "path"):
    fail(f"mixed accept/ordinary receipts: rc {rc}, {rows}; {err}")
else:
    print("ok: overlapping accept/landing receipt is checked once; mixed receipts share the path rule")

for owner in (501, 502):
    awards_csv(awmix, [landing_award(1, owner)])
    rc, rows, err = check(dbmix, awmix, "live")
    expected_bad = [] if owner == 501 else [("path", "proofs/ordinary.lean", None), ("receipt", "proofs/ordinary.lean", 501)]
    if rc != (0 if owner == 501 else 1) or bad(rows) != expected_bad or len(rows) != 3:
        fail(f"mixed receipts, single award owned by {owner}: rc {rc}, {rows}; {err}")
    else:
        print(f"ok: mixed receipts: acceptance still needs its own award (owner {owner})")

# Landing time, not queue updated_at or an old acceptance, selects ordinary rows. Exact lower bound is inclusive.
dbwin, awwin = os.path.join(tmp, "landing-window.sqlite"), os.path.join(tmp, "landing-window.csv")
d1(dbwin, [(506, "proofs/late.lean", 1, BEFORE, BEFORE, "landed", "ok")], [
    (501, "proofs/ordinary.lean", SINCE, "landed", "ok"),
    (502, "proofs/old.lean", BEFORE, "landed", "ok"),
    (503, "proofs/claimed.lean", IN, "claimed", None),
    (504, "proofs/refused.lean", IN, "landed", "refused"),
    (505, "proofs/accepted.lean", IN, "accepted", "ok"),
])
con = sqlite3.connect(dbwin)
con.execute("UPDATE sub_queue SET landed_at = ? WHERE seq = 506", (IN,))
con.commit(); con.close()
awards_csv(awwin, [landing_award(1, 501), landing_award(2, 506, "late")])
rc, rows, err = check(dbwin, awwin, "live")
if rc != 0 or seqs(rows) != [501, 505, 506] or any(r["kind"] != "landing" for r in rows):
    fail(f"ordinary window: rc {rc}, {rows}; {err}")
else:
    print("ok: ordinary window uses landed_at, includes its lower bound and a receipt accepted before the window")
out = subprocess.run([sys.executable, "-I", "-B", TOOL, "awards-sql", "--since", SINCE, "--d1-sqlite", dbwin],
                     capture_output=True, text=True)
if out.returncode != 0 or "'ordinary'" not in out.stdout or "'late'" not in out.stdout or "'old'" in out.stdout \
        or not out.stdout.startswith("SET TRANSACTION READ ONLY;"):
    fail(f"ordinary awards-sql paths: {out.stdout}; {out.stderr}")

# New D1 fields fail closed with existing codes. Missing/invalid landing data never silently removes an in-window row.
for i, (name, sql, values) in enumerate((
        ("missing receipt", "DELETE FROM sub_receipts WHERE seq = ?", (501,)),
        ("empty path", "UPDATE sub_receipts SET path = ? WHERE seq = 501", ("",)),
        ("non-text path", "UPDATE sub_receipts SET path = ? WHERE seq = 501", (b"proofs/ordinary.lean",)),
        ("invalid landed_at", "UPDATE sub_queue SET landed_at = ? WHERE seq = 501", ("not a time",)),
        ("missing landed_at", "UPDATE sub_queue SET landed_at = ? WHERE seq = 501", (None,)))):
    dbinvalid = os.path.join(tmp, f"landing-invalid-{i}.sqlite")
    d1(dbinvalid, [], [ordinary])
    con = sqlite3.connect(dbinvalid)
    con.execute(sql, values)
    con.commit(); con.close()
    rc, rows, err = check(dbinvalid, awwin, "live")
    if rc != 2 or rows or "d1_rows_partial" not in err or "not a time" in err:
        fail(f"invalid landing {name}: rc {rc}, {rows}; {err}")
print("ok: missing or invalid landing paths/times fail closed with d1_rows_partial")

for name, sql, code in (
        ("missing table", "DROP TABLE sub_receipts;", "d1_unreadable"),
        ("view instead of table", "ALTER TABLE sub_receipts RENAME TO receipts_base; "
         "CREATE VIEW sub_receipts AS SELECT * FROM receipts_base;", "d1_rows_partial")):
    dbsource = os.path.join(tmp, f"landing-source-{code}.sqlite")
    d1(dbsource, [], [ordinary])
    con = sqlite3.connect(dbsource)
    con.executescript(sql)
    con.commit(); con.close()
    rc, rows, err = check(dbsource, awwin, "live")
    if rc != 2 or rows or code not in err:
        fail(f"sub_receipts {name}: rc {rc}, {rows}; {err}")
print("ok: sub_receipts must exist as a base table, never a view")

con = sqlite3.connect(f"file:{dbwin}?mode=ro", uri=True)
con.row_factory = sqlite3.Row
landing_export = [dict(r) for r in con.execute(D1_SQL_OF(SINCE))]
con.close()
for name, exported in (("kind missing", [{k: v for k, v in r.items() if k != "kind"} for r in landing_export]),
                       ("kind invalid", [{**r, "kind": "unrecognized"} for r in landing_export]),
                       ("union cut", landing_export[:1])):
    export_path = os.path.join(tmp, "landing-export.json")
    with open(export_path, "w") as f:
        json.dump([{"success": True, "results": exported}], f)
    rc, rows, err = check_since(dbwin, awwin, SINCE, ["--d1-json", export_path])
    if rc != 2 or rows or "d1_rows_partial" not in err:
        fail(f"ordinary export {name}: rc {rc}, {rows}; {err}")
print("ok: partial ordinary exports and invalid/missing kind fail closed with existing codes")

# Count credited receipts in any state, with or without the optional credited_at column.
for has_credited_at in (True, False):
    dbrequeue = os.path.join(tmp, f"requeue-{has_credited_at}.sqlite")
    awrequeue = os.path.join(tmp, f"requeue-{has_credited_at}.csv")
    path = "proofs/requeued.lean"
    d1(dbrequeue, [(1, path, 1, IN, None, "accepted", "ok"),
                  (2, path, 1, IN, IN, "accepted", "ok")])
    awards_csv(awrequeue, [landing_award(1, 1, "requeued"), landing_award(2, 2, "requeued")])
    con = sqlite3.connect(dbrequeue)
    if has_credited_at:
        con.execute("ALTER TABLE sub_accept ADD COLUMN credited_at TEXT")
        con.execute("UPDATE sub_accept SET credited_at = ? WHERE seq = 1", (IN,))
    con.execute("UPDATE sub_queue SET landed_at = ? WHERE seq = 1", (IN,))
    con.commit()
    # Requeue and rejection may change eligibility without removing the previous credit or its award.
    for state in ("queued", "rejected"):
        con.execute("UPDATE sub_queue SET state = ? WHERE seq = 1", (state,))
        con.execute("UPDATE sub_accept SET would_credit = 0 WHERE seq = 1")
        con.commit()
        before_read = open(dbrequeue, "rb").read()
        rc, rows, err = check(dbrequeue, awrequeue, "live")
        paths = [r for r in rows if r["scope"] == "path"]
        if rc != 1 or seqs(rows) != [1, 2] or len(paths) != 1 or paths[0]["expected"] != 2 \
                or paths[0]["actual"] != 2 or paths[0]["status"] != "bad" \
                or open(dbrequeue, "rb").read() != before_read:
            fail(f"credited then {state}, credited_at column {has_credited_at}: rc {rc}, {rows}; {err}")
    con.close()
print("ok: credited, requeued, then rejected receipts still count on a twice-credited path; both schemas stay read-only")

# Each credit indicator independently retains a receipt; pending receipt/award rules remain unchanged.
for has_credited_at in (True, False):
    for marker in (("credited_at",) if has_credited_at else ()) + ("queue_ok", "mirror_pending", "mirror_done", "mirror_parked"):
        dbmarker = os.path.join(tmp, f"marker-{has_credited_at}-{marker}.sqlite")
        awmarker = os.path.join(tmp, f"marker-{has_credited_at}-{marker}.csv")
        path = "proofs/marked.lean"
        d1(dbmarker, [(1, path, 0, IN, None, "accepted", None)])
        con = sqlite3.connect(dbmarker)
        if has_credited_at:
            con.execute("ALTER TABLE sub_accept ADD COLUMN credited_at TEXT")
        if marker == "credited_at":
            con.execute("UPDATE sub_accept SET credited_at = ?", (IN,))
        elif marker == "queue_ok":
            con.execute("UPDATE sub_queue SET credit = 'ok'")
        else:
            con.execute("UPDATE sub_accept SET mirror_state = ?", (marker.removeprefix("mirror_"),))
        con.commit()
        kind = "landing" if marker == "queue_ok" else "accept"
        for state in ("accepted", "queued", "claimed", "landed", "rejected", "quarantined"):
            con.execute("UPDATE sub_queue SET state = ?", (state,))
            con.commit()
            awards_csv(awmarker, [landing_award(1, 1, "marked")])
            rc, rows, err = check(dbmarker, awmarker, "live")
            if rc != 0 or len(rows) != 2 or any(r["status"] != "ok" or r["kind"] != kind for r in rows):
                fail(f"{marker}, {state}, credited_at column {has_credited_at}: rc {rc}, {rows}; {err}")
            awards_csv(awmarker, [])
            status = ("pending" if state in ("queued", "claimed") or
                      (state in ("accepted", "landed") and marker != "queue_ok")
                      else "ok" if kind == "landing" else "bad")
            rc, rows, err = check(dbmarker, awmarker, "live")
            if rc != {"pending": 3, "ok": 0, "bad": 1}[status] or len(rows) != 2 \
                    or any(r["status"] != status for r in rows):
                fail(f"missing award: {marker}, {state}, column {has_credited_at}: rc {rc}, {rows}; {err}")
        con.close()
print("ok: each credit indicator counts in every state, with unchanged exactly-one/at-most-one pending semantics")

# --- CREDIT_CHECK_WINDOW_HOURS: default 168 h, valid override, --since precedence, invalid fails closed ---------------
sys.path.insert(0, os.path.join(ROOT, "tools"))
import credit_check as cc_mod   # noqa: E402
import datetime as dt_mod       # noqa: E402

fixed_now = dt_mod.datetime(2026, 12, 20, 12, 0, 0, tzinfo=dt_mod.timezone.utc)
saved_win = os.environ.pop("CREDIT_CHECK_WINDOW_HOURS", None)
try:
    if cc_mod.window_hours() != 168 or cc_mod.resolve_since(None, now=fixed_now) != "2026-12-13T12:00:00.000Z":
        fail(f"default CREDIT_CHECK_WINDOW_HOURS must be 168 h: {cc_mod.resolve_since(None, now=fixed_now)}")
    for raw, hours, expected_since in (("1", 1, "2026-12-20T11:00:00.000Z"),
                                       ("48", 48, "2026-12-18T12:00:00.000Z"),
                                       ("168", 168, "2026-12-13T12:00:00.000Z"),
                                       ("2160", 2160, "2026-09-21T12:00:00.000Z")):
        os.environ["CREDIT_CHECK_WINDOW_HOURS"] = raw
        if cc_mod.window_hours() != hours or cc_mod.resolve_since(None, now=fixed_now) != expected_since:
            fail(f"CREDIT_CHECK_WINDOW_HOURS={raw}: got {cc_mod.resolve_since(None, now=fixed_now)}")
    os.environ["CREDIT_CHECK_WINDOW_HOURS"] = "48"
    if cc_mod.resolve_since(SINCE, now=fixed_now) != SINCE:
        fail("--since must take precedence over CREDIT_CHECK_WINDOW_HOURS")
    for bad_win in ("0", "-1", "-24", "2161", "99999", "1.5", "+24", "abc", " ", "24 "):
        env_bad = {k: v for k, v in os.environ.items() if k != "CREDIT_CHECK_WINDOW_HOURS"}
        env_bad["CREDIT_CHECK_WINDOW_HOURS"] = bad_win
        out = subprocess.run([sys.executable, "-I", TOOL, "d1-sql"], capture_output=True, text=True, env=env_bad)
        if out.returncode != 2 or "since_invalid" not in out.stderr or out.stdout.strip():
            fail(f"invalid CREDIT_CHECK_WINDOW_HOURS={bad_win!r} on d1-sql: rc {out.returncode}, err {out.stderr!r}")
    # --since still works even if CREDIT_CHECK_WINDOW_HOURS is set, and omitting --since uses the env window
    env_override = {k: v for k, v in os.environ.items() if k != "CREDIT_CHECK_WINDOW_HOURS"}
    env_override["CREDIT_CHECK_WINDOW_HOURS"] = "24"
    out_env = subprocess.run([sys.executable, "-I", TOOL, "d1-sql"], capture_output=True, text=True, env=env_override)
    out_flag = subprocess.run([sys.executable, "-I", TOOL, "d1-sql", "--since", SINCE], capture_output=True, text=True, env=env_override)
    if out_env.returncode != 0 or out_flag.returncode != 0 or str(cc_mod.since_ms(SINCE)) not in out_flag.stdout:
        fail(f"CLI window env / --since precedence: env rc {out_env.returncode}, flag rc {out_flag.returncode}")
    print("ok: CREDIT_CHECK_WINDOW_HOURS default 168 h, override, --since precedence, and invalid fail-closed (since_invalid)")
finally:
    if saved_win is None:
        os.environ.pop("CREDIT_CHECK_WINDOW_HOURS", None)
    else:
        os.environ["CREDIT_CHECK_WINDOW_HOURS"] = saved_win

# --- credited receipt then ordinary landing on same path (30 days apart) ---------------------------------------------
OLD_30D = "2026-11-19T16:00:00.000Z"
for has_credited_at in (True, False):
    db_old = os.path.join(tmp, f"old-then-landing-{has_credited_at}.sqlite")
    aw_old = os.path.join(tmp, f"old-then-landing-{has_credited_at}.csv")
    path = "proofs/later.lean"
    d1(db_old,
       [(1, path, 1, OLD_30D, OLD_30D, "accepted", "ok")],
       [(2, path, IN, "landed", "ok")])
    con = sqlite3.connect(db_old)
    if has_credited_at:
        con.execute("ALTER TABLE sub_accept ADD COLUMN credited_at TEXT")
        con.execute("UPDATE sub_accept SET credited_at = ?, would_credit = 0 WHERE seq = 1", (OLD_30D,))
        con.execute("UPDATE sub_queue SET credit = NULL, state = 'rejected' WHERE seq = 1")
    con.commit()
    con.close()
    before_bytes = open(db_old, "rb").read()
    # Positive: r1 credited at acceptance 30 days ago (with its award 30 days ago), r2 ordinary landing in window with new award -> flagged
    awards_csv(aw_old, [
        ("log:1", "solution", "later", rcpt(1, path), OLD_30D),
        ("log:2", "solution", "later", rcpt(2, path), IN),
    ])
    rc, rows, err = check(db_old, aw_old, "live")
    path_rows = [r for r in rows if r["scope"] == "path"]
    if rc != 1 or seqs(rows) != [1, 2] or bad(rows) != [("path", path, None)] \
            or len(path_rows) != 1 or path_rows[0]["expected"] != 2 or path_rows[0]["actual"] != 2 \
            or open(db_old, "rb").read() != before_bytes:
        fail(f"credited receipt then ordinary landing on same path (credited_at={has_credited_at}): rc {rc}, {rows}; {err}")
    # Positive variant: r1 credited 30 days ago with missing award, r2 ordinary landing in window with new award -> flagged
    awards_csv(aw_old, [("log:2", "solution", "later", rcpt(2, path), IN)])
    rc, rows, err = check(db_old, aw_old, "live")
    if rc != 1 or ("receipt", path, 1) not in bad(rows) or ("path", path, None) not in bad(rows):
        fail(f"credited receipt (missing award) then ordinary landing (credited_at={has_credited_at}): rc {rc}, {rows}; {err}")
    # Negative: r1 credited 30 days ago (with its award 30 days ago), r2 ordinary landing in window with no new award -> not flagged
    for neg_name, neg_awards in (
            ("no award for r2", [("log:1", "solution", "later", rcpt(1, path), OLD_30D)]),
            ("shorter award for r2", [("log:1", "solution", "later", rcpt(1, path), OLD_30D),
                                      ("log:2", "shorter", "later", rcpt(2, path), IN)])):
        awards_csv(aw_old, neg_awards)
        rc, rows, err = check(db_old, aw_old, "live")
        if rc != 0 or bad(rows) or seqs(rows) != [1, 2] or any(r["status"] != "ok" for r in rows) \
                or open(db_old, "rb").read() != before_bytes:
            fail(f"negative credited receipt then ordinary landing ({neg_name}, credited_at={has_credited_at}): rc {rc}, {rows}; {err}")
print("ok: credited receipt then ordinary landing on same path (positive flagged; no new award / shorter not flagged)")

# --- old credited receipt then PR award in window (no D1 receipt in window for that path) -----------------------------
db_pr = os.path.join(tmp, "old-then-pr.sqlite")
aw_pr = os.path.join(tmp, "old-then-pr.csv")
pr_path = "proofs/prlater.lean"
d1(db_pr, [
    (1, pr_path, 1, OLD_30D, OLD_30D, "accepted", "ok"),
    (2, "proofs/other.lean", 1, IN, IN, "accepted", "ok"),
])
awards_csv(aw_pr, [
    ("log:1", "solution", "prlater", rcpt(1, pr_path), OLD_30D),
    ("log:2", "solution", "prlater", f"{REPO}/pull/88", IN),
    ("log:3", "solution", "other", rcpt(2, "proofs/other.lean"), IN),
])
out = subprocess.run([sys.executable, "-I", "-B", TOOL, "awards-sql", "--since", SINCE, "--d1-sqlite", db_pr],
                     capture_output=True, text=True)
if out.returncode != 0 or "win_keys" not in out.stdout or "a.created_at >=" not in out.stdout:
    fail(f"awards-sql must include window award keys: rc {out.returncode}, {out.stdout}; {out.stderr}")
before_pr = open(db_pr, "rb").read()
rc, rows, err = check(db_pr, aw_pr, "live")
if rc != 1 or bad(rows) != [("path", pr_path, None)] or seqs(rows) != [1, 2] or open(db_pr, "rb").read() != before_pr:
    fail(f"old credited receipt then PR award in window: rc {rc}, bad {bad(rows)}, seqs {seqs(rows)}; {err}")
else:
    print("ok: old credited receipt then PR award in window on same path is flagged (bounded read-only lookup)")

# Empty D1 window, old credited receipt + PR award in window on same path -> still flagged
db_pr_only = os.path.join(tmp, "old-then-pr-empty-d1.sqlite")
aw_pr_only = os.path.join(tmp, "old-then-pr-empty-d1.csv")
d1(db_pr_only, [(1, pr_path, 1, OLD_30D, OLD_30D, "accepted", "ok")])
awards_csv(aw_pr_only, [
    ("log:1", "solution", "prlater", rcpt(1, pr_path), OLD_30D),
    ("log:2", "solution", "prlater", f"{REPO}/pull/88", IN),
])
rc, rows, err = check(db_pr_only, aw_pr_only, "live")
if rc != 1 or bad(rows) != [("path", pr_path, None)] or seqs(rows) != [1]:
    fail(f"empty D1 window with old credited receipt + PR award in window: rc {rc}, bad {bad(rows)}, seqs {seqs(rows)}; {err}")
else:
    print("ok: empty D1 window with old credited receipt and in-window PR award is flagged")

# --- mirror_state = 'parked' retained without credited_at (in-window, pre-window, and D1_PATHS_SQL) ------------------
for has_credited_at in (False, True):
    # (a) In-window parked receipt with would_credit=0 and no sub_accept_double row: not dropped or demoted to landing
    db_pk_in = os.path.join(tmp, f"parked-in-{has_credited_at}.sqlite")
    aw_pk_in = os.path.join(tmp, f"parked-in-{has_credited_at}.csv")
    d1(db_pk_in, [(1, "proofs/parkin.lean", 0, IN, None, "accepted", "ok"),
                  (2, "proofs/parkowed.lean", 0, IN, None, "accepted", "owed")])
    con = sqlite3.connect(db_pk_in)
    if has_credited_at:
        con.execute("ALTER TABLE sub_accept ADD COLUMN credited_at TEXT")
    con.execute("UPDATE sub_accept SET mirror_state = 'parked'")
    con.commit(); con.close()
    awards_csv(aw_pk_in, [])
    rc, rows, err = check(db_pk_in, aw_pk_in, "live")
    st_pk = {(r["scope"], r["path"], r["seq"]): (r["kind"], r["status"]) for r in rows}
    if rc != 1 or st_pk.get(("receipt", "proofs/parkin.lean", 1)) != ("accept", "bad") \
            or st_pk.get(("path", "proofs/parkin.lean", None)) != ("accept", "bad") \
            or st_pk.get(("receipt", "proofs/parkowed.lean", 2)) != ("accept", "pending"):
        fail(f"in-window parked receipt (credited_at={has_credited_at}): rc {rc}, {st_pk}; {err}")

    # (b) Pre-window parked receipt (q.credit owed/refused/NULL, would_credit=0, no double row) + in-window activity
    for q_credit, kind_in, want_bad in (
            ("owed", "accept", [("path", "proofs/parkpre.lean", None)]),
            ("refused", "landing", [("path", "proofs/parkpre.lean", None), ("receipt", "proofs/parkpre.lean", 1)]),
            (None, "pr", [("path", "proofs/parkpre.lean", None)]),
    ):
        db_pk_pre = os.path.join(tmp, f"parked-pre-{has_credited_at}-{kind_in}.sqlite")
        aw_pk_pre = os.path.join(tmp, f"parked-pre-{has_credited_at}-{kind_in}.csv")
        in_accept = [(2, "proofs/parkpre.lean", 1, IN, IN, "accepted", "ok")] if kind_in == "accept" else []
        in_landing = [(2, "proofs/parkpre.lean", IN, "landed", "ok")] if kind_in == "landing" else []
        d1(db_pk_pre, [(1, "proofs/parkpre.lean", 0, OLD_30D, None, "accepted", q_credit)] + in_accept, in_landing)
        con = sqlite3.connect(db_pk_pre)
        if has_credited_at:
            con.execute("ALTER TABLE sub_accept ADD COLUMN credited_at TEXT")
        con.execute("UPDATE sub_accept SET mirror_state = 'parked' WHERE seq = 1")
        con.commit(); con.close()
        aw_rows = ([("log:1", "solution", "parkpre", rcpt(1, "proofs/parkpre.lean"), OLD_30D),
                    ("log:2", "solution", "parkpre", rcpt(2, "proofs/parkpre.lean"), IN)] if kind_in == "accept"
                   else [("log:2", "solution", "parkpre", rcpt(2, "proofs/parkpre.lean"), IN)] if kind_in == "landing"
                   else [("log:1", "solution", "parkpre", rcpt(1, "proofs/parkpre.lean"), OLD_30D),
                         ("log:2", "solution", "parkpre", f"{REPO}/pull/91", IN)])
        awards_csv(aw_pk_pre, aw_rows)
        rc, rows, err = check(db_pk_pre, aw_pk_pre, "live")
        if rc != 1 or bad(rows) != want_bad or 1 not in seqs(rows):
            fail(f"pre-window parked + {kind_in} (credited_at={has_credited_at}): rc {rc}, bad {bad(rows)}, seqs {seqs(rows)}; {err}")
print("ok: mirror_state = 'parked' retained for in-window, pre-window, and path-lookup checks without credited_at")

# --- historical shadow-mode sub_accept rows (state='landed', credit='ok') classified as landing, not accept ----------
for has_credited_at in (False, True):
    db_sh = os.path.join(tmp, f"shadow-hist-{has_credited_at}.sqlite")
    aw_sh = os.path.join(tmp, f"shadow-hist-{has_credited_at}.csv")
    sh_path = "proofs/shadowshorter.lean"
    # r1: pre-window shadow evaluation (would_credit=1, double.credit_at=OLD_30D, mirror_state=NULL, credited_at=NULL),
    # landed via batch lane as shorter proof after PR won sole 'new' award. r2: later valid shorter proof in window.
    d1(db_sh, [(1, sh_path, 1, OLD_30D, OLD_30D, "landed", "ok")],
       [(2, sh_path, IN, "landed", "ok")])
    con = sqlite3.connect(db_sh)
    if has_credited_at:
        con.execute("ALTER TABLE sub_accept ADD COLUMN credited_at TEXT")
    con.commit(); con.close()
    awards_csv(aw_sh, [
        ("log:0", "solution", "shadowshorter", f"{REPO}/pull/10", OLD_30D),
        ("log:1", "shorter", "shadowshorter", rcpt(1, sh_path), OLD_30D),
        ("log:2", "shorter", "shadowshorter", rcpt(2, sh_path), IN),
    ])
    rc, rows, err = check(db_sh, aw_sh, "live")
    if rc != 0 or bad(rows) or seqs(rows) != [1, 2] or any(r["kind"] != "landing" or r["status"] != "ok" for r in rows):
        fail(f"historical shadow shorter landing (credited_at={has_credited_at}): rc {rc}, {rows}; {err}")
    # Double 'new' award on the same path is still flagged bad by per_path (awards > 1).
    awards_csv(aw_sh, [
        ("log:0", "solution", "shadowshorter", f"{REPO}/pull/10", OLD_30D),
        ("log:1", "solution", "shadowshorter", rcpt(1, sh_path), OLD_30D),
        ("log:2", "shorter", "shadowshorter", rcpt(2, sh_path), IN),
    ])
    rc, rows, err = check(db_sh, aw_sh, "live")
    if rc != 1 or bad(rows) != [("path", sh_path, None)]:
        fail(f"historical shadow with double new award (credited_at={has_credited_at}): rc {rc}, {rows}; {err}")

    # D1_PATHS_SQL path: shadow r1 (state='landed', credit='ok') + in-window PR award (no in-window D1 receipt).
    db_sh_pr = os.path.join(tmp, f"shadow-hist-pr-{has_credited_at}.sqlite")
    aw_sh_pr = os.path.join(tmp, f"shadow-hist-pr-{has_credited_at}.csv")
    d1(db_sh_pr, [(1, sh_path, 1, OLD_30D, OLD_30D, "landed", "ok")])
    con = sqlite3.connect(db_sh_pr)
    if has_credited_at:
        con.execute("ALTER TABLE sub_accept ADD COLUMN credited_at TEXT")
    con.commit(); con.close()
    awards_csv(aw_sh_pr, [
        ("log:0", "solution", "shadowshorter", f"{REPO}/pull/11", IN),
        ("log:1", "shorter", "shadowshorter", rcpt(1, sh_path), OLD_30D),
    ])
    rc, rows, err = check(db_sh_pr, aw_sh_pr, "live")
    if rc != 0 or bad(rows) or seqs(rows) != [1] or any(r["kind"] != "landing" for r in rows):
        fail(f"historical shadow via D1_PATHS_SQL single new award (credited_at={has_credited_at}): rc {rc}, {rows}; {err}")
    awards_csv(aw_sh_pr, [
        ("log:0", "solution", "shadowshorter", f"{REPO}/pull/11", IN),
        ("log:1", "solution", "shadowshorter", rcpt(1, sh_path), OLD_30D),
    ])
    rc, rows, err = check(db_sh_pr, aw_sh_pr, "live")
    if rc != 1 or bad(rows) != [("path", sh_path, None)]:
        fail(f"historical shadow via D1_PATHS_SQL double new award (credited_at={has_credited_at}): rc {rc}, {rows}; {err}")

    # Non-landed live acceptance rows (accepted / queued / rejected after mirrorRequeue) still classify as 'accept'.
    for live_state in ("accepted", "queued", "rejected"):
        db_lv = os.path.join(tmp, f"live-nonlanded-{has_credited_at}-{live_state}.sqlite")
        aw_lv = os.path.join(tmp, f"live-nonlanded-{has_credited_at}-{live_state}.csv")
        d1(db_lv, [(1, sh_path, 0, OLD_30D, OLD_30D, live_state, "ok")],
           [(2, sh_path, IN, "landed", "ok")])
        con = sqlite3.connect(db_lv)
        if has_credited_at:
            con.execute("ALTER TABLE sub_accept ADD COLUMN credited_at TEXT")
        con.commit(); con.close()
        awards_csv(aw_lv, [("log:2", "solution", "shadowshorter", rcpt(2, sh_path), IN)])
        rc, rows, err = check(db_lv, aw_lv, "live")
        r1 = [r for r in rows if r["scope"] == "receipt" and r["seq"] == 1]
        if len(r1) != 1 or r1[0]["kind"] != "accept":
            fail(f"live {live_state} pre-window receipt must stay accept (credited_at={has_credited_at}): rc {rc}, {rows}; {err}")
print("ok: historical shadow-mode landed rows fall through to landing without false red; doubles and live states still caught")

# --- Postgres awards_sql: join against deduplicated win_keys (no OR EXISTS) and namespace isolation ------------------
sql_pg = cc_mod.awards_sql({"proofs/p1.lean", "proofs/a'b.lean", "reductions/Q.R1.lean"}, source="log", since=SINCE)
if ("OR EXISTS" in sql_pg or "EXISTS (SELECT 1 FROM win_keys" in sql_pg
        or " unnest(" in sql_pg
        or "pg_catalog.unnest(ARRAY['a''b', 'p1']::text[])" not in sql_pg
        or "pg_catalog.unnest(ARRAY[]::text[])" not in sql_pg
        or "pg_catalog.unnest(ARRAY['Q.R1']::text[])" not in sql_pg
        or "JOIN public.oma_credit_awards a ON a.problem_id = k.problem_id" not in sql_pg
        or not sql_pg.startswith("SET TRANSACTION READ ONLY;")):
    fail(f"awards_sql with since must join deduplicated win_keys via pg_catalog.unnest without OR EXISTS: {sql_pg}")
sql_pg_empty = cc_mod.awards_sql(set(), source="log", since=SINCE)
if sql_pg_empty.count("pg_catalog.unnest(ARRAY[]::text[])") != 3 or "OR EXISTS" in sql_pg_empty:
    fail(f"awards_sql empty paths with since must use empty text[] arrays: {sql_pg_empty}")

# Verify relational equivalence (deduplication + namespace isolation) of the win_keys join query in SQLite.
con_aw = sqlite3.connect(":memory:")
con_aw.execute("CREATE TABLE oma_credit_awards (id INTEGER PRIMARY KEY, source TEXT, problem_id TEXT, link TEXT, created_at TEXT)")
con_aw.executemany("INSERT INTO oma_credit_awards VALUES (?, ?, ?, ?, ?)", [
    (1, "solution", "shared", rcpt(1, "proofs/shared.lean"), OLD_30D),
    (2, "solution", "shared", f"{REPO}/pull/50", IN),                 # in-window proof award (also in static proof_probs)
    (3, "formalized", "shared", rcpt(3, "statements/shared.lean"), OLD_30D),  # same problem_id, different namespace
    (4, "shorter", "shared", rcpt(4, "proofs/shared.lean"), OLD_30D),
    (5, "shorter", "onlyshorter", rcpt(5, "proofs/onlyshorter.lean"), IN),    # in-window shorter must not pull in path
    (6, "solution", "onlyshorter", rcpt(6, "proofs/onlyshorter.lean"), OLD_30D),
    (7, "reduction", "R.R1", rcpt(7, "reductions/R.R1.lean"), OLD_30D),
    (8, "reduction", "R.R1", f"{REPO}/pull/51", IN),
])
aw_joined = con_aw.execute("""
WITH win_keys (ns, problem_id) AS (
  SELECT CASE WHEN a.source = 'reduction' THEN 'reduction'
              WHEN a.source = 'formalized' THEN 'formalized'
              ELSE 'proof' END,
         a.problem_id
    FROM oma_credit_awards a
   WHERE a.source <> 'shorter' AND a.created_at >= ?
  UNION
  SELECT 'proof', value FROM json_each(?)
  UNION
  SELECT 'formalized', value FROM json_each(?)
  UNION
  SELECT 'reduction', value FROM json_each(?)
)
SELECT a.id FROM win_keys k JOIN oma_credit_awards a ON a.problem_id = k.problem_id
 WHERE (k.ns = 'proof' AND a.source IN ('solution', 'closed', 'shorter'))
    OR (k.ns = 'formalized' AND a.source = 'formalized')
    OR (k.ns = 'reduction' AND a.source = 'reduction')
 ORDER BY a.id
""", (SINCE, json.dumps(["shared"]), json.dumps([]), json.dumps(["R.R1"]))).fetchall()
con_aw.close()
if [r[0] for r in aw_joined] != [1, 2, 4, 7, 8]:
    fail(f"win_keys join returned unexpected ids (want [1, 2, 4, 7, 8], no dupes, no cross-ns): {aw_joined}")
print("ok: awards_sql joins deduplicated win_keys via pg_catalog.unnest (no OR EXISTS), preserving namespace isolation")

# --- D1 query plans: sub_receipts_path + PK lookups, no full sub_accept or sub_queue_credit scans per chunk ----------
con_qp = sqlite3.connect(":memory:")
con_qp.row_factory = sqlite3.Row
con_qp.executescript("""
CREATE TABLE sub_receipts (seq INTEGER PRIMARY KEY, received_at TEXT NOT NULL, handle TEXT NOT NULL, path TEXT NOT NULL,
 git_blob TEXT NOT NULL, sha256 TEXT NOT NULL, submission TEXT NOT NULL, sig_digest TEXT NOT NULL, prev_hash TEXT NOT NULL, entry_hash TEXT NOT NULL);
CREATE INDEX sub_receipts_path ON sub_receipts (path, seq);
CREATE TABLE sub_queue (seq INTEGER PRIMARY KEY, submission TEXT NOT NULL, state TEXT NOT NULL,
 claim TEXT, claim_until TEXT, attempts INTEGER NOT NULL DEFAULT 0, reason TEXT, landed_sha TEXT, landed_at TEXT,
 credit TEXT, credit_due TEXT, retry_at TEXT, updated_at TEXT NOT NULL);
CREATE INDEX sub_queue_state ON sub_queue (state, seq);
CREATE INDEX sub_queue_state_credit ON sub_queue (state, credit);
CREATE INDEX sub_queue_credit ON sub_queue (credit, credit_due);
CREATE INDEX sub_queue_landed_at ON sub_queue (landed_at) WHERE state IN ('landed', 'accepted');
CREATE TABLE sub_accept (seq INTEGER PRIMARY KEY, path TEXT NOT NULL, sha256 TEXT NOT NULL, accepted_at TEXT NOT NULL,
 updated_at TEXT NOT NULL, would_credit INTEGER NOT NULL, would_credit_sans_ledger INTEGER NOT NULL, mirror_state TEXT, outcome TEXT, credited_at TEXT);
CREATE INDEX sub_accept_at ON sub_accept (accepted_at);
CREATE INDEX sub_accept_open ON sub_accept (seq) WHERE outcome IS NULL;
CREATE INDEX sub_accept_mirror_pending ON sub_accept (seq) WHERE mirror_state = 'pending';
CREATE TABLE sub_accept_double (seq INTEGER PRIMARY KEY, credit_at TEXT NOT NULL);
""")
for i in range(1, 220):
    p = f"proofs/q{i:03d}.lean"
    con_qp.execute("INSERT INTO sub_receipts VALUES (?, ?, 'h', ?, 'b', 's', ?, '0', '0', '0')", (i, OLD_30D, p, f"sub-{i}"))
    con_qp.execute("INSERT INTO sub_queue VALUES (?, ?, 'accepted', NULL, NULL, 0, NULL, NULL, ?, 'ok', NULL, NULL, ?)",
                   (i, f"sub-{i}", OLD_30D, OLD_30D))
    con_qp.execute("INSERT INTO sub_accept VALUES (?, ?, 's', ?, ?, 1, 1, 'done', NULL, ?)",
                   (i, p, OLD_30D, OLD_30D, OLD_30D))
con_qp.commit()
import re as re_mod   # noqa: E402
bad_scan_re = re_mod.compile(r"\bSCAN (?:a|sub_accept|q|sub_queue|r|sub_receipts)\b")
for phase in ("no_analyze", "analyzed"):
    if phase == "analyzed":
        con_qp.execute("ANALYZE")
    for has_credited_at in (False, True):
        qp_paths = [r[3] for r in con_qp.execute("EXPLAIN QUERY PLAN " + cc_mod.d1_paths_sql(
            {"proofs/q001.lean", "proofs/q002.lean"}, has_credited_at=has_credited_at))]
        if (not any("sub_receipts_path" in d for d in qp_paths)
                or any(bad_scan_re.search(d) or "sub_queue_credit" in d for d in qp_paths)
                or not any("SEARCH a USING INTEGER PRIMARY KEY" in d for d in qp_paths)
                or not any("SEARCH q USING INTEGER PRIMARY KEY" in d for d in qp_paths)):
            fail(f"D1_PATHS_SQL plan ({phase}, credited_at={has_credited_at}) must stay indexed: {qp_paths}")
        qp_d1 = [r[3] for r in con_qp.execute("EXPLAIN QUERY PLAN " + cc_mod.d1_sql(SINCE, has_credited_at=has_credited_at))]
        if (not any("sub_receipts_path" in d for d in qp_d1)
                or not any("MATERIALIZE hist_accept" in d for d in qp_d1)
                or sum(1 for d in qp_d1 if re_mod.search(r"\bSCAN (?:a|sub_accept)\b", d)) > 1
                or sum(1 for d in qp_d1 if "sub_queue_credit" in d) > 1):
            fail(f"D1_SQL plan ({phase}, credited_at={has_credited_at}) rescanned sub_accept or sub_queue_credit: {qp_d1}")
# Multi-chunk read_d1_paths (> D1_PATHS_CHUNK) runs read-only and returns all matching receipts across chunks.
con_qp.execute("PRAGMA query_only = ON")
chunk_calls = []
def qp_query(sql):
    chunk_calls.append(sql)
    return [dict(r) for r in con_qp.execute(sql)]
all_205 = [f"proofs/q{i:03d}.lean" for i in range(1, 206)]
chunked_rows = cc_mod.read_d1_paths(qp_query, all_205, has_credited_at=True)
con_qp.close()
if len(chunk_calls) != 2 or len(chunked_rows) != 205 or [r["seq"] for r in chunked_rows] != list(range(1, 206)):
    fail(f"read_d1_paths multi-chunk: calls={len(chunk_calls)}, rows={len(chunked_rows)}")
print("ok: D1_PATHS_SQL and D1_SQL historical lookups pin sub_receipts_path + PK lookups (no full rescans per chunk)")

# --- pre-window acceptance credit whose landing falls inside the window stays kind='accept' (no false clean) --------
for label, has_credited_at, mirror_state, set_credited_at in (
        ("credited_at", True, None, True),
        ("mirror_done_no_col", False, "done", False),
        ("mirror_done_with_col", True, "done", False),
):
    db_pl = os.path.join(tmp, f"pre-accept-in-land-{label}.sqlite")
    aw_pl = os.path.join(tmp, f"pre-accept-in-land-{label}.csv")
    pl_path = "proofs/preland.lean"
    d1(db_pl, [(1, pl_path, 1, OLD_30D, OLD_30D, "landed", "ok")])
    con = sqlite3.connect(db_pl)
    if has_credited_at:
        con.execute("ALTER TABLE sub_accept ADD COLUMN credited_at TEXT")
    if set_credited_at:
        con.execute("UPDATE sub_accept SET credited_at = ? WHERE seq = 1", (OLD_30D,))
    if mirror_state is not None:
        con.execute("UPDATE sub_accept SET mirror_state = ? WHERE seq = 1", (mirror_state,))
    con.execute("UPDATE sub_queue SET landed_at = ? WHERE seq = 1", (IN,))
    con.commit(); con.close()
    # Missing award -> both receipt and path must report bad (not ok), with kind='accept' and no double counting.
    awards_csv(aw_pl, [])
    rc, rows, err = check(db_pl, aw_pl, "live")
    if (rc != 1 or len(rows) != 2 or seqs(rows) != [1]
            or bad(rows) != [("path", pl_path, None), ("receipt", pl_path, 1)]
            or any(r["kind"] != "accept" or r["status"] != "bad" for r in rows)):
        fail(f"pre-window accept landing in window, missing award ({label}): rc {rc}, {rows}; {err}")
    # Present award from before the window -> clean, checked once as kind='accept'.
    awards_csv(aw_pl, [("log:1", "solution", "preland", rcpt(1, pl_path), OLD_30D)])
    rc, rows, err = check(db_pl, aw_pl, "live")
    if (rc != 0 or len(rows) != 2 or seqs(rows) != [1] or bad(rows)
            or any(r["kind"] != "accept" or r["status"] != "ok" for r in rows)):
        fail(f"pre-window accept landing in window, award present ({label}): rc {rc}, {rows}; {err}")
    # Alongside another landing on the same path -> still checked once (no double counting).
    db_pl2 = os.path.join(tmp, f"pre-accept-in-land-pair-{label}.sqlite")
    d1(db_pl2, [(1, pl_path, 1, OLD_30D, OLD_30D, "landed", "ok")], [(2, pl_path, IN, "landed", "ok")])
    con = sqlite3.connect(db_pl2)
    if has_credited_at:
        con.execute("ALTER TABLE sub_accept ADD COLUMN credited_at TEXT")
    if set_credited_at:
        con.execute("UPDATE sub_accept SET credited_at = ? WHERE seq = 1", (OLD_30D,))
    if mirror_state is not None:
        con.execute("UPDATE sub_accept SET mirror_state = ? WHERE seq = 1", (mirror_state,))
    con.execute("UPDATE sub_queue SET landed_at = ? WHERE seq = 1", (IN,))
    con.commit(); con.close()
    awards_csv(aw_pl, [])
    rc, rows, err = check(db_pl2, aw_pl, "live")
    by_key = {(r["scope"], r["seq"]): (r["kind"], r["status"]) for r in rows}
    if (rc != 1 or len(rows) != 3 or seqs(rows) != [1, 2]
            or by_key.get(("receipt", 1)) != ("accept", "bad")
            or by_key.get(("receipt", 2)) != ("landing", "ok")
            or by_key.get(("path", None)) != ("landing", "bad")):
        fail(f"pre-window accept landing in window + second landing ({label}): rc {rc}, {rows}; {err}")
print("ok: pre-window acceptance credit landing inside the window stays kind='accept' (missing award caught, no double counting)")

# --- --d1-json with award-only window path: never false clean (incomplete / exit 3); sqlite/live catches missing -----
db_ao = os.path.join(tmp, "award-only-json.sqlite")
aw_ao = os.path.join(tmp, "award-only-json.csv")
dj_ao = os.path.join(tmp, "award-only-json.json")
p_only, q_ok = "proofs/ponly.lean", "proofs/qok.lean"
d1(db_ao, [
    (1, p_only, 1, OLD_30D, OLD_30D, "landed", "ok"),
    (2, q_ok, 1, IN, IN, "accepted", "ok"),
])
con = sqlite3.connect(db_ao)
con.execute("UPDATE sub_accept SET mirror_state = 'done' WHERE seq = 1")
con.commit()
con.row_factory = sqlite3.Row
ao_export = [dict(r) for r in con.execute(D1_SQL_OF(SINCE))]
con.close()
if [r["seq"] for r in ao_export] != [2]:
    fail(f"award-only json fixture must export Q only, got: {ao_export}")
with open(dj_ao, "w") as f:
    json.dump([{"success": True, "results": ao_export}], f)
awards_csv(aw_ao, [
    ("log:1", "solution", "ponly", f"{REPO}/pull/123", IN),
    ("log:2", "solution", "qok", rcpt(2, q_ok), IN),
])
# With --d1-json, D1 history for award-only path P cannot be queried -> NOT proven (exit 3), P marked incomplete.
rc, rows, err = check_since(db_ao, aw_ao, SINCE, ["--d1-json", dj_ao])
st_ao = {(r["scope"], r["path"], r["seq"]): r["status"] for r in rows}
if (rc != 3 or st_ao.get(("path", p_only, None)) != "incomplete"
        or st_ao.get(("path", q_ok, None)) != "ok" or st_ao.get(("receipt", q_ok, 2)) != "ok"
        or "NOT proven" not in err or "--d1-json" not in err):
    fail(f"--d1-json with award-only path must not report clean: rc {rc}, {rows}; {err}")
# Same DB with --d1-sqlite performs the bounded path history lookup and flags P's missing acceptance award.
rc, rows, err = check(db_ao, aw_ao, "live")
if rc != 1 or seqs(rows) != [1, 2] or bad(rows) != [("path", p_only, None), ("receipt", p_only, 1)]:
    fail(f"live/sqlite lookup for award-only path with missing acceptance award: rc {rc}, {rows}; {err}")
# With --d1-json, a proven double award on P still exits 1 as bad (never downgraded to incomplete).
awards_csv(aw_ao, [
    ("log:1", "solution", "ponly", f"{REPO}/pull/123", IN),
    ("log:3", "solution", "ponly", f"{REPO}/pull/124", IN),
    ("log:2", "solution", "qok", rcpt(2, q_ok), IN),
])
rc, rows, err = check_since(db_ao, aw_ao, SINCE, ["--d1-json", dj_ao])
if rc != 1 or bad(rows) != [("path", p_only, None)]:
    fail(f"--d1-json double award on award-only path must stay bad: rc {rc}, {rows}; {err}")
# With --d1-json when no award-only path exists (all window awards belong to Q), the run still passes clean.
awards_csv(aw_ao, [("log:2", "solution", "qok", rcpt(2, q_ok), IN)])
rc, rows, err = check_since(db_ao, aw_ao, SINCE, ["--d1-json", dj_ao])
if rc != 0 or bad(rows) or any(r["status"] != "ok" for r in rows):
    fail(f"--d1-json with no award-only paths must stay clean: rc {rc}, {rows}; {err}")
print("ok: --d1-json reports award-only paths as incomplete / NOT proven (exit 3), never false clean")

if FAILS:
    print(f"{len(FAILS)} failure(s)", file=sys.stderr)
    sys.exit(1)
print("credit check: all cases passed")
