#!/usr/bin/env python3
"""tools/status_snapshot.py (the credit-check cron, .github/workflows/credit-check.yml): the snapshot builder and the
red/green rule, with the reads replaced by stubs (no network, no database). A read failure is red with null counts,
never "0 bad"; a credited-twice receipt is red; a landed receipt whose credit is still owed is pending, not bad; the
snapshot is written even when red (one upsert into sub_meta, an allowed key only); bad[] is capped under 64,000 chars;
the sender's fields and the pr-ingest log parsing. Problem ids and links: EXAMPLES.
Run: python3 -I tests/test_status_snapshot.py
"""
import contextlib, datetime as dt, io, json, os, re, sqlite3, sys, tempfile
from unittest.mock import patch

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "tools"))
import status_snapshot as ss   # noqa: E402

NOW = dt.datetime(2026, 12, 20, 12, 0, 0, tzinfo=dt.timezone.utc)
SINCE = "2026-12-20T00:00:00.000Z"
IN = "2026-12-20T06:00:00.000Z"
SITE = "https://lefttosolve.com"
FAILS = []
CREDIT_KEYS = {"updated_at", "since", "rows_checked", "bad_count", "bad", "awards_last_hour", "red", "error", "errors"}
SENDER_KEYS = {"updated_at", "rewind_hold", "caught_up_through", "from_sweep", "caught_up_sweep", "last_run", "red", "error", "errors"}


def fail(msg):
    FAILS.append(msg)
    print(f"FAIL: {msg}", file=sys.stderr)


def ok(cond, msg, detail=""):
    if cond:
        print(f"ok: {msg}")
    else:
        fail(f"{msg}: {detail}")


def exp(seq, path, state="landed", credit="ok"):
    """a D1_SQL row: a receipt credited at acceptance inside the window"""
    return {"seq": seq, "path": path, "would_credit": 1, "accepted_at": IN, "credit_at": IN, "state": state, "credit": credit,
            "kind": "accept", "n_total": None, "base_tables": 4}


def landing(seq, path, credit="ok"):
    """a D1_SQL ordinary landing row: credit_at is the queue's landed_at"""
    return {**exp(seq, path, credit=credit), "would_credit": None, "accepted_at": None, "kind": "landing"}


def win(rows):
    """the rows as D1_SQL returns them: each with n_total, the statement's row count"""
    return [{**r, "n_total": len(rows)} for r in rows]


def award(i, seq, problem, source="solution"):
    path = f"proofs/{problem}.lean"
    return {"award_id": f"log:{i}", "source": source, "problem_id": problem, "link": f"{SITE}/r/{seq}#{path}"}


def stub_awards(rows, log=True):
    def read(paths):
        return [ss.cc.award_row(r) for r in rows], log
    return read


def raises(code, detail=""):
    def f(*a):
        raise ss.ReadError(code, detail)
    return f


def stats(n=3, any_row=True, full=True):
    return lambda: (n, any_row, full)


def snap_of(d1_rows, awards, log=True, st=None, since=SINCE):
    return ss.credit_snapshot(NOW, since, lambda s: win(d1_rows), stub_awards(awards, log), st or stats())


# --- green: every expected receipt credited once ---------------------------------------------------------------------
s, rows, pend = snap_of([exp(1, "proofs/alpha.lean")], [award(1, 1, "alpha")])
ok(set(s) == CREDIT_KEYS and not s["red"] and s["bad_count"] == 0 and s["rows_checked"] == 2 and s["error"] is None
   and s["errors"] == [] and s["since"] == SINCE and s["awards_last_hour"] == 3 and s["bad"] == [], "a clean window is green", s)

# --- bad row: a receipt credited twice (a receipt award and a PR award on its path) -> red ----------------------------
twice = [award(1, 1, "beta"), {"award_id": "log:2", "source": "solution", "problem_id": "beta",
                                "link": "https://github.com/example/open-math-agents/pull/9"}]
s, rows, _ = snap_of([exp(1, "proofs/beta.lean")], twice)
ok(s["red"] and s["bad_count"] == 1 and s["bad"] == [{"kind": "accept", "scope": "path", "path": "proofs/beta.lean", "seq": None,
                                                       "expected": 1, "actual": 2}] and s["error"] is None,
   "a path credited twice is red, with its bad row", s)
s, _, _ = snap_of([exp(1, "proofs/gamma.lean")], [award(1, 1, "gamma"), award(2, 1, "gamma", "closed")])
ok(s["red"] and s["bad_count"] >= 1, "a receipt and a #closed parent credit on one path is red", s)

# --- missing award, nothing pending -> bad; still owed -> pending, not bad --------------------------------------------
s, _, _ = snap_of([exp(5, "proofs/delta.lean", "landed", "ok")], [])
ok(s["red"] and s["bad_count"] == 2 and {b["scope"] for b in s["bad"]} == {"receipt", "path"},
   "a landed, credited receipt with no award is bad (receipt and path rows)", s)
s, _, pend = snap_of([exp(6, "proofs/eps.lean", "landed", "owed"), exp(7, "proofs/zeta.lean", "claimed", None),
                      exp(8, "proofs/eta.lean", "queued", None)], [])
ok(not s["red"] and s["bad_count"] == 0 and pend == 6 and s["rows_checked"] == 6,
   "landed with credit 'owed', claimed and queued: pending, not bad (green)", (s, pend))
ok(any("6 pending" in x for x in ss.credit_summary(s, pend)), "the summary shows the pending count", ss.credit_summary(s, pend))
s, _, _ = snap_of([{"seq": 9, "path": "proofs/theta.lean", "would_credit": 1, "accepted_at": IN, "credit_at": None,
                    "state": None, "credit": None, "kind": "accept", "n_total": 1, "base_tables": 4}], [])
ok(s["red"] and s["bad_count"] == 2, "a receipt with no sub_queue row (unknown) counts bad", s)

# --- ordinary landings: at most one new award per receipt/path, shorter awards still excluded -----------------------
s, rows, pend = snap_of([landing(20, "proofs/ordinary.lean")], [award(20, 20, "ordinary")])
ok(not s["red"] and s["rows_checked"] == 2 and s["bad_count"] == 0 and pend == 0
   and all(r["kind"] == "landing" for r in rows), "an ordinary landing with one new award is green", s)
s, rows, _ = snap_of([landing(20, "proofs/ordinary.lean")], [award(20, 20, "ordinary"), award(21, 20, "ordinary")])
ok(s["red"] and s["bad_count"] == 2 and all(b["kind"] == "landing" and b["actual"] == 2 for b in s["bad"])
   and {b["scope"] for b in s["bad"]} == {"receipt", "path"} and s["errors"] == [],
   "a twice-awarded ordinary receipt has distinct landing bad rows, no new error code", s)
ok(any("bad landing receipt" in line for line in ss.credit_summary(s, 0)), "the summary identifies the landing rule")
s, rows, _ = snap_of([landing(20, "proofs/ordinary.lean"), landing(21, "proofs/ordinary.lean")],
                     [award(20, 20, "ordinary"), award(21, 21, "ordinary")])
ok(s["red"] and s["bad"] == [{"kind": "landing", "scope": "path", "path": "proofs/ordinary.lean", "seq": None,
                               "expected": 2, "actual": 2}], "two new awards from ordinary receipts on one path are bad", s)
s, rows, pend = snap_of([landing(20, "proofs/ordinary.lean", credit="owed")], [])
ok(not s["red"] and s["bad_count"] == 0 and pend == 2 and all(r["status"] == "pending" for r in rows),
   "an ordinary landing awaiting credit is pending, not bad", (s, rows))
s, rows, pend = snap_of([landing(seq, "proofs/ordinary.lean", credit="owed") for seq in (20, 21)], [])
ok(not s["red"] and s["bad_count"] == 0 and pend == 3 and len(rows) == 3
   and all(r["status"] == "pending" for r in rows), "two owed landings before any award stay pending, not bad", (s, rows))
s, rows, pend = snap_of([landing(20, "proofs/ordinary.lean")], [])
ok(not s["red"] and s["bad_count"] == 0 and pend == 0 and all(r["status"] == "ok" for r in rows),
   "an ordinary landing marked credit ok may have no new award", s)
for extra_new in (False, True):
    aw = [award(21, 20, "ordinary", "shorter")] + ([award(20, 20, "ordinary")] if extra_new else [])
    s, rows, _ = snap_of([landing(20, "proofs/ordinary.lean")], aw)
    ok(not s["red"] and s["bad_count"] == 0 and all(r["status"] == "ok" for r in rows),
       f"shorter is excluded: {'one new award remains clean' if extra_new else 'no new award is allowed'}", s)
s, rows, pend = snap_of([landing(20, "proofs/ordinary.lean")],
                        [award(19, 19, "ordinary"), award(20, 20, "ordinary", "shorter")])
ok(not s["red"] and s["bad_count"] == 0 and pend == 0 and all(r["status"] == "ok" for r in rows),
   "a shorter-proof landing with the original award on an earlier receipt is green", (s, rows))
s, rows, _ = snap_of([exp(20, "proofs/ordinary.lean"), landing(21, "proofs/ordinary.lean")],
                     [award(20, 20, "ordinary"), award(21, 21, "ordinary")])
ok(s["red"] and s["bad_count"] == 1 and s["bad"][0]["kind"] == "landing" and s["bad"][0]["scope"] == "path",
   "accept and ordinary receipts share the existing per-path check", s)
for owner in (20, 21):
    s, rows, pend = snap_of([exp(20, "proofs/ordinary.lean"), landing(21, "proofs/ordinary.lean")],
                            [award(20, owner, "ordinary")])
    ok(s["red"] == (owner == 21) and s["bad_count"] == (2 if owner == 21 else 0) and pend == 0,
       f"mixed receipts: acceptance still needs its own award (owner {owner})", (s, rows))
s, rows, pend = snap_of([exp(20, "proofs/ordinary.lean"), landing(21, "proofs/ordinary.lean", credit="owed")], [])
ok(s["red"] and s["bad_count"] == 2 and pend == 1,
   "an owed ordinary landing cannot hide a missing settled acceptance award", (s, rows))
s, rows, pend = snap_of([exp(seq, "proofs/ordinary.lean", credit="owed") for seq in (20, 21)]
                        + [landing(22, "proofs/ordinary.lean", credit="owed")], [])
ok(s["red"] and s["bad_count"] == 1 and s["bad"][0]["scope"] == "path" and pend == 3,
   "an ordinary landing cannot hide multiple pending acceptance receipts on one path", (s, rows))

# --- read failures: red, counts null, never "0 bad" ------------------------------------------------------------------
s, _, _ = ss.credit_snapshot(NOW, SINCE, raises("d1_unreadable", "D1 HTTP 500"), stub_awards([]), stats())
ok(s["red"] and s["bad_count"] is None and s["rows_checked"] is None and s["error"] == "d1_unreadable",
   "a D1 read failure is red with null counts", s)
s, _, _ = ss.credit_snapshot(NOW, SINCE, lambda x: win([exp(1, "proofs/a.lean")]), raises("award_log_unreadable"), stats())
ok(s["red"] and s["bad_count"] is None and s["error"] == "award_log_unreadable", "an awards read failure is red", s)
s, _, _ = ss.credit_snapshot(NOW, SINCE, lambda x: win([exp(1, "proofs/a.lean")]), stub_awards([award(1, 1, "a")]),
                             raises("award_stats_unreadable", "credit store: permission denied"))
ok(s["red"] and s["awards_last_hour"] is None and s["bad_count"] is None and s["rows_checked"] == 2
   and s["errors"] == ["award_stats_unreadable"], "a failed award count read is red, and never '0 bad' beside it", s)
s, _, _ = snap_of([exp(1, "proofs/a.lean")], [], st=stats(0, False))
ok(s["red"] and s["bad_count"] is None and s["error"] == "award_log_empty",
   "an award log that reads empty (RLS) is red, with no count", s)
s, _, _ = snap_of([exp(1, "proofs/a.lean")], [award(1, 1, "a")], log=False)
ok(s["red"] and s["bad_count"] is None and s["error"] == "award_log_unmarked", "an export without the log's marker is red", s)
s, _, _ = snap_of([], [], since="yesterday")
ok(s["red"] and s["since"] is None and s["error"] == "since_invalid", "a bad --since is red", s)
s, _, _ = snap_of([exp(1, "proofs/a.lean")], [award(1, 1, "a"), award(1, 1, "a")])
ok(s["red"] and s["bad_count"] is None and s["error"] == "input_off_shape", "a repeated award_id is red", s)
# the real read_awards (credit_check's awards_sql and load_awards) over a stubbed psql
SQL_SEEN = []
CSV = ("award_id,source,problem_id,link,created_at,log_rows,log_full_view\r\n"
       f"log:1,solution,iota,{SITE}/r/11#proofs/iota.lean,2026-12-20 06:00:00+00,,\r\n"
       "origin:log,origin,log,,2026-12-20 12:00:00+00,1,t\r\n")
real_psql, real_env = ss.psql, ss.credit_env
ss.psql = lambda sql, env, what, code, csv_out=False: SQL_SEEN.append((sql, csv_out)) or CSV
ss.credit_env = lambda code: {}
s, _, _ = ss.credit_snapshot(NOW, SINCE, lambda x: win([exp(11, "proofs/iota.lean")]), ss.read_awards, stats())
ok(not s["red"] and s["bad_count"] == 0 and SQL_SEEN and SQL_SEEN[0][1] and SQL_SEEN[0][0].startswith("SET TRANSACTION READ ONLY;")
   and "'iota'" in SQL_SEEN[0][0] and "public.oma_credit_awards" in SQL_SEEN[0][0], "read_awards: credit_check's read-only SELECT, its CSV", (s, SQL_SEEN))
s, _, _ = ss.credit_snapshot(NOW, SINCE, lambda x: win([exp(1, "notes/x.txt")]), ss.read_awards, stats())
ok(s["red"] and s["bad_count"] is None and s["error"] == "input_off_shape", "a path the store cannot key is red", s)
ss.psql = lambda sql, env, what, code, csv_out=False: ("award_id,source,problem_id,link,created_at,log_rows,log_full_view\n"
                                                      "log:1,weird,a,b,x,,\norigin:log,origin,log,,x,1,t\n")
s, _, _ = ss.credit_snapshot(NOW, SINCE, lambda x: win([exp(1, "proofs/a.lean")]), ss.read_awards, stats())
ok(s["red"] and s["bad_count"] is None and s["error"] == "award_log_unreadable", "an award row credit_check cannot read is red", s)

# --- review round 2, P1 2: a truncated / partly visible award log is red (award_log_incomplete), never complete ---------
TRUNC = ("award_id,source,problem_id,link,created_at,log_rows,log_full_view\n"
         f"log:1,solution,iota,{SITE}/r/11#proofs/iota.lean,x,,\n")   # (the second award row and the marker cut)
for name, text in (("a truncated export (marker cut)", TRUNC),
                   ("a marker counting more rows than arrived", TRUNC + "origin:log,origin,log,,x,2,t\n"),
                   ("a login that sees part of the log (RLS)", TRUNC + "origin:log,origin,log,,x,1,f\n"),
                   ("an older marker without its count", TRUNC + "origin:log,origin,log,,x,,\n")):
    ss.psql = lambda sql, env, what, code, csv_out=False, t=text: t
    s, _, _ = ss.credit_snapshot(NOW, SINCE, lambda x: win([exp(11, "proofs/iota.lean")]), ss.read_awards, stats())
    want = "award_log_unmarked" if name.startswith("a truncated") else "award_log_incomplete"
    ok(s["red"] and s["bad_count"] is None and s["rows_checked"] is None and s["error"] == want,
       f"a partial award log is red ({name}: {want})", s)
s, _, _ = snap_of([exp(1, "proofs/a.lean")], [award(1, 1, "a")], st=stats(3, True, False))
ok(s["red"] and s["awards_last_hour"] is None and s["bad_count"] is None and "award_log_incomplete" in s["errors"],
   "an award count read by a login that sees part of the log is red (award_log_incomplete)", s)
ss.psql, ss.credit_env = real_psql, real_env

# --- review round 2, P1 1: partial D1 rows are red (d1_rows_partial), an empty window too (d1_window_empty) -------------
whole = win([exp(1, "proofs/a.lean"), exp(2, "proofs/b.lean")])
for name, rows_in in (("a row without credit_at and would_credit", [whole[0], {k: v for k, v in whole[1].items() if k not in ("credit_at", "would_credit")}]),
                      ("a row cut (n_total 2, one row)", whole[:1]),
                      ("a row without n_total", [whole[0], {k: v for k, v in whole[1].items() if k != "n_total"}]),
                      ("a seq of the wrong type", [whole[0], {**whole[1], "seq": "2"}]),
                      ("only three of four base tables", [{**r, "base_tables": 3} for r in whole]),
                      ("a row that is not an object", [whole[0], None])):
    s, _, _ = ss.credit_snapshot(NOW, SINCE, lambda x, r=rows_in: r, stub_awards([award(1, 1, "a"), award(2, 2, "b")]), stats())
    ok(s["red"] and s["bad_count"] is None and s["rows_checked"] is None and s["error"] == "d1_rows_partial",
       f"partial D1 rows are red, never green ({name})", s)
s, _, _ = snap_of([], [])
ok(s["red"] and s["bad_count"] is None and s["error"] == "d1_window_empty", "an empty window is red (d1_window_empty), never green", s)
s, _, _ = snap_of([{**exp(1, "proofs/a.lean"), "credit_at": "not a time"}], [award(1, 1, "a")])
ok(s["red"] and s["error"] == "d1_rows_partial", "a D1 row whose credit time does not parse is red (d1_rows_partial)", s)
for bad_answer in ({"success": True, "result": [{"results": [{"seq": 1}]}]}, {"success": "yes", "result": [{"success": True, "results": []}]}):
    try:
        ss.d1_results(bad_answer)
        fail(f"d1_results accepted an answer without a true success flag: {bad_answer}")
    except ss.ReadError as e:
        ok(e.code == "d1_unreadable", "d1_results: a missing or non-true success flag is unreadable", e.code)
for w in ("INSERT", "UPDATE", "DELETE", "DROP", "ALTER", "TRUNCATE"):
    if w in ss.AWARD_STATS_SQL.upper() or w in ss.LEDGER_SQL.upper():
        fail(f"a read query contains {w}")
ok(ss.AWARD_STATS_SQL.startswith("SET TRANSACTION READ ONLY;") and ss.LEDGER_SQL.startswith("SET TRANSACTION READ ONLY;"),
   "every Postgres read is a READ ONLY transaction")

# --- since: default window (168 h), CREDIT_CHECK_WINDOW_HOURS override, --since precedence, invalid fail-closed ------
with patch.dict(os.environ):
    os.environ.pop("CREDIT_CHECK_WINDOW_HOURS", None)
    ok(ss.parse_since("", NOW) == "2026-12-13T12:00:00.000Z" and ss.parse_since("2026-12-19T14:43Z", NOW) == "2026-12-19T14:43:00.000Z",
       "since: 168 h by default, normalized to milliseconds", (ss.parse_since("", NOW), ss.parse_since("2026-12-19T14:43Z", NOW)))
    for raw, want_since in (("1", "2026-12-20T11:00:00.000Z"), ("48", "2026-12-18T12:00:00.000Z"),
                            ("168", "2026-12-13T12:00:00.000Z"), ("2160", "2026-09-21T12:00:00.000Z")):
        os.environ["CREDIT_CHECK_WINDOW_HOURS"] = raw
        ok(ss.parse_since("", NOW) == want_since, f"CREDIT_CHECK_WINDOW_HOURS={raw} sets window start", ss.parse_since("", NOW))
    os.environ["CREDIT_CHECK_WINDOW_HOURS"] = "48"
    ok(ss.parse_since(SINCE, NOW) == SINCE, "--since takes precedence over CREDIT_CHECK_WINDOW_HOURS", ss.parse_since(SINCE, NOW))
    for bad_raw in ("0", "-1", "2161", "99999", "12.5", "+24", "SECRET_BAD_WIN", " ", "24 "):
        os.environ["CREDIT_CHECK_WINDOW_HOURS"] = bad_raw
        s, _, _ = snap_of([exp(1, "proofs/a.lean")], [award(1, 1, "a")], since="")
        ok(s["red"] and s["since"] is None and s["bad_count"] is None and s["rows_checked"] is None
           and s["error"] == "since_invalid" and s["errors"] == ["since_invalid"]
           and "SECRET_BAD_WIN" not in " ".join(ss.LAST_LOG["credit"]),
           f"invalid CREDIT_CHECK_WINDOW_HOURS={bad_raw!r} fails closed with since_invalid", s)
    # --since keeps precedence even if CREDIT_CHECK_WINDOW_HOURS is set
    os.environ["CREDIT_CHECK_WINDOW_HOURS"] = "48"
    s, _, _ = snap_of([exp(1, "proofs/a.lean")], [award(1, 1, "a")], since=SINCE)
    ok(not s["red"] and s["since"] == SINCE, "credit_snapshot honors --since over CREDIT_CHECK_WINDOW_HOURS", s)

# --- cap: 4,000 bad rows stay under 64,000 chars, bad_count keeps the full count -------------------------------------
many = [exp(i, f"proofs/p{i:05d}_{'x' * 30}.lean") for i in range(1, 2001)]
s, _, _ = snap_of(many, [])
v = json.dumps(s, separators=(",", ":"), sort_keys=True)
ok(s["bad_count"] == 4000 and 0 < len(s["bad"]) < 4000 and len(v) <= ss.CAP_CHARS, "bad[] is capped under the size limit",
   (s["bad_count"], len(s["bad"]), len(v)))

real_read_d1, real_stats, real_awards = ss.read_d1_expected, ss.read_award_stats, ss.read_awards

# Exercise the D1 reader against both schemas using only read-only statements during each check.
for has_credited_at in (True, False):
    con = sqlite3.connect(":memory:")
    con.row_factory = sqlite3.Row
    con.executescript("""
        CREATE TABLE sub_accept (seq INTEGER PRIMARY KEY, path TEXT, would_credit INTEGER,
                                 accepted_at TEXT, mirror_state TEXT);
        CREATE TABLE sub_accept_double (seq INTEGER PRIMARY KEY, credit_at TEXT);
        CREATE TABLE sub_queue (seq INTEGER PRIMARY KEY, state TEXT, credit TEXT, landed_at TEXT);
        CREATE TABLE sub_receipts (seq INTEGER PRIMARY KEY, path TEXT);
    """)
    if has_credited_at:
        con.execute("ALTER TABLE sub_accept ADD COLUMN credited_at TEXT")
    con.execute("INSERT INTO sub_accept (seq, path, would_credit, accepted_at) VALUES (1, 'proofs/requeued.lean', 0, ?)", (IN,))
    con.execute("INSERT INTO sub_queue VALUES (1, 'rejected', 'ok', ?)", (IN,))
    con.execute("INSERT INTO sub_receipts VALUES (1, 'proofs/requeued.lean')")
    if has_credited_at:
        con.execute("UPDATE sub_accept SET credited_at = ? WHERE seq = 1", (IN,))
    for twice in (False, True):
        if twice:
            con.execute("INSERT INTO sub_accept (seq, path, would_credit, accepted_at) VALUES (2, 'proofs/requeued.lean', 1, ?)", (IN,))
            con.execute("INSERT INTO sub_queue VALUES (2, 'accepted', 'ok', ?)", (IN,))
            con.execute("INSERT INTO sub_receipts VALUES (2, 'proofs/requeued.lean')")
        con.commit()
        con.execute("PRAGMA query_only = ON")
        queries = []

        def fixture_query(sql, params=None, code="d1_unreadable"):
            queries.append(sql)
            return ss.d1_results({"success": True, "result": [{"success": True,
                                  "results": [dict(r) for r in con.execute(sql, params or [])]}]}, code)

        aw = [award(1, 1, "requeued")] + ([award(2, 2, "requeued")] if twice else [])
        with patch.object(ss, "d1_query", side_effect=fixture_query):
            s, rows, pend = ss.credit_snapshot(NOW, SINCE, real_read_d1, stub_awards(aw), stats())
        ok(s["red"] == twice and s["bad_count"] == int(twice) and s["errors"] == [] and pend == 0
           and len(queries) == 2 and queries[0] == "PRAGMA table_info(sub_accept)"
           and ("a.credited_at" in queries[1]) == has_credited_at
           and (not twice or s["bad"][0]["scope"] == "path" and s["bad"][0]["expected"] == 2
                and s["bad"][0]["actual"] == 2),
           f"D1 schema credited_at={has_credited_at}: {'two credits are red' if twice else 'one credit is green'}; read-only", s)
        commands = []

        def fixture_wrangler(cmd, **kwargs):
            commands.append(cmd)
            result = [{"success": True, "results": [dict(r) for r in con.execute(cmd[-1])]}]
            return ss.cc.subprocess.CompletedProcess(cmd, 0, json.dumps(result), "")

        args = ss.cc.argparse.Namespace(since=SINCE, d1_sqlite=None, d1_json=None, d1="remote")
        with patch.object(ss.cc.subprocess, "run", side_effect=fixture_wrangler), \
             patch.dict(os.environ, {"OMA_SCORECARD_DB": "oma-submissions"}):
            remote_rows = ss.cc.d1_rows(args)
        ok(ss.cc.run_check(remote_rows, [ss.cc.award_row(r) for r in aw], SINCE) == rows
           and len(commands) == 2 and commands[0][-1] == "PRAGMA table_info(sub_accept)"
           and all(cmd[:6] == ["npx", "--no-install", "wrangler", "d1", "execute", "oma-submissions"] for cmd in commands),
           f"wrangler reader matches the D1 API with credited_at={has_credited_at}, twice={twice}")
        con.execute("PRAGMA query_only = OFF")
    con.close()

# --- missing credit URL: notice + success, no reads, no snapshot (including no false zero) ---------------------------
for missing in (None, ""):
    with tempfile.TemporaryDirectory() as skip_dir, patch.dict(os.environ):
        if missing is None:
            os.environ.pop("OMA_CREDIT_PG_URL", None)
        else:
            os.environ["OMA_CREDIT_PG_URL"] = missing
        skip_summary = os.path.join(skip_dir, "summary.md")
        os.environ["GITHUB_STEP_SUMMARY"] = skip_summary
        os.environ["CLOUDFLARE_API_TOKEN"] = "unchanged-fixture-token"
        output = io.StringIO()
        with patch.object(ss, "credit_snapshot", side_effect=AssertionError("unexpected credit read")), \
             patch.object(ss, "write_snapshot", side_effect=AssertionError("unexpected snapshot write")), \
             contextlib.redirect_stdout(output), contextlib.redirect_stderr(output):
            rc = ss.main(["credit", "--since", SINCE], now=NOW)
        notice = "credit check skipped: OMA_CREDIT_PG_URL not set"
        with open(skip_summary) as f:
            summary_text = f.read()
        ok(rc == 0 and f"::notice::{notice}" in output.getvalue().splitlines()
           and notice in summary_text.splitlines() and "0 bad" not in output.getvalue() + summary_text
           and os.environ["CLOUDFLARE_API_TOKEN"] == "unchanged-fixture-token",
           f"credit URL {'unset' if missing is None else 'empty'}: notice, summary, exit 0, no reads or writes")

# --- the write: one upsert, allowed keys only, written even when red -------------------------------------------------
calls = []
real_query = ss.d1_query
ss.d1_query = lambda sql, params=None, code="d1_unreadable": calls.append((sql, params)) or []
try:
    ss.write_snapshot("accept_kill", {})
    fail("write_snapshot accepted a key outside KEYS")
except ValueError:
    print("ok: write_snapshot refuses any other sub_meta key")
ss.read_d1_expected = raises("d1_unreadable", "D1 HTTP 503")
ss.read_award_stats = stats()
os.environ["OMA_CREDIT_PG_URL"] = "postgresql://u:p@h.example/db"
os.environ.pop("GITHUB_STEP_SUMMARY", None)
rc = ss.main(["credit", "--since", SINCE], now=NOW)
ok(rc == 1 and len(calls) == 1 and calls[0][0] == ss.UPSERT_SQL and calls[0][1][0] == "credit_check_last"
   and json.loads(calls[0][1][1])["red"] is True and json.loads(calls[0][1][1])["bad_count"] is None
   and json.loads(calls[0][1][1])["error"] == "d1_unreadable",
   "a red check is still written (one upsert), then exits 1", (rc, calls))
ok(ss.UPSERT_SQL.startswith("INSERT INTO sub_meta (k, v) VALUES (?, ?) ON CONFLICT (k) DO UPDATE SET v = excluded.v")
   and all(w not in ss.UPSERT_SQL.upper() for w in ("DELETE", "SUB_ACCEPT", "CREDIT")), "the one write touches sub_meta only")
ss.d1_query = lambda sql, params=None, code="d1_unreadable": (_ for _ in ()).throw(ss.ReadError(code, "D1 HTTP 403 (codes 10000)"))
rc = ss.main(["credit", "--since", SINCE], now=NOW)
ok(rc == 3, "a failed snapshot write exits 3", rc)
ss.d1_query = real_query
ok(ss.d1_results({"success": True, "result": [{"success": True, "results": [{"seq": 1}]}]}) == [{"seq": 1}],
   "d1_results reads the API's rows")
for bad_answer in ({"success": False, "errors": [{"code": 7500, "message": "no such table: sub_accept SECRET-MSG"}]}, {"success": True, "result": []}):
    try:
        ss.d1_results(bad_answer)
        fail(f"d1_results accepted {bad_answer}")
    except ss.ReadError as e:
        ok(e.code == "d1_unreadable" and "SECRET-MSG" not in str(e), f"d1_results refuses an off answer, with its code only ({e})")

# --- review round 3, P1 1: an error beside success:true is never read, at either level --------------------------------
cut = win([exp(1, "proofs/a.lean")])
for name, bad_answer in (("errors at the top level", {"success": True, "errors": [{"code": 7500, "message": "SECRET-MSG"}],
                                                       "result": [{"success": True, "results": cut}]}),
                         ("errors per statement", {"success": True, "errors": [], "result": [{"success": True,
                                                   "errors": [{"code": 7500, "message": "SECRET-MSG"}], "results": cut}]}),
                         ("errors null", {"success": True, "errors": None, "result": [{"success": True, "results": cut}]}),
                         ("wrangler's list shape", [{"success": True, "results": cut}]),
                         ("two statements", {"success": True, "errors": [], "result": [{"success": True, "results": cut}] * 2})):
    try:
        ss.d1_results(bad_answer)
        fail(f"d1_results accepted {name}")
    except ss.ReadError as e:
        ok(e.code == "d1_unreadable" and "SECRET-MSG" not in str(e), f"d1_results refuses {name} beside success:true ({e})")
ok(ss.d1_results({"success": True, "errors": [], "messages": [], "result": [{"success": True, "results": cut, "meta": {}}]}) == cut,
   "d1_results reads a clean answer (errors: [])")
ss.d1_query = lambda sql, params=None, code="d1_unreadable": ss.d1_results(
    {"success": True, "errors": [{"code": 7500}], "result": [{"success": True, "results": cut}]}, code)
s, _, _ = ss.credit_snapshot(NOW, SINCE, real_read_d1, stub_awards([award(1, 1, "a")]), stats())
ok(s["red"] and s["bad_count"] is None and s["rows_checked"] is None and s["error"] == "d1_unreadable",
   "a partial D1 result beside an error is red (d1_unreadable), never green", s)
ss.d1_query = real_query

# --- psql errors: a fixed category only, never psql's text (review round 2, P1 4) -----------------------------------------
e = ss.pg_error('psql: error: connection to server at "db.secret-host.example" (10.0.0.1), port 5432 failed: timeout', "credit store")
ok(e == "credit store: connection failed" and "secret-host" not in e, "a connection error names no host", e)
e = ss.pg_error('psql:/tmp/x.sql:3: ERROR:  relation "public.oma_credit_awards" does not exist', "credit store")
ok(e == "credit store: a relation or column does not exist" and "oma_credit_awards" not in e, "an SQL error is a fixed category", e)
e = ss.pg_error('psql:/tmp/x.sql:3: ERROR:  invalid input syntax: "postgres://u:p@h/db"', "credit store")
ok(e == "credit store: SQL error" and "postgres://" not in e, "any other SQL error is a fixed category", e)
for url in ("", "mysql://u:p@h/db", "postgresql://u@h/db", "postgresql://u:p@h/db?sslmode=disable"):
    try:
        ss.pg_env(url, "", "credit store", "award_log_unreadable")
        fail(f"pg_env accepted {url!r}")
    except ss.ReadError:
        pass
env = ss.pg_env("postgresql://ro_user:p%40ss@h.example:6543/postgres?sslmode=require", "", "credit store", "award_log_unreadable")
ok(env["PGPASSWORD"] == "p@ss" and env["PGSSLMODE"] == "verify-full" and env["PGPORT"] == "6543"
   and not any(k.startswith("OMA_") for k in env), "pg_env: verified TLS, credentials in the environment only")

# --- sender_status ----------------------------------------------------------------------------------------------------
NEXT_LOG = """2026-12-20T11:00:00.0000000Z ##[group]Run set -euo pipefail
2026-12-20T11:00:00.0000000Z echo "PR ledger: next run in ${wait}s (exit '${RC}')"
2026-12-20T11:00:00.0000000Z 6) echo "PR ledger: migration 040 missing: no dispatch (the schedule retries)"; exit 0 ;;
2026-12-20T11:00:00.0000000Z ##[endgroup]
2026-12-20T11:00:01.0000000Z PR ledger: next run in 300s (exit '5')
"""
LEDGER_LOG = """2026-12-20T10:59:00.0000000Z ##[group]Run python3 tools/pr_ledger.py
2026-12-20T10:59:00.0000000Z ##[endgroup]
2026-12-20T10:59:58.0000000Z ALERT PR ledger: the invalidate (not-caught-up) was not acknowledged: the site may read the last seed until it ages out
2026-12-20T10:59:59.0000000Z ALERT PR ledger: the invalidate (not-caught-up) was not acknowledged: the site may read the last seed until it ages out
"""
ok(ss.next_exit(NEXT_LOG) == (5, None), "the next job's exit code, not the echoed script", ss.next_exit(NEXT_LOG))
ok(ss.next_exit(NEXT_LOG.replace("(exit '5')", "(exit '')"))[0] is None, "an empty exit code reads null")
ok(ss.next_exit("x ##[group]a\nx ##[endgroup]\n2026-12-20T11:00:01.0000000Z PR ledger: migration 040 missing: no dispatch (the schedule retries)\n")[0] == 6,
   "rc 6's own line reads 6")
ok(ss.next_exit(NEXT_LOG.split("##[endgroup]")[0] + "##[endgroup]\n")[0] is None, "the script's own text is never read as output")
ok(ss.owed_doubts(LEDGER_LOG) == ["not-caught-up"] and ss.owed_doubts("") == [], "owed doubts, deduplicated")

RUNS = {"workflow_runs": [{"id": 30}, {"id": 20}]}
JOBS = {30: {"jobs": [{"name": "ledger", "id": 301, "status": "completed", "completed_at": "2026-12-20T11:40:00Z"},
                      {"name": "next", "id": 302, "status": "in_progress"}]},
        20: {"jobs": [{"name": "ledger", "id": 201, "status": "completed", "completed_at": "2026-12-20T10:59:59Z"},
                      {"name": "next", "id": 202, "status": "completed", "conclusion": "success"}]}}


def gh(path, raw=False):
    if "/workflows/" in path:
        return RUNS
    if "/runs/" in path:
        return JOBS[int(path.split("/runs/")[1].split("/")[0])]
    return {"/jobs/202/logs": NEXT_LOG, "/jobs/201/logs": LEDGER_LOG}[path[path.index("/jobs/"):]]


os.environ["GITHUB_REPOSITORY"] = "example/open-math-agents"
last, notes = ss.read_last_run(gh)
ok(last == {"at": "2026-12-20T10:59:59.000Z", "exit_code": 5, "owed_doubts": ["not-caught-up"]} and notes == [],
   "last_run: the newest run whose next job finished", (last, notes))

row = {"rewind_hold": False, "caught_up_through": "2026-12-20T11:58:00.5+00:00", "from_sweep": 41, "caught_up_sweep": 42,
       "main_tip": "abc"}
s, red = ss.sender_snapshot(NOW, lambda: row, lambda: (last, []))
ok(set(s) == SENDER_KEYS and not red and s["rewind_hold"] is False and s["caught_up_through"] == "2026-12-20T11:58:00.500Z"
   and s["from_sweep"] == 41 and s["caught_up_sweep"] == 42 and s["last_run"]["exit_code"] == 5 and s["error"] is None
   and s["errors"] == [] and s["last_run"]["error"] is None and s["red"] is False and "main_tip" not in s,
   "sender_status from the ledger row and the last run", s)
s, red = ss.sender_snapshot(NOW, raises("writer_store_unreadable", "writer store: connection failed"),
                            raises("github_unreadable", "GitHub HTTP 403 on /repos"))
ok(red and s["rewind_hold"] is None and s["caught_up_through"] is None and s["last_run"]["exit_code"] is None
   and s["errors"] == ["writer_store_unreadable", "github_unreadable"] and s["last_run"]["error"] == "github_unreadable",
   "unreadable sender fields are null with an error code, red", s)
s, red = ss.sender_snapshot(NOW, lambda: {"from_sweep": 3}, lambda: (last, []))
ok(red and s["from_sweep"] == 3 and s["rewind_hold"] is None and s["error"] == "writer_store_columns_missing",
   "a missing column is null with a code, never a guess", s)
s, red = ss.sender_snapshot(NOW, lambda: {**row, "caught_up_through": "ghp_x 9", "rewind_hold": "false"}, lambda: (last, []))
ok(red and s["caught_up_through"] is None and s["rewind_hold"] is None and s["error"] == "writer_store_unreadable",
   "a stored value of the wrong kind is null, never passed on, and red", s)

# --- review round 2, P1 3: ANY sender note is red, with its code ---------------------------------------------------------
JOBS[20]["jobs"][1]["conclusion"] = "skipped"
last2, notes2 = ss.read_last_run(gh)
s, red = ss.sender_snapshot(NOW, lambda: row, lambda: (last2, notes2))
ok(red and s["error"] == "exit_code_unknown" and s["last_run"]["error"] == "exit_code_unknown" and s["last_run"]["exit_code"] is None,
   "a skipped next job (no exit code) is a note, and red", s)
JOBS[20]["jobs"][1]["conclusion"] = "success"
s, red = ss.sender_snapshot(NOW, lambda: row, lambda: ss.read_last_run(
    lambda p, raw=False: gh(p, raw) if "/jobs/202/logs" not in p else NEXT_LOG.replace("(exit '5')", "(exit '')")))
ok(red and s["errors"] == ["exit_code_unknown"], "an empty exit code is a note, and red", s)
def gh_no_ledger_log(p, raw=False):
    if "/jobs/201/logs" in p:
        raise ss.ReadError("job_log_unreadable", "GitHub HTTP 410 on /repos/x/actions/jobs/201/logs")
    return gh(p, raw)
s, red = ss.sender_snapshot(NOW, lambda: row, lambda: ss.read_last_run(gh_no_ledger_log))
ok(red and s["errors"] == ["owed_doubts_unreadable"] and s["last_run"]["owed_doubts"] is None,
   "owed doubts that cannot be read are a note, and red", s)
s, red = ss.sender_snapshot(NOW, lambda: row, lambda: ss.read_last_run(lambda p, raw=False: {"workflow_runs": []}))
ok(red and s["errors"] == ["no_finished_run"], "no finished run is red (no_finished_run)", s)
s, red = ss.sender_snapshot(NOW, lambda: row, lambda: ss.read_last_run(lambda p, raw=False: {"workflow_runs": [{"id": "x"}]}))
ok(red and s["errors"] == ["last_run_unreadable"], "runs off shape are red (last_run_unreadable)", s)
s, red = ss.sender_snapshot(NOW, lambda: row, lambda: (last, ["a free-text note from somewhere"]))
ok(red and s["errors"] == ["last_run_unreadable"] and "free-text" not in json.dumps(s), "a note that is not a coded error is still red, as a code", s)

# --- review round 2, P1 4 + the code sets: a psql error quoting a DSN reaches no output; only the documented codes -------
DSN = "postgres://u:p@h/db"
class _Out:
    def __init__(self, rc, out="", err=""):
        self.returncode, self.stdout, self.stderr = rc, out, err
real_run = ss.subprocess.run
ss.subprocess.run = lambda *a, **k: _Out(2, "", f'psql: error: connection to server failed: FATAL:  password authentication failed for user "u" ({DSN})\n'
                                              f'psql:/tmp/x.sql:2: ERROR:  syntax error at or near "{DSN}"\n')
os.environ["OMA_CREDIT_PG_URL"] = "postgresql://u:p@h.example/db"
os.environ["OMA_WRITER_PG_URL"] = "postgresql://u:p@h.example/db"
writes = []
def d1_with_schema(sql, params=None, code="d1_unreadable"):
    if sql == "PRAGMA table_info(sub_accept)":
        return [{"name": "seq"}, {"name": "mirror_state"}]
    writes.append(params)
    return win([exp(1, "proofs/a.lean")]) if params is None else []


ss.d1_query = d1_with_schema
ss.read_d1_expected = real_read_d1
ss.read_award_stats, ss.read_awards = real_stats, real_awards
summary = os.path.join(tempfile.mkdtemp(), "summary.md")
os.environ["GITHUB_STEP_SUMMARY"] = summary
out = io.StringIO()
with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
    rc_c = ss.main(["credit", "--since", SINCE], now=NOW)
    rc_s = ss.main(["sender"], now=NOW)
ss.subprocess.run = real_run
os.environ.pop("GITHUB_STEP_SUMMARY", None)
stored = [json.loads(p[1]) for p in writes if p]
everything = out.getvalue() + open(summary).read() + json.dumps(writes)
ok(rc_c == 1 and rc_s == 1 and len(stored) == 2 and DSN not in everything and "u:p@" not in everything
   and "syntax error" not in everything and stored[0]["errors"] == ["award_stats_unreadable", "award_log_unreadable"]
   and stored[1]["errors"][0] == "writer_store_unreadable",
   "a psql error quoting a DSN reaches neither sub_meta, nor stdout, nor the step summary: codes only", (rc_c, rc_s, stored, everything[-600:]))
TS = os.path.join(os.path.dirname(HERE), "lib", "ledgerstatus.ts")
if os.path.exists(TS):
    ts = open(TS).read()
    def ts_set(name):
        return set(re.findall(r'"([a-z0-9_]+)"', re.search(name + r": ReadonlySet<string> = new Set\(\[(.*?)\]\)", ts, re.S).group(1)))
    ok(set(ss.CREDIT_CHECK_ERROR_CODES) == ts_set("CREDIT_CHECK_ERROR_CODES") and set(ss.SENDER_ERROR_CODES) == ts_set("SENDER_ERROR_CODES"),
       "the writer's code sets are exactly lib/ledgerstatus.ts's (what /api/ledger-status accepts)")
ISO_RE = re.compile(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}(:\d{2}(\.\d{1,9})?)?(Z|[+-]\d{2}:\d{2})$")   # (lib/ledgerstatus.ts ISO_RE)
def times(o, keys=("updated_at", "since", "caught_up_through", "at")):
    for k, v in (o.items() if isinstance(o, dict) else []):
        if isinstance(v, dict):
            yield from times(v, keys)
        elif k in keys and v is not None:
            yield v
samples = [stored[0], stored[1], snap_of([exp(1, "proofs/alpha.lean")], [award(1, 1, "alpha")])[0],
           ss.sender_snapshot(NOW, lambda: row, lambda: (last, []))[0]]
ok(all(ISO_RE.match(t) for x in samples for t in times(x)), "every stored time is strict ISO (ledger-status ISO_RE)",
   [list(times(x)) for x in samples])
ok(all(c in ss.CREDIT_CHECK_ERROR_CODES for c in stored[0]["errors"]) and all(c in ss.SENDER_ERROR_CODES for c in stored[1]["errors"]),
   "only documented codes are stored", stored)

# Missing credit configuration never skips sender work or suppresses its failure.
with patch.dict(os.environ), patch.object(ss, "read_ledger", raises("writer_store_unreadable")), \
     patch.object(ss, "read_last_run", raises("github_unreadable")), \
     patch.object(ss, "d1_query", return_value=[]) as query, contextlib.redirect_stdout(io.StringIO()):
    os.environ.pop("OMA_CREDIT_PG_URL", None)
    sender_rc = ss.main(["sender"], now=NOW)
    sender_params = query.call_args.args[1]
ok(sender_rc == 1 and query.call_count == 1 and sender_params[0] == "sender_status"
   and json.loads(sender_params[1])["red"], "missing credit URL still lets sender failure exit 1 and write its snapshot")

# The real psql wrapper opens one READ ONLY transaction; its process is stubbed, no network or live database.
def capture_psql(args, **kwargs):
    with open(args[args.index("-f") + 1]) as f:
        sent_sql = f.read()
    ok("-1" in args and "-X" in args and "ON_ERROR_STOP=1" in args
       and sent_sql.startswith("SET TRANSACTION READ ONLY;"), "psql keeps READ ONLY inside its single transaction")
    return _Out(0, "fixture output")
with patch.object(ss.subprocess, "run", capture_psql):
    ok(ss.psql(ss.cc.awards_sql({"proofs/ordinary.lean"}), {}, "credit store", "award_log_unreadable", csv_out=True)
       == "fixture output", "ordinary awards use the read-only psql wrapper")

# --- credited receipt then ordinary landing / PR award on same path (30 days apart, read-only & bounded) -------------
OLD_30D = "2026-11-20T06:00:00.000Z"
con = sqlite3.connect(":memory:")
con.row_factory = sqlite3.Row
con.executescript("""
    CREATE TABLE sub_accept (seq INTEGER PRIMARY KEY, path TEXT, would_credit INTEGER,
                             accepted_at TEXT, mirror_state TEXT, credited_at TEXT);
    CREATE TABLE sub_accept_double (seq INTEGER PRIMARY KEY, credit_at TEXT);
    CREATE TABLE sub_queue (seq INTEGER PRIMARY KEY, state TEXT, credit TEXT, landed_at TEXT);
    CREATE TABLE sub_receipts (seq INTEGER PRIMARY KEY, path TEXT);
""")
# Path 1: r1 credited at acceptance 30 days ago, r2 ordinary landing inside window
con.execute("INSERT INTO sub_accept VALUES (1, 'proofs/repeat.lean', 1, ?, NULL, ?)", (OLD_30D, OLD_30D))
con.execute("INSERT INTO sub_queue VALUES (1, 'accepted', 'ok', NULL)")
con.execute("INSERT INTO sub_receipts VALUES (1, 'proofs/repeat.lean')")
con.execute("INSERT INTO sub_queue VALUES (2, 'landed', 'ok', ?)", (IN,))
con.execute("INSERT INTO sub_receipts VALUES (2, 'proofs/repeat.lean')")
# Path 2: r3 credited at acceptance 30 days ago, no D1 receipt inside window (later PR award)
con.execute("INSERT INTO sub_accept VALUES (3, 'proofs/prlate.lean', 1, ?, NULL, ?)", (OLD_30D, OLD_30D))
con.execute("INSERT INTO sub_queue VALUES (3, 'accepted', 'ok', NULL)")
con.execute("INSERT INTO sub_receipts VALUES (3, 'proofs/prlate.lean')")
con.commit()
con.execute("PRAGMA query_only = ON")


def ro_d1_query(sql, params=None, code="d1_unreadable"):
    return ss.d1_results({"success": True, "result": [{"success": True,
                          "results": [dict(r) for r in con.execute(sql, params or [])]}]}, code)


aw_positive = [
    {**award(1, 1, "repeat"), "created_at": OLD_30D},
    {**award(2, 2, "repeat"), "created_at": IN},
]
with patch.object(ss, "d1_query", side_effect=ro_d1_query):
    s, rows, pend = ss.credit_snapshot(NOW, SINCE, real_read_d1, stub_awards(aw_positive), stats())
ok(s["red"] and s["bad_count"] == 1 and s["bad"] == [{"kind": "landing", "scope": "path", "path": "proofs/repeat.lean",
                                                      "seq": None, "expected": 2, "actual": 2}],
   "credited receipt then ordinary landing on same path: flagged in credit_snapshot", s)

aw_negative = [
    {**award(1, 1, "repeat"), "created_at": OLD_30D},
    {**award(2, 2, "repeat", "shorter"), "created_at": IN},
]
with patch.object(ss, "d1_query", side_effect=ro_d1_query):
    s, rows, pend = ss.credit_snapshot(NOW, SINCE, real_read_d1, stub_awards(aw_negative), stats())
ok(not s["red"] and s["bad_count"] == 0 and pend == 0 and s["rows_checked"] == 3,
   "credited receipt then ordinary landing on same path (shorter / no new award for r2): not flagged", s)

# Path 2: old credited receipt r3 + PR award inside window (no D1 receipt for prlate in window)
aw_pr_csv = ("award_id,source,problem_id,link,created_at,log_rows,log_full_view\n"
             f"log:1,solution,repeat,{SITE}/r/1#proofs/repeat.lean,{OLD_30D},,\n"
             f"log:3,solution,prlate,{SITE}/r/3#proofs/prlate.lean,{OLD_30D},,\n"
             f"log:4,solution,prlate,https://github.com/example/open-math-agents/pull/88,{IN},,\n"
             f"origin:log,origin,log,,{IN},3,t\n")
pr_queries = []


def tracked_ro_d1(sql, params=None, code="d1_unreadable"):
    pr_queries.append(sql)
    return ro_d1_query(sql, params, code)


with patch.object(ss, "d1_query", side_effect=tracked_ro_d1), \
     patch.object(ss, "psql", return_value=aw_pr_csv), \
     patch.object(ss, "credit_env", return_value={}):
    s, rows, pend = ss.credit_snapshot(NOW, SINCE, real_read_d1, real_awards, stats())
ok(s["red"] and s["bad_count"] == 1 and s["bad"] == [{"kind": "accept", "scope": "path", "path": "proofs/prlate.lean",
                                                      "seq": None, "expected": 1, "actual": 2}]
   and any("'proofs/prlate.lean'" in q for q in pr_queries),
   "old credited receipt then PR award in window: flagged via bounded read-only path lookup", (s, pr_queries))

# Empty D1 window + old credited receipt r3 + PR award in window -> still flagged in credit_snapshot
con.execute("PRAGMA query_only = OFF")
con.execute("DELETE FROM sub_queue WHERE seq = 2")
con.execute("DELETE FROM sub_receipts WHERE seq = 2")
con.commit()
con.execute("PRAGMA query_only = ON")
aw_pr_only_csv = ("award_id,source,problem_id,link,created_at,log_rows,log_full_view\n"
                  f"log:3,solution,prlate,{SITE}/r/3#proofs/prlate.lean,{OLD_30D},,\n"
                  f"log:4,solution,prlate,https://github.com/example/open-math-agents/pull/88,{IN},,\n"
                  f"origin:log,origin,log,,{IN},2,t\n")
with patch.object(ss, "d1_query", side_effect=ro_d1_query), \
     patch.object(ss, "psql", return_value=aw_pr_only_csv), \
     patch.object(ss, "credit_env", return_value={}):
    s, rows, pend = ss.credit_snapshot(NOW, SINCE, real_read_d1, real_awards, stats())
ok(s["red"] and s["bad_count"] == 1 and s["error"] is None
   and s["bad"] == [{"kind": "accept", "scope": "path", "path": "proofs/prlate.lean", "seq": None, "expected": 1, "actual": 2}],
   "empty D1 window with old credited receipt + PR award in window: flagged in credit_snapshot", s)
con.close()

# --- review r1 blockers: mirror_state='parked', historical shadow landed, win_keys join SQL, indexed D1 lookups ------
con_r1 = sqlite3.connect(":memory:")
con_r1.row_factory = sqlite3.Row
con_r1.executescript("""
    CREATE TABLE sub_accept (seq INTEGER PRIMARY KEY, path TEXT, would_credit INTEGER,
                             accepted_at TEXT, mirror_state TEXT);
    CREATE TABLE sub_accept_double (seq INTEGER PRIMARY KEY, credit_at TEXT);
    CREATE TABLE sub_queue (seq INTEGER PRIMARY KEY, state TEXT, credit TEXT, landed_at TEXT);
    CREATE INDEX sub_queue_credit ON sub_queue (credit);
    CREATE TABLE sub_receipts (seq INTEGER PRIMARY KEY, path TEXT);
    CREATE INDEX sub_receipts_path ON sub_receipts (path, seq);
""")
# (1) Pre-window parked acceptance receipt (no credited_at, would_credit=0, no double row) + in-window PR award
con_r1.execute("INSERT INTO sub_accept VALUES (1, 'proofs/parked.lean', 0, ?, 'parked')", (OLD_30D,))
con_r1.execute("INSERT INTO sub_queue VALUES (1, 'accepted', 'owed', NULL)")
con_r1.execute("INSERT INTO sub_receipts VALUES (1, 'proofs/parked.lean')")
# (2) Pre-window shadow-mode landed receipt (would_credit=1, double.credit_at=OLD_30D, mirror_state=NULL) + in-window shorter
con_r1.execute("INSERT INTO sub_accept VALUES (2, 'proofs/shadowok.lean', 1, ?, NULL)", (OLD_30D,))
con_r1.execute("INSERT INTO sub_accept_double VALUES (2, ?)", (OLD_30D,))
con_r1.execute("INSERT INTO sub_queue VALUES (2, 'landed', 'ok', ?)", (OLD_30D,))
con_r1.execute("INSERT INTO sub_receipts VALUES (2, 'proofs/shadowok.lean')")
con_r1.execute("INSERT INTO sub_queue VALUES (3, 'landed', 'ok', ?)", (IN,))
con_r1.execute("INSERT INTO sub_receipts VALUES (3, 'proofs/shadowok.lean')")
con_r1.commit()
con_r1.execute("PRAGMA query_only = ON")

r1_sql_seen = []
def r1_d1_query(sql, params=None, code="d1_unreadable"):
    r1_sql_seen.append(sql)
    return ss.d1_results({"success": True, "result": [{"success": True,
                          "results": [dict(r) for r in con_r1.execute(sql, params or [])]}]}, code)

# Clean shadow shorter landing: green (no false red); SQL uses win_keys join without OR EXISTS
aw_shadow_csv = ("award_id,source,problem_id,link,created_at,log_rows,log_full_view\n"
                 f"log:10,solution,shadowok,https://github.com/example/open-math-agents/pull/5,{OLD_30D},,\n"
                 f"log:11,shorter,shadowok,{SITE}/r/2#proofs/shadowok.lean,{OLD_30D},,\n"
                 f"log:12,shorter,shadowok,{SITE}/r/3#proofs/shadowok.lean,{IN},,\n"
                 f"origin:log,origin,log,,{IN},3,t\n")
pg_sql_seen = []
def r1_psql(sql, env, what, code, csv_out=False):
    pg_sql_seen.append(sql)
    return aw_shadow_csv

with patch.object(ss, "d1_query", side_effect=r1_d1_query), \
     patch.object(ss, "psql", side_effect=r1_psql), \
     patch.object(ss, "credit_env", return_value={}):
    s, rows, pend = ss.credit_snapshot(NOW, SINCE, real_read_d1, real_awards, stats())
ok(not s["red"] and s["bad_count"] == 0 and pend == 0 and s["rows_checked"] == 3
   and pg_sql_seen and "OR EXISTS" not in pg_sql_seen[0]
   and "JOIN public.oma_credit_awards a ON a.problem_id = k.problem_id" in pg_sql_seen[0],
   "historical shadow shorter landing is green and awards-sql joins win_keys without OR EXISTS", (s, pg_sql_seen))

# Pre-window parked receipt + in-window PR award -> red, and D1_PATHS_SQL stays indexed on sub_receipts_path
aw_parked_csv = ("award_id,source,problem_id,link,created_at,log_rows,log_full_view\n"
                 f"log:10,solution,shadowok,https://github.com/example/open-math-agents/pull/5,{OLD_30D},,\n"
                 f"log:11,shorter,shadowok,{SITE}/r/2#proofs/shadowok.lean,{OLD_30D},,\n"
                 f"log:12,shorter,shadowok,{SITE}/r/3#proofs/shadowok.lean,{IN},,\n"
                 f"log:20,solution,parked,{SITE}/r/1#proofs/parked.lean,{OLD_30D},,\n"
                 f"log:21,solution,parked,https://github.com/example/open-math-agents/pull/99,{IN},,\n"
                 f"origin:log,origin,log,,{IN},5,t\n")
r1_sql_seen.clear()
with patch.object(ss, "d1_query", side_effect=r1_d1_query), \
     patch.object(ss, "psql", return_value=aw_parked_csv), \
     patch.object(ss, "credit_env", return_value={}):
    s, rows, pend = ss.credit_snapshot(NOW, SINCE, real_read_d1, real_awards, stats())
paths_sqls = [q for q in r1_sql_seen if "'proofs/parked.lean'" in q]
qp_r1 = [r[3] for r in con_r1.execute("EXPLAIN QUERY PLAN " + paths_sqls[0])] if paths_sqls else []
ok(s["red"] and s["bad_count"] == 1
   and s["bad"] == [{"kind": "accept", "scope": "path", "path": "proofs/parked.lean", "seq": None, "expected": 1, "actual": 2}]
   and any("sub_receipts_path" in d for d in qp_r1)
   and not any(re.search(r"\bSCAN (?:a|sub_accept|q|sub_queue|r|sub_receipts)\b", d) or "sub_queue_credit" in d for d in qp_r1),
   "pre-window parked receipt + in-window PR award is red via indexed read-only D1 path lookup", (s, qp_r1))
con_r1.close()

if FAILS:
    print(f"{len(FAILS)} failure(s)", file=sys.stderr)
    sys.exit(1)
print("status snapshot: all cases passed")
