# Credit check every 15 minutes

`.github/workflows/credit-check.yml` runs `tools/status_snapshot.py` every 15 minutes (and on `workflow_dispatch`, with
an optional `since`). It writes the two snapshots `GET /api/ledger-status` passes through
([ledger-status.md](ledger-status.md)): D1 `sub_meta` keys `credit_check_last` and `sender_status`.

## What it does

- **credit** — `tools/credit_check.py`'s own check (its `D1_SQL`, `awards_sql`, `load_awards`, `run_check`, imported,
  reused by the snapshot builder) from `since` (or the last `CREDIT_CHECK_WINDOW_HOURS` hours, default 168 h / 7 days;
  held credit can be paid 48 h later; `--since` keeps precedence). D1 is read through the Cloudflare D1 HTTP API, and
  the award log (`public.oma_credit_awards`, defined in `supabase/pending-review/058_credit_awards.sql` and
  `059_credit_check_role.sql` on branch `claude/credit-awards-058`, commit `3f832e2`, of `julianibarz/open-math-agents` —
  not merged to `main` yet; `main`'s `supabase/migrations/041_account_mail.sql` is unrelated) through `psql -1` in a
  `READ ONLY` transaction. Acceptance receipts require exactly
  one `new` award with their `receipt_seq` and path; ordinary receipts allow at most one. This includes
  ordinary `sub_queue` receipts with `credit = 'ok'` and `landed_at >= since`, even without a
  `sub_accept` row or after an acceptance outside the window. `sub_receipts.path`, keyed by the queue row's `seq`, supplies the path;
  `updated_at` does not select the window. If `landed_at` is absent, an acceptance's `accepted_at` supplies the time.
  A receipt already selected through acceptance is checked only once.
  Landings still awaiting credit are also included to report pending work; refused ordinary landings are excluded.
  **Count credited receipts in any state**, including `queued` or `rejected` after a requeue:
  `sub_accept.credited_at` or `mirror_state` of `pending`/`done`/`parked` retains acceptance receipts, and `sub_queue.credit = 'ok'`
  retains other credited receipts (historical `state = 'landed'` shadow rows without `credited_at` or `mirror_state` are
  classified as ordinary landings). The acceptance window uses `sub_accept_double.credit_at`, then `credited_at`, then
  `accepted_at` when `would_credit = 1` or the mirror state is `pending`/`done`/`parked`.
  Each automatic D1 read first runs read-only `PRAGMA table_info(sub_accept)`. When `credited_at` is missing, the query
  omits that column and uses queue credit plus mirror state alongside the existing acceptance eligibility rule.
  A missing optional column alone never makes the check red; no migration or schema write is attempted.
  For manual `d1-sql` exports, add `--has-credited-at` only when the schema probe lists the column.
  The per-path rule groups by the canonical file path and allows at most one `new` award of **any** identity or age
  (including a PR or a reduction's `#closed` parent credit). For every path that has a credited/expected receipt or a
  `new` award in the window, the check compares against **all** credited receipts and **all** awards of that path (not
  only those in the window), keeping reads bounded by the set of paths in the window and strictly read-only. If
  acceptance receipts are present, exactly one acceptance
  receipt and its own `new` award are required. No proof-content/hash grouping is added. Acceptance and ordinary
  receipts share that path check. For example, r1 credited at acceptance (even outside the window), followed by
  credited r2 or a PR award on the same path counts both receipts and both awards; two `new` awards make that path bad,
  whereas an ordinary landing r2 without a `new` award (e.g. a shorter proof) is not flagged.
  **`shorter` events remain excluded** from both counts: one `new` plus a `shorter` is good; a `shorter` alone does
  not fill a missing acceptance `new` award. `bad[]` keeps `scope`, `path`, `seq`, `expected`, and `actual`, and adds `kind`:
  `accept` for the existing rule, `landing` for ordinary landings (also for a path involving both kinds).
  A missing award counts only
  once the landing and the credit are no longer pending (`queued`/`claimed`, or landed/accepted with the credit not yet
  `ok`/`refused`, for example `owed` until the site lane's claim closes). Pending rows are not bad. **Red** means a bad
  or unknown row, any failed read, or any of the fail-closed codes below. When a read fails, `rows_checked` and
  `bad_count` are `null` and `error` names the read; a failed read is never written as "0 bad". `bad[]` is cut to stay under 60,000 characters, and
  `bad_count` keeps the full count. `awards_last_hour` counts the log's non-`shorter` awards created in the last hour.
- **sender** — reads `rewind_hold`, `caught_up_through`, `from_sweep` and `caught_up_sweep` from
  `merger_handoff.pr_ingest_ledger` (writer database, `READ ONLY`). It takes `last_run` from the newest
  `pr-ingest.yml` run on main whose `next` job has finished:
  - `at`: the ledger job's end time.
  - `exit_code`: the exit code that job prints (`PR ledger: next run in …s (exit 'N')`, or rc 6's own line).
  - `owed_doubts`: the invalidates `tools/pr_ledger.py` reports as unacknowledged at the end of the run
    (`ALERT PR ledger: the invalidate (<reason>) was not acknowledged`).
  
  A field that cannot be read is `null`, with a code in `error`. **Any** code makes the sender status red, notes
  included (no exit code, owed doubts unreadable, a value of the wrong kind).
- **The one write** — `INSERT INTO sub_meta (k, v) VALUES (?, ?) ON CONFLICT (k) DO UPDATE SET v = excluded.v`, only for
  those two keys. It runs even when the check is red, and then the job fails. A skipped credit check makes no credit
  snapshot write (see below). Nothing else is written: no
  `sub_accept`, no award, no credit, no point.
- **Job summary** — a few lines you can paste into Discord: RED/GREEN, bad count, rows checked, pending count,
  awards in the last hour, the first bad rows, and the sender's line.

Exit codes of `tools/status_snapshot.py`: 0 green and written **or credit skipped without a write**, 1 red and written,
3 the write failed.

## What is stored: codes and strict times only

`error` (the first code) and `errors` (every code, at most 20) hold only the codes `GET /api/ledger-status` accepts
([ledger-status.md](ledger-status.md), `lib/ledgerstatus.ts`); no upstream text is ever stored or printed (a psql or
Cloudflare message can quote a DSN, a host, a user or a token: `pg_error` keeps a fixed category for the job log, and
`_cf_errors` keeps Cloudflare's numeric codes only). Every time is strict ISO 8601 UTC with milliseconds, or `null`.
`tests/test_status_snapshot.py` checks both code sets against `lib/ledgerstatus.ts` when that file is available.
The ordinary-landing rule and the missing-secret skip introduce **no new error codes**. Invalid landing data uses
the existing `d1_rows_partial`; the existing `receipt`/`path` scopes are retained.

| code | when (credit_check_last) |
| --- | --- |
| `since_invalid` | `since` is not an ISO UTC time, or `CREDIT_CHECK_WINDOW_HOURS` is not an integer in `1..2160` |
| `award_stats_unreadable` | the award counts read failed or came back off shape |
| `award_log_empty` | the award log reads no row at all (no SELECT policy for this login, or `supabase/pending-review/058_credit_awards.sql` on branch `claude/credit-awards-058` not applied) |
| `award_log_unreadable` | the award log read failed, or a row of it cannot be read |
| `award_log_unmarked` | the export has no marker row (not the award log, or cut before its marker) |
| `award_log_incomplete` | the marker's `log_rows` differs from the rows received, the marker is not last or not alone, or this login does not see every row (`log_full_view` false: RLS without a full `USING (true)` SELECT policy for it, or a restrictive policy) |
| `d1_unreadable` | the D1 read failed |
| `d1_rows_partial` | a D1 row misses a column or has one of the wrong type (including `kind` or the landing's receipt path), a `seq` repeats, the rows differ from the statement's own `n_total` (`COUNT(*) OVER ()` over acceptance and landing rows), one of the four D1 sources is not a base table, or a credit/landing time does not parse |
| `d1_window_empty` | no expected receipt in the window: nothing is proven, so never green |
| `input_off_shape` | anything else the check cannot vouch for (a path the store cannot key, a repeated `award_id`) |

| code | when (sender_status) |
| --- | --- |
| `writer_store_unreadable` | the ledger row read failed, or a value is of the wrong kind |
| `writer_store_columns_missing` | a column of the ledger row is missing (040 revision 10 not applied) |
| `github_unreadable` | a GitHub API read failed |
| `no_finished_run` | no finished `pr-ingest.yml` run on main in the last 10 |
| `job_log_unreadable` | a job log could not be read |
| `exit_code_unknown` | the `next` job printed no exit code, was skipped, or its log could not be read |
| `owed_doubts_unreadable` | the ledger job's log (owed invalidates) could not be read |
| `last_run_unreadable` | the runs or jobs came back off shape |

`last_run.error` is the last run's first code. `from_sweep` and `caught_up_sweep` are stored as integers (sweep
numbers); `/api/ledger-status` currently reads those two as times, so it shows `null` for them (see Notes).

## Secrets and variables

| name | kind | status |
| --- | --- | --- |
| `CLOUDFLARE_API_TOKEN` | secret | existing (deploy-cloudflare.yml; needs D1 read and write on `oma-submissions`) |
| `OMA_WRITER_PG_URL`, `OMA_WRITER_PG_CA_PEM` | secret, variable | existing (pr-ingest.yml) |
| `OMA_CREDIT_PG_URL` | secret | **new**: a read-only login on the credit store (the Supabase Postgres behind `lib/db.ts`) |
| `OMA_CREDIT_PG_CA_PEM` | variable | **new, optional**: that endpoint's root CA (Supabase's), PEM |
| `CREDIT_CHECK_SINCE` | variable | **new, optional**: a fixed window start (ISO UTC, for example the credit go-live); takes precedence over `CREDIT_CHECK_WINDOW_HOURS` |
| `CREDIT_CHECK_WINDOW_HOURS` | variable | **new, optional**: rolling window length in hours (positive integer `1..2160`, default `168` = 7 days; held credit can be paid 48 h later); invalid values fail closed with `since_invalid` |

If `OMA_CREDIT_PG_URL` is unset or empty, `tools/status_snapshot.py credit` exits **0**, prints
`::notice::credit check skipped: OMA_CREDIT_PG_URL not set`, and adds the line
`credit check skipped: OMA_CREDIT_PG_URL not set` to the GitHub job summary. It performs no credit reads and writes
**nothing** to `credit_check_last`: an existing snapshot keeps its original timestamp and ages normally; if none
exists, none is created. It never publishes a misleading "0 bad" result or a new skipped-state shape, so no site
change is needed for the skip. The sender step still runs and can fail the job. `CLOUDFLARE_API_TOKEN` handling is
unchanged. A nonempty but invalid credit URL remains a read error, not a skip.

A read-only login for the credit store (`supabase/pending-review/059_credit_check_role.sql`, alongside
`058_credit_awards.sql` on branch `claude/credit-awards-058`, commit `3f832e2`, of `julianibarz/open-math-agents` — not
merged to `main` yet) is for the owner to review and apply; it is not applied here. RLS is on for
`public.oma_credit_awards`, and without a policy a login other than the owner reads **zero rows**. The job refuses that
case (red, `award_log_empty`), and any narrower policy too (red, `award_log_incomplete`): the policy must be `using (true)`
for this login, with no restrictive policy, so that it sees every award (a hidden row could hide a double award).

```sql
create role oma_credit_check login password '<generated>';
alter role oma_credit_check set default_transaction_read_only = on;
grant usage on schema public to oma_credit_check;
grant select on public.oma_credit_awards to oma_credit_check;
create policy oma_credit_check_read on public.oma_credit_awards for select to oma_credit_check using (true);
```

## Notes

- Each configured run probes the `sub_accept` schema and reads acceptance and queue receipts for the window plus all
  earlier credited receipts on those active paths (and, when a window award touches a path with no in-window D1 receipt,
  performs a bounded read-only D1 lookup for those paths): the window's `COALESCE(...)` cannot use `sub_accept_at`.
  Expect about 96 runs a day. Award rows remain unbounded in time for each active path, as the per-path rule requires.
- In `sender_status`, `from_sweep` and `caught_up_sweep` are sweep **numbers** (bigint columns in 040), even though
  ledger-status.md's example shows them as ISO. They are stored as integers; the page shows them as `null` until
  `lib/ledgerstatus.ts` reads them as integers. `sender_status` also has `red`, `error` and `errors` (codes).
- Tests: `python3 -I -B tests/test_credit_check.py` and `python3 -I -B tests/test_status_snapshot.py` (self-contained
  SQLite fixtures and stubbed D1/award reads; no network or live database).
