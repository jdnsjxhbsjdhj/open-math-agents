# Proofs on main whose reduction is not registered

A step proof (`proofs/<reduction>.H<k>.lean`) is credited against its reduction's row in the credit store
(`public.oma_reductions`, written by `app/api/verdict` registerReduction when the reduction's own credit lands).
When the reduction file is on main but that row is missing (its credit call failed or was dropped), every credit call
for the proofs under it fails, and the proofs show no credit on the site although they are on main.

What the site answers today:

- `app/api/verdict/route.ts` missingStep (about lines 34-47): a step the store does not know answers
  `step_not_registered_yet` (409, retryable) when the site reads the reduction file on main, `step_check_unavailable`
  (503) when GitHub cannot say, and the final `unknown_step` only when the file read says it is missing.
- `lib/creditbatch.ts` (about line 67): in `/api/verdict/batch` every `unknown_step` / `unknown_target` is turned into
  `step_not_registered_yet` (503), because another item of the same batch may register the parent.
- `tools/credit_retries.py` keeps `step_not_registered_yet` waiting (`DRAIN_WAITS`) but nothing registers the
  reduction, so such a proof waits until someone replays the reduction's pull request. The scan below finds them.

## 1. The scan (read only)

`tools/unregistered_reductions.py` lists every `reductions/*.lean` on main whose id is not in `oma_reductions`, and
every proof whose parent reduction is one of them. The registered ids come from Postgres as in
`tools/credit_check.py`: the tool prints one `SET TRANSACTION READ ONLY` SELECT, you run it and pass the export.

```sh
python3 tools/unregistered_reductions.py sql > registered.sql
psql "$URL" -X -q -1 --csv -v ON_ERROR_STOP=1 -f registered.sql > registered.csv   # or the Supabase SQL editor, CSV
python3 tools/unregistered_reductions.py scan --registered registered.csv --main . > unregistered.tsv
```

The TSV columns are kind (`reduction` or `proof`), id, path, parent. The counts go to stderr. Exit 0 means nothing is
unregistered, 1 means some are, 2 means a fixed error code (`registered_unreadable`, `registered_partial`: fewer rows
than `n_total`, `registered_empty`, `main_unreadable`). Nothing is written.

## 2. The backfill

The way to credit these proofs is to register their reductions first (replay each reduction's pull request through
`tools/credit_backfill.py`), and then let the waiting `step_not_registered_yet` credits land. Note that
`tools/credit_backfill.py` skips a pull request that already has a ledger line (line about 353, `in_ledger`), unless
the backfill's id is in `NO_LEDGER_CHECK` (line 55). A reduction whose earlier credit call left a ledger line but no
registration is skipped unless its backfill id is added there.
