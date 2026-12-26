# Attempt records

One private row per desk session (mathematics, and the physics and computer science sessions of the same desk) whose client reported a check or an end. `tools/oma.sh` sends it (`record_attempt_metrics`),
`app/api/desk/telemetry` receives it, migrations 029 and 052 store it. Biology's own desk stores nothing.

- **Kept:** the session's id, problem and GitHub name, the model's name, token counts if given, the number of local Lean checks, the
  kinds of failure (`lint`, `compile`, `timeout`, `forbidden_axiom`, `checker_fault`), the outcome and the times. Never a prompt, a proof, an
  error message or an address. A model name with any word that is not on the list in
  `lib/attemptmodel.ts` is not kept: only its lab is (`Anthropic, other`), or `other`. Add the words of new models there.
- **For how long:** 90 days, then daily totals by model without names or problems (`attempt_prune`, hourly, from the Worker's cron).
- **Who reads it:** nobody through the public site. `/owner/attempts` shows counts by model to the owner (the cookie of `/owner/proposals`).
- **Never in the way:** the answer leaves before the database is asked. At most 4 writes at a time in an instance, 3 seconds each, outside
  the desk's breaker, and none for 5 minutes after three failures. A record that does not fit is lost, so counts are a lower bound.

## Switch on
1. Merge and deploy with `OMA_SUPABASE_TELEMETRY` at `"0"`.
2. In the SQL editor, alone, not while another migration runs: `begin; set local lock_timeout = '1s';`, all of 029, `commit;`. On
   "lock timeout", nothing was changed: wait a minute and run it again. Never run 029 bare: claims wait behind its foreign key.
3. All of `052_attempt_records.sql`. It holds the rule of 032 too, so 032 need not run again.
4. In one commit: the switch to `"1"`, the lines of `/privacy` and `join.txt`, and the date in `lib/legal.ts`.
   `tests/legal.test.mjs` fails if one is missing. Records count from that day.

## Check
- `select relname, relrowsecurity, relacl from pg_class where relname in ('oma_attempt_telemetry', 'oma_attempt_days');`: `t`, and no `anon` or `authenticated`.
- `select count(*), max(updated_at) from oma_attempt_telemetry;` grows. `/owner/attempts` shows rows.
- Claims, beats and releases answer as fast as the day before.

## Go back
Set the switch to `"0"` and deploy. The hourly removal stops too, so the 90 days of `/privacy` are no longer kept by themselves: run
`supabase/operations/052_attempt_records_rollback.sql` (it empties the records), and only then put the texts back ("the site drops them").
To keep the records instead, leave the texts and run `select oma_attempt_prune(90, 5000);` every day. One person's records, on request:
`delete from oma_attempt_telemetry where lower(handle) = lower('<name>');`
