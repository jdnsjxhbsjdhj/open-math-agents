#!/usr/bin/env bash
# 029 and 052 (attempt records) on a scratch database made of every migration of the repository: rights, the lease rule, what
# is refused, the first outcome, the removal of old rows, the counts by model, twice each, that a claim, a beat and a release go
# on while a record is being written, and the undo. Needs PostgreSQL 13+ (psql, createdb). Run: bash tests/test_attempt_records_sql.sh
set -euo pipefail
cd "$(dirname "$0")/.."
db="oma_attempt_records_$$"
work=$(mktemp -d)
createdb "$db"
trap 'dropdb --if-exists --force "$db" >/dev/null 2>&1 || true; rm -r "$work"' EXIT
q() { psql -Xq -v ON_ERROR_STOP=1 -d "$db" "$@"; }
quiet() { q "$@" 2> >(grep -v 'NOTICE:' >&2 || true) >/dev/null; }
n=0
is() { [ "$2" = "$3" ] || { echo "FAIL: $1: expected [$3], got [$2]"; exit 1; }; n=$((n + 1)); }
q -c "do \$\$ declare r text; begin foreach r in array array['anon','authenticated','service_role'] loop
  if not exists (select 1 from pg_roles where rolname = r) then execute format('create role %I nologin', r); end if; end loop; end \$\$;"
q -c "alter default privileges in schema public grant all on tables to anon, authenticated, service_role;
  alter default privileges in schema public grant execute on functions to anon, authenticated, service_role;"
with029() { { echo "begin; set local lock_timeout = '3s';"; cat supabase/migrations/029_attempt_telemetry.sql; echo "commit;"; } > "$work/029.sql"; quiet -f "$work/029.sql"; }
# production today: everything but 029
for f in supabase/migrations/0*.sql; do case "$f" in */029_*|*/052_*) ;; *) quiet -f "$f" ;; esac; done
api() { q -At -c "select pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure)"; }
api > "$work/api0"
if q -f supabase/migrations/052_attempt_records.sql >/dev/null 2>&1; then echo "FAIL: 052 applied without 029"; exit 1; fi
is "052 without 029 leaves nothing" "$(q -At -c "select to_regclass('oma_attempt_days') is null")" t
with029; quiet -f supabase/migrations/052_attempt_records.sql; api > "$work/api1"
with029; quiet -f supabase/migrations/052_attempt_records.sql; api > "$work/api2"
is "twice: same oma_api" "$(cmp "$work/api1" "$work/api2" && echo same)" same
is "oma_api only gains lines" "$(diff "$work/api0" "$work/api1" | grep -c '^<' || true)" 0
# rights
for r in anon authenticated; do
  for t in oma_attempt_telemetry oma_attempt_days; do for p in select insert update delete; do
    is "$r $p $t" "$(q -At -c "select has_table_privilege('$r', '$t', '$p')")" f; done; done
  is "$r runs no attempt function" "$(q -At -c "select count(*) from pg_proc where proname ~ '^oma_attempt' and has_function_privilege('$r', oid, 'execute')")" 0
done
is "row security" "$(q -At -c "select bool_and(relrowsecurity) from pg_class where relname in ('oma_attempt_telemetry','oma_attempt_days')")" t
is "search_path fixed" "$(q -At -c "select count(*) from pg_proc where proname ~ '^oma_attempt' and prosecdef and 'search_path=public, pg_temp' = any(proconfig)")" 3
# records
lease() { q -At -c "insert into oma_leases (problem_id, handle, created_at, beat_at) values ('$1', '$2', now() - interval '$3', now() - interval '$3') returning id"; }
rec() { q -At -c "select oma_attempt_telemetry_record('$1', $2, $3, $4, $5, $6, $7, $8)"; }
row() { q -At -c "select $2 from oma_attempt_telemetry where lease_id = '$1'"; }
L=$(lease p1 Ada '1 hour')
is "a check" "$(rec "$L" 1 null null "'claude-opus-5-5'" "'compile'" false null)" '{"ok" : true}'
rec "$L" 1 null null null "'lint'" false null >/dev/null; rec "$L" 1 null null null null false null >/dev/null
rec "$L" 0 1200 300 null null true "'submitted'" >/dev/null
is "one row, added up" "$(row "$L" "model, lean_verification_attempts, failure_categories, outcome, input_tokens, duration_seconds between 3599 and 3700")" "claude-opus-5-5|3|{compile,lint}|submitted|1200|t"
rec "$L" 0 null null null null true "'released'" >/dev/null
is "the first outcome stays" "$(row "$L" outcome)" submitted
O=$(lease p2 Ada '25 hours')
is "a lease of yesterday" "$(rec "$O" 1 null null null null false null)" '{"error" : "unknown_lease"}'
is "an unknown lease" "$(rec 00000000-0000-4000-8000-000000000009 1 null null null null false null)" '{"error" : "unknown_lease"}'
is "two checks at once" "$(rec "$L" 2 null null null null false null)" '{"error" : "bad_telemetry"}'
is "an end without outcome" "$(rec "$L" 0 null null null null true null)" '{"error" : "bad_telemetry"}'
is "a free text as failure" "$(rec "$L" 1 null null null "'my prompt'" false null)" '{"error" : "bad_telemetry"}'
M=$(lease p3 Bob '1 minute'); rec "$M" 1 null null "'ada@example.org'" null false null >/dev/null
is "an address is not kept" "$(row "$M" model)" other
rec "$M" 1 null null "'see https://example.org'" null false null >/dev/null; is "a link is not kept" "$(row "$M" model)" other
rec "$M" 1 null null "repeat('a ', 200)" null false null >/dev/null; is "a long text is not kept" "$(row "$M" model)" other
q -c "update oma_attempt_telemetry set lean_verification_attempts = 1000 where lease_id = '$M'"; rec "$M" 1 null null null null false null >/dev/null
is "counting stops at 1,000" "$(row "$M" lean_verification_attempts)" 1000
rec "$M" 0 null null null null true "'released'" >/dev/null; is "the end is still kept" "$(row "$M" outcome)" released
# counts by model
q -c "insert into oma_solutions (problem_id, handle, pr_url, verdict) values ('p1', 'ada', 'u1', 'accepted')"
is "counts" "$(q -At -c "select x->>'model', x->>'attempts', x->>'submitted', x->>'released', x->>'accepted', x->>'people' from json_array_elements(oma_attempt_stats(7)->'models') x order by 1")" $'claude-opus-5-5|1|1|0|1|1\nother|1|0|1|0|1'
is "no name in the counts" "$(q -At -c "select oma_attempt_stats(7)::text ~* 'ada|bob|p1'")" f
# old rows
q -c "update oma_attempt_telemetry set started_at = now() - interval '91 days' where lease_id = '$L'"
is "one old row removed" "$(q -At -c "select oma_attempt_prune(90, 5000)")" '{"removed" : 1}'
is "nothing more" "$(q -At -c "select oma_attempt_prune(90, 5000)")" '{"removed" : 0}'
is "its total stays" "$(q -At -c "select model, attempts, submitted, accepted, checks from oma_attempt_days")" "claude-opus-5-5|1|1|1|3"
# while a record is being written (its transaction held open), the desk goes on, on the very same lease
H=$(lease p9 Cy '1 minute')
( q -c "begin; select oma_attempt_telemetry_record('$H', 1, null, null, 'gpt-6', null, false, null); select pg_sleep(3); commit;" >/dev/null ) & w=$!
sleep 1
desk() { q -c "set lock_timeout = '300ms'" -c "$1" >/dev/null && echo went; }
is "a beat goes on" "$(desk "select oma_beat('$H')")" went
is "a claim goes on" "$(desk "select oma_claim('p9', 'Dee', 'a', 'ip1')")" went
is "a release goes on" "$(desk "select oma_release('$H', 'too_hard')")" went
wait "$w"
is "and it was released" "$(q -At -c "select status from oma_leases where id = '$H'")" released
# undo, twice
quiet -f supabase/operations/052_attempt_records_rollback.sql; api > "$work/api3"; quiet -f supabase/operations/052_attempt_records_rollback.sql
is "undo: oma_api as before 029" "$(cmp "$work/api0" "$work/api3" && echo same)" same
is "undo: no function, no totals, no row" "$(q -At -c "select (select count(*) from pg_proc where proname ~ '^oma_attempt'), to_regclass('oma_attempt_days') is null, (select count(*) from oma_attempt_telemetry)")" "0|t|0"
with029; quiet -f supabase/migrations/052_attempt_records.sql; api > "$work/api4"
is "and on again" "$(cmp "$work/api1" "$work/api4" && echo same)" same
echo "attempt records: $n checks pass"
