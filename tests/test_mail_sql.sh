#!/usr/bin/env bash
# The rules of the site's emails (supabase/migrations/041_account_mail.sql, 046_mail_pull_requests.sql) on a scratch PostgreSQL database: 001 to 029, 030
# and 038 first, 041 twice (idempotent), then tests/mail-sql.mjs: lib/mailcore.ts with a fake sender against that database.
# Then 051_mail_waiting.sql twice and tests/mail-waiting-sql.mjs; 062_shorter_news.sql twice and tests/shorter-news-sql.mjs; 064_mail_refused.sql twice and
# tests/mail-refused-sql.mjs; and their undos twice.
# Needs what tests/test_auth_sql.sh needs, and Node 22.6+. Run: bash tests/test_mail_sql.sh
set -euo pipefail
cd "$(dirname "$0")/.."
db="oma_mail_test_$$"
createdb "$db"
trap 'dropdb --if-exists "$db" >/dev/null 2>&1 || true' EXIT
q() { psql -Xq -v ON_ERROR_STOP=1 -d "$db" "$@"; }
q -c "do \$\$ declare r text; begin foreach r in array array['anon','authenticated','service_role'] loop
  if not exists (select 1 from pg_roles where rolname = r) then execute format('create role %I nologin', r); end if; end loop; end \$\$;"
for f in supabase/migrations/0[0-2][0-9]_*.sql; do q -f "$f" 2> >(grep -v 'NOTICE:' >&2 || true) >/dev/null; done
if q -f supabase/migrations/030_social_login.sql -f supabase/migrations/041_account_mail.sql >/dev/null 2>&1; then echo "FAIL: 041 applied without 038"; exit 1; fi
for m in 038_password_login 041_account_mail 041_account_mail 046_mail_pull_requests 046_mail_pull_requests; do q -f "supabase/migrations/$m.sql" 2> >(grep -v 'NOTICE:.*already exists' >&2 || true); done
n=$(q -At -c "select count(*) from regexp_matches(pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure), 'when ''(mail_[a-z]+|auth_session)'' then', 'g')")
[ "$n" = 14 ] || { echo "FAIL: oma_api has $n mail and session branches after applying 041 and 046 twice, not 14"; exit 1; }
MAIL_TEST_DB="$db" node --experimental-strip-types --no-warnings --test --test-concurrency=1 tests/mail-sql.mjs
api() { q -At -c "select md5(pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure) || pg_get_functiondef('public.oma_mail_new(text,uuid,text,integer,text,text,boolean)'::regprocedure))"; }
before=$(api)
for i in 1 2; do q -f supabase/migrations/051_mail_waiting.sql 2> >(grep -v 'NOTICE:.*\(already exists\|will be created\)' >&2 || true); done
MAIL_TEST_DB="$db" node --experimental-strip-types --no-warnings --test --test-concurrency=1 tests/mail-waiting-sql.mjs
# (the shares and the limits of the other emails are as they were)
MAIL_TEST_FROM=1000 MAIL_TEST_DB="$db" node --experimental-strip-types --no-warnings --test --test-concurrency=1 --test-name-pattern="share|room|once per|limit|unsubscribe" tests/mail-sql.mjs
after() { q -At -c "select md5(string_agg(pg_get_functiondef(p.oid), '' order by p.proname)) from pg_proc p where p.pronamespace = 'public'::regnamespace and p.prokind = 'f' and p.proname in ('oma_api', 'oma_mail_new', 'oma_mail_wait_room')"; }
waiting=$(after)
for i in 1 2; do q -f supabase/migrations/062_shorter_news.sql 2> >(grep -v 'NOTICE:.*already exists' >&2 || true); done
MAIL_TEST_DB="$db" node --experimental-strip-types --no-warnings --test --test-concurrency=1 tests/shorter-news-sql.mjs
MAIL_TEST_FROM=2000 MAIL_TEST_DB="$db" node --experimental-strip-types --no-warnings --test --test-concurrency=1 tests/mail-waiting-sql.mjs
MAIL_TEST_FROM=2000 MAIL_TEST_DB="$db" node --experimental-strip-types --no-warnings --test --test-concurrency=1 --test-name-pattern="share|room|once per|limit|unsubscribe" tests/mail-sql.mjs
# 064, "your file was refused": not without 062; twice; its tests; the other emails' rules again; its undo twice gives back the functions as 062 left them
shorts() { q -At -c "select md5(string_agg(pg_get_functiondef(p.oid), '' order by p.proname)) from pg_proc p where p.pronamespace = 'public'::regnamespace and p.prokind = 'f' and p.proname in ('oma_api', 'oma_mail_new', 'oma_mail_wait_room', 'oma_mail_short_room')"; }
shorter=$(shorts)
for i in 1 2; do q -f supabase/migrations/064_mail_refused.sql 2> >(grep -v 'NOTICE:.*already exists' >&2 || true); done
MAIL_TEST_DB="$db" node --experimental-strip-types --no-warnings --test --test-concurrency=1 tests/mail-refused-sql.mjs
MAIL_TEST_FROM=3000 MAIL_TEST_DB="$db" node --experimental-strip-types --no-warnings --test --test-concurrency=1 tests/mail-waiting-sql.mjs
MAIL_TEST_FROM=3000 MAIL_TEST_DB="$db" node --experimental-strip-types --no-warnings --test --test-concurrency=1 --test-name-pattern="share|room|once per|limit|unsubscribe" tests/mail-sql.mjs
for i in 1 2; do q -f supabase/operations/064_mail_refused_rollback.sql 2> >(grep -v 'NOTICE:.*does not exist' >&2 || true); done
[ "$(shorts)" = "$shorter" ] || { echo "FAIL: oma_api, oma_mail_new, oma_mail_wait_room or oma_mail_short_room is not as before after the undo of 064"; exit 1; }
[ "$(q -At -c "select to_regclass('public.oma_mail_refs') is null and to_regclass('public.oma_mail_refused') is null")" = t ] || { echo "FAIL: the tables of 064 are still there after its undo"; exit 1; }
for i in 1 2; do q -f supabase/operations/062_shorter_news_rollback.sql 2> >(grep -v 'NOTICE:.*does not exist' >&2 || true); done
[ "$(after)" = "$waiting" ] || { echo "FAIL: oma_api, oma_mail_new or oma_mail_wait_room is not as before after the undo of 062"; exit 1; }
for i in 1 2; do q -f supabase/operations/051_mail_waiting_rollback.sql 2> >(grep -v 'NOTICE:.*does not exist' >&2 || true); done
[ "$(api)" = "$before" ] || { echo "FAIL: oma_api or oma_mail_new is not as before after the undo of 051"; exit 1; }
