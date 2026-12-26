#!/usr/bin/env bash
# The operations notice in the database (supabase/migrations/053_ops_notice.sql), on a scratch PostgreSQL database with every migration of the
# repository and Supabase's default grants: 053 twice, first and last among those after 051, and undone. Four accounts: only the one set by
# hand is ever written to, whatever is asked; a login renamed, unlinked or moved, an address changed or removed, an account deleted; 4 messages
# in 24 hours; no role of the site reads the row or sets it. Nothing is sent. Run: bash tests/test_ops_notice_sql.sh
set -euo pipefail
cd "$(dirname "$0")/.."
new=supabase/migrations/053_ops_notice.sql; back=supabase/operations/053_ops_notice_rollback.sql
db="oma_ops_notice_test_$$"
trap 'dropdb --if-exists "$db" >/dev/null 2>&1 || true' EXIT
q() { psql -Xq -v ON_ERROR_STOP=1 -d "$db" "$@" 2> >(grep -v 'NOTICE:' >&2 || true); }
is() { [ "$2" = "$3" ] || { echo "FAIL: $1: $2, not $3"; exit 1; }; }
fresh() {
  dropdb --if-exists "$db" 2>/dev/null; createdb "$db"
  q -c "do \$\$ declare r text; begin foreach r in array array['anon','authenticated','service_role'] loop
    if not exists (select 1 from pg_roles where rolname = r) then execute format('create role %I nologin', r); end if; end loop; end \$\$;"
  q -c "alter default privileges in schema public grant all on tables to anon, authenticated, service_role;
    alter default privileges in schema public grant execute on functions to anon, authenticated, service_role;"
  for f in supabase/migrations/0[0-2][0-9]_*.sql; do q -f "$f" >/dev/null; done
}
api() { q -At -c "select pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure)"; }
# every function, table and constraint but the new names and oma_api, as text
seen() { q -At -c "select 'fn', p.oid::regprocedure, p.proacl::text, md5(p.prosrc) from pg_proc p join pg_namespace s on s.oid = p.pronamespace
    where s.nspname in ('public', 'oma_private') and p.proname !~ '^oma_ops_' and p.proname <> 'oma_api' order by 2;
  select 'rel', c.oid::regclass, c.relacl::text, c.relrowsecurity from pg_class c join pg_namespace s on s.oid = c.relnamespace where s.nspname in ('public', 'oma_private') and c.relname !~ '^ops_owner' order by 2;
  select 'con', conrelid::regclass, conname, pg_get_constraintdef(oid) from pg_constraint where conrelid <> 0 and conrelid::regclass::text !~ 'ops_owner' order by 2, 3;"; }

mapfile -t early < <(ls supabase/migrations/0[3-4][0-9]_*.sql supabase/migrations/05[01]_*.sql)
# (063 reads the row of 053: it can only come after it, and is undone before it)
mapfile -t late < <(ls supabase/migrations/0[5-9][0-9]_*.sql | grep -vE '/05[013]_|/063_')
# 053 before the later ones, and undone after them: the same as if it had never been there
fresh; for f in "${early[@]}" "${late[@]}"; do q -f "$f" >/dev/null; done
never=$(seen); never_api=$(api)
fresh
if q -f "$new" >/dev/null 2>&1; then echo "FAIL: 053 applied without 041"; exit 1; fi
for f in "${early[@]}" "$new" "${late[@]}"; do q -f "$f" >/dev/null; done
is "what differs once the later migrations are in" "$(diff <(echo "$never") <(seen) | grep '^[<>]' | cut -d'|' -f1,2 | sort -u | tr '\n' ' ')" "< fn|oma_mail_room(integer,text) > fn|oma_mail_room(integer,text) "
q -f "$back"; is "the undo, others applied since" "$(seen)$(api)" "$never$never_api"
# 053 last, twice
q -f "$new"; once=$(api); first=$(seen); q -f "$new"
is "a second run changes nothing" "$(api)$(seen)" "$once$first"
is "lines lost by oma_api" "$(diff <(echo "$never_api") <(echo "$once") | grep -c '^<' || true)" 0

key=$(printf 'k%.0s' $(seq 40)); id() { echo "00000000-0000-4000-8000-00000000000$1"; }
q -c "insert into oma_private.config (key, value) values ('api_secret', '$key') on conflict (key) do update set value = excluded.value"
q -c "insert into oma_accounts (id) select ('00000000-0000-4000-8000-00000000000' || n)::uuid from generate_series(1, 4) n;
  insert into oma_identities (provider, subject, account_id, handle) select 'github', '10' || n, ('00000000-0000-4000-8000-00000000000' || n)::uuid, 'user' || n from generate_series(1, 4) n;
  insert into oma_identities (provider, subject, account_id) values ('google', '102', '$(id 3)');
  insert into oma_mail_addresses (account_id, email, mailbox, confirmed_at) select ('00000000-0000-4000-8000-00000000000' || n)::uuid, 'user' || n || '@example.org', repeat(n::text, 64), now() from generate_series(1, 3) n;
  insert into oma_mail_addresses (account_id, pending) values ('$(id 4)', 'user4@example.org');"
ask() { q -At -c "select oma_api('$key', 'ops_mail', '${1:-{\}}')"; }
to() { ask "${1:-}" | python3 -I -c "import json,sys; print(json.load(sys.stdin).get('email'))"; q -c "delete from oma_mails"; }
setto() { q -At -c "select oma_ops_owner_set('$1', '$2')"; }
is "nobody set: nobody" "$(ask)" "{}"
is "a wrong number" "$(setto 103 user2)" '{"error" : "no_such_login"}'
is "a Google id" "$(setto 999 user2)" '{"error" : "no_such_login"}'
is "an address not confirmed" "$(setto 104 user4)" '{"error" : "no_confirmed_address"}'
is "still nobody" "$(ask)" "{}"
is "set by hand, no address in the answer" "$(setto 102 User2)" '{"ok" : true}'
is "no address in the row" "$(q -At -c "select count(*) from oma_private.ops_owner o where o::text like '%@%'")" 0
for a in '{}' '{"github":"101"}' '{"github":"103","email":"user3@example.org","account":"'"$(id 3)"'","to":"user1@example.org"}'; do is "asked with $a" "$(to "$a")" user2@example.org; done
# (the table refuses to lose a sign-in method without its proof: set aside here, to see what a notice does all the same)
was() { q -c "set session_replication_role = replica; $1"; is "$2" "$(ask)" "{}"; q -c "set session_replication_role = replica; $3"; is "$2, put back" "$(to)" user2@example.org; }
q -c "update oma_identities set handle = 'renamed' where subject = '102' and provider = 'github'"; is "a login renamed" "$(to)" user2@example.org
q -c "update oma_identities set handle = 'user2' where subject = '101'"; is "its old name taken by another" "$(to)" user2@example.org
was "delete from oma_identities where provider = 'github' and subject = '102'" "a login unlinked" "insert into oma_identities (provider, subject, account_id, handle) values ('github', '102', '$(id 2)', 'user2')"
was "delete from oma_identities where subject = '101'; update oma_identities set account_id = '$(id 1)' where provider = 'github' and subject = '102'" "a login moved to another account" "update oma_identities set account_id = '$(id 2)' where provider = 'github' and subject = '102'"
was "update oma_mail_addresses set email = 'other@example.org' where account_id = '$(id 2)'" "an address changed" "update oma_mail_addresses set email = 'user2@example.org' where account_id = '$(id 2)'"
was "update oma_mail_addresses set confirmed_at = null where account_id = '$(id 2)'" "an address no longer confirmed" "update oma_mail_addresses set confirmed_at = now() where account_id = '$(id 2)'"
q -f "$new"; is "053 again keeps who is set" "$(to)" user2@example.org
# at the same moment: still four
for i in 1 2 3 4 5 6 7 8; do ask >/dev/null & done; wait
is "messages in 24 hours, all to the one account" "$(q -At -c "select count(*), count(distinct account_id), min(account_id::text), min(kind) from oma_mails")" "4|1|$(id 2)|alert"
is "the fifth" "$(ask)" '{"error" : "limit"}'
q -c "update oma_mails set created_at = created_at - interval '25 hours'"; is "the day after" "$(to)" user2@example.org
# the "most of today's emails are used" message is not hidden by a notice, nor counted in it
ask >/dev/null; q -c "insert into oma_mails (kind, mailbox, state) select 'reset', repeat('a', 64), 'sent' from generate_series(1, 9)"
is "the other alert" "$(q -At -c "select (oma_mail_room(10, repeat('b', 64))->>'alert') is not null, (oma_mail_room(10, repeat('b', 64))->>'alert') is null")" "t|t"
# nobody else
refused() { if q -c "set role $1; $2" >/dev/null 2>&1; then echo "FAIL: $1 may: $2"; exit 1; fi; }
for r in anon authenticated service_role; do
  for s in "select * from oma_private.ops_owner" "insert into oma_private.ops_owner (github) values ('103')" "update oma_private.ops_owner set github = '103'" "delete from oma_private.ops_owner" "select oma_ops_owner_set('103', 'user3')"; do refused $r "$s"; done
done
for r in anon authenticated; do refused $r "select oma_ops_mail()"; refused $r "select oma_api('wrong', 'ops_mail', '{}')"; done
for f in ops_owner_set oma_ops_owner_set; do if q -c "select oma_api('$key', '$f', '{\"github\":\"103\",\"login\":\"user3\"}')" >/dev/null 2>&1; then echo "FAIL: $f answered"; exit 1; fi; done
if q -c "select oma_api('wrong', 'ops_mail', '{}')" >/dev/null 2>&1; then echo "FAIL: answered without the secret"; exit 1; fi
if q -c "insert into oma_private.ops_owner (one, github, account_id, address_sha) values (false, '103', '$(id 3)', repeat('a', 64))" >/dev/null 2>&1; then echo "FAIL: a second row"; exit 1; fi
q -c "delete from oma_accounts where id = '$(id 2)'"; is "the account deleted" "$(ask)|$(q -At -c "select count(*) from oma_private.ops_owner")" "{}|0"
q -f "$back"; q -f "$back"
is "all as before after the undo" "$(seen)$(api)" "$never$never_api"
is "nothing left" "$(q -At -c "select count(*) from pg_class where relname like 'ops_owner%'")$(q -At -c "select count(*) from pg_proc where proname like 'oma\_ops\_%'")" 00
echo "053: one person set by hand, a confirmed address, 4 messages in 24 hours, any order with the later migrations, undone without a trace"
