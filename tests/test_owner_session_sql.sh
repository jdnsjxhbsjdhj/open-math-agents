#!/usr/bin/env bash
# The owner's login in the database (supabase/migrations/063_owner_session.sql), on a scratch PostgreSQL database. Only an open
# session of the one account named, opened by GitHub, with its number still linked, is the owner's. Run: bash tests/test_owner_session_sql.sh
set -euo pipefail
cd "$(dirname "$0")/.."
db="oma_owner_session_test_$$"
createdb "$db"
trap 'dropdb --if-exists "$db" >/dev/null 2>&1 || true' EXIT
q() { psql -Xq -v ON_ERROR_STOP=1 -d "$db" "$@"; }
is() { [ "$2" = "$3" ] || { echo "FAIL: $1: $2, not $3"; exit 1; }; }
q -c "do \$\$ declare r text; begin foreach r in array array['anon','authenticated','service_role'] loop
  if not exists (select 1 from pg_roles where rolname = r) then execute format('create role %I nologin', r); end if; end loop; end \$\$;"
for f in supabase/migrations/0[0-2][0-9]_*.sql supabase/migrations/030_social_login.sql; do q -f "$f" 2> >(grep -v 'NOTICE:' >&2 || true) >/dev/null; done
M=supabase/migrations/063_owner_session.sql
if q -f $M >/dev/null 2>&1; then echo "FAIL: 063 applied without 038"; exit 1; fi
q -f supabase/migrations/038_password_login.sql 2> >(grep -v 'NOTICE:' >&2 || true)
if q -f $M >/dev/null 2>&1; then echo "FAIL: 063 applied without the owner's row"; exit 1; fi
# (the row of 053, as that file makes it; here alone, so that this test needs nothing of the notice)
q -c "create table if not exists oma_private.ops_owner (one boolean primary key default true check (one), github text not null, account_id uuid not null, address_sha text, set_at timestamptz not null default now())"
api() { q -At -c "select pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure)"; }
was=$(api); q -f $M; once=$(api); q -f $M
is "a second run changes nothing" "$(api)" "$once"
is "lines lost by oma_api" "$(diff <(echo "$was") <(echo "$once") | grep -c '^<' || true)" 0
key=$(printf 'k%.0s' $(seq 40)); h() { printf "$1%.0s" $(seq 64); }
q -c "insert into oma_private.config (key, value) values ('api_secret', '$key') on conflict (key) do update set value = excluded.value"
login() { q -At -c "select oma_auth_link('login', null, '$(h "$1")', 604800, '$2', '$3', $4, null, null)" >/dev/null; }
login a github 101 "'owner-example'"; login b github 102 "'somebody'"; login d google 101 null
who() { q -At -c "select account_id from oma_auth_sessions where id_hash = '$(h "$1")'"; }
OWNER=$(who a); OTHER=$(who b)
# the owner's account entered by its password, then a session of before 038 (no way noted), and one that is over
q -c "begin; select set_config('oma.session_way', 'password', true); insert into oma_auth_sessions (id_hash, account_id, expires_at) values ('$(h f)', '$OWNER', now() + interval '1 day'); commit" >/dev/null
q -c "insert into oma_auth_sessions (id_hash, account_id, expires_at) values ('$(h 0)', '$OWNER', now() + interval '1 day'), ('$(h c)', '$OWNER', now() + interval '1 day')"
q -c "update oma_auth_sessions set way = null where id_hash = '$(h 0)'; update oma_auth_sessions set way = 'github', expires_at = now() - interval '1 second' where id_hash = '$(h c)'"
ask() { q -At -c "select oma_api('$key', 'owner_session', '$1')->>'owner'"; }
s() { ask "{\"id_hash\":\"$(h "$1")\"}"; }
is "no owner named" "$(s a)" false
q -c "insert into oma_private.ops_owner (github, account_id) values ('101', '$OWNER')"
is "the owner" "$(s a)" true
is "another member" "$(s b)" false
is "the owner's account by its password" "$(s f)" false
is "a session that does not say how it was opened" "$(s 0)" false
login 1 github 101 "'owner-example'"; is "a second device" "$(s 1)$(s a)" truetrue
is "the owner's session that is over" "$(s c)" false
is "the same number at Google" "$(s d)" false
is "no such session" "$(s e)" false
for bad in '{}' '{"id_hash":null}' '{"id_hash":""}' '{"id_hash":"%"}' '{"id_hash":["a"]}' '{"owner":true}'; do is "nobody for $bad" "$(ask "$bad")" false; done
# The name changes hands: nothing changes. The GitHub login moves away, or is taken off: not the owner any more.
q -c "update oma_identities set handle = null where subject = '101' and provider = 'github'; update oma_identities set handle = 'owner-example' where subject = '102'"
is "the owner, renamed" "$(s a)" true; is "somebody with the old name" "$(s b)" false
# Somebody with the account's password puts a GitHub login of their own in the place of the owner's, signs in with it, and takes it off again. The
# owner comes back and links the right one. The other session was opened by GitHub, on this account, and is still open: it is not the owner's.
PW='scrypt$ln=15,r=8,p=1$'$(printf 'A%.0s' $(seq 22))'$'$(printf 'B%.0s' $(seq 43))
f() { q -At -c "select $1"; }
relink() { f "oma_auth_link_ask('$(h "$1")', '$PW', '$3')" >/dev/null; f "oma_auth_link_add('$(h "$1")', '$(h "$2")', 604800, '$3', '$4', '$5', null, null, null, 'x')->>'ok'"; }
unlink() { f "oma_auth_link_remove('$(h "$1")', '$PW', 'github', true, null, 'x')->>'ok'"; }
q -c "insert into oma_passwords (account_id, identifier, hash) values ('$OWNER', 'owner-example-pw', '$PW')"
pw() { f "oma_auth_pw_finish('owner-example-pw', '$PW', null, null, '$(h "$1")', 604800, null, null)->>'ok'"; }
is "in by the password" "$(pw 2)$(s 2)" truefalse
is "the GitHub login replaced" "$(unlink 2)$(relink 2 3 github 666 thief)" truetrue
login 4 github 666 "'thief'"; is "the other GitHub login, on the owner's account" "$(who 4)$(s 4)" "${OWNER}false"
is "taken off again" "$(unlink 4)$(s 4)" truefalse
is "the owner links the right one back" "$(pw 5)$(relink 5 6 github 101 owner-example)" truetrue
is "the session the other GitHub login opened" "$(q -At -c "select way from oma_auth_sessions where id_hash = '$(h 4)'")$(s 4)" githubfalse
is "and renewed by linking something else" "$(relink 4 7 x 9 somebody_x)$(q -At -c "select way from oma_auth_sessions where id_hash = '$(h 7)'")$(s 7)" truegithubfalse
is "linked is not logged in" "$(s 6)" false
login a github 101 "'owner-example'"; is "the owner, logged in with GitHub again" "$(s a)" true
# (038 lets nobody take a login off without its proof: its guard is put aside here, to see what is left when one is gone)
q -c "alter table oma_identities disable trigger user"
q -c "delete from oma_identities where provider = 'github' and subject = '101'"
is "GitHub taken off the account" "$(s a)" false
q -c "delete from oma_identities where account_id = '$OTHER'; insert into oma_identities (provider, subject, account_id) values ('github', '101', '$OTHER')"
is "that GitHub login on another account" "$(s b)" false
for r in anon authenticated; do is "$r" "$(q -At -c "select has_function_privilege('$r', 'oma_owner_session(text)', 'execute')")" f; done
if q -c "select oma_api('wrong', 'owner_session', '{}')" >/dev/null 2>&1; then echo "FAIL: answered without the secret"; exit 1; fi
q -f supabase/operations/063_owner_session_rollback.sql; q -f supabase/operations/063_owner_session_rollback.sql 2>/dev/null
is "oma_api after the undo" "$(api)" "$was"
is "nothing left on the sessions" "$(q -At -c "select count(*) from pg_attribute where attrelid = 'oma_auth_sessions'::regclass and attname = 'github' and not attisdropped")$(q -At -c "select count(*) from pg_trigger where tgname = 'oma_auth_sessions_github'")" 00
login 8 github 102 "'somebody'"; is "logging in still works after the undo" "$(q -At -c "select count(*) from oma_auth_sessions where id_hash = '$(h 8)'")" 1
echo "063: an open session of one account, opened by GitHub, by its number; nobody else, and nothing without the secret"
