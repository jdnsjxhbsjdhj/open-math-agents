-- 063: whether a login is the site owner's (lib/ownergate.ts, docs/owner-dashboard.md). Needs 030, 038 and the private
-- row oma_private.ops_owner (053_ops_notice.sql), which says who the owner is: one GitHub number and one account.
--
-- One function, oma_owner_session, and its branch in oma_api. Given the hash of a session it answers yes or no, and never who the
-- owner is. Yes only when the session is open, is of that account, was opened by GitHub's account of that very number (`github`, a column
-- added here and written by the database at each sign-in: not a password, nor an emailed reset, nor another provider, nor another GitHub
-- account that was linked for a while), and that number is still linked to the account.
-- No name is compared: a GitHub name can be given up and taken by somebody else, its number cannot.
-- One column and one trigger on oma_auth_sessions; no row is changed. A login opened before this file has no number: log in again once. So has one
-- renewed by linking another login. Idempotent. Not applied, or no owner named yet: nobody is the owner.
begin;
set local lock_timeout = '3s';

do $chk$ begin
  if to_regclass('public.oma_auth_sessions') is null then raise exception '063 needs 030_social_login.sql: apply it first'; end if;
  if not exists (select 1 from information_schema.columns where table_schema = 'public' and table_name = 'oma_auth_sessions' and column_name = 'way') then raise exception '063 needs 038_password_login.sql: apply it first'; end if;
  if to_regclass('oma_private.ops_owner') is null then raise exception '063 needs 053_ops_notice.sql with oma_private.ops_owner: apply it first'; end if;
end $chk$;

-- The number of the GitHub account that opened the session. 030 dates the session and the identity it signed in with by the same transaction;
-- 038 says in oma.session_way when it was anything else (the password, or a session renewed by linking): then none.
alter table oma_auth_sessions add column if not exists github text;
create or replace function oma_auth_session_github() returns trigger
language plpgsql security definer set search_path = public, pg_temp as $$
begin
  new.github := case when coalesce(current_setting('oma.session_way', true), '') = '' then
    (select subject from oma_identities where account_id = new.account_id and provider = 'github' and updated_at = now()) end;
  return new;
end $$;
revoke all on function oma_auth_session_github() from public, anon, authenticated;
drop trigger if exists oma_auth_sessions_github on oma_auth_sessions;
create trigger oma_auth_sessions_github before insert on oma_auth_sessions
  for each row execute function oma_auth_session_github();

create or replace function oma_owner_session(p_session text) returns json
language sql stable security definer set search_path = public, pg_temp as $$
  select json_build_object('owner', exists (
    select 1 from oma_auth_sessions s
      join oma_private.ops_owner o on o.account_id = s.account_id
      join oma_identities i on i.account_id = s.account_id and i.provider = 'github' and i.subject = o.github::text
    where s.id_hash = p_session and s.expires_at > now() and s.way = 'github' and s.github = o.github))
$$;
revoke all on function oma_owner_session(text) from public, anon, authenticated;
grant execute on function oma_owner_session(text) to service_role;

-- Extend the secret-gated dispatcher without replacing any of its branches (as 030, 041 and 046 do).
do $mig$
declare d text; d2 text;
begin
  d := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure);
  if position($x$when 'owner_session' then$x$ in d) > 0 then return; end if;
  d2 := replace(d,
    $x$    else
      raise exception 'unknown function %', p_fn;$x$,
    $y$    when 'owner_session' then
      return oma_owner_session(a->>'id_hash');
    else
      raise exception 'unknown function %', p_fn;$y$);
  if d2 = d then raise exception 'oma_api: unknown-function branch not found'; end if;
  execute d2;
end
$mig$;

commit;
