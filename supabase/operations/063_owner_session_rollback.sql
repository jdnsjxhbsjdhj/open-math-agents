-- Undo of 063_owner_session.sql. Idempotent; loses nothing. Set OWNER_DASH to "0" and deploy first.
begin;
set local lock_timeout = '3s';
do $u$ declare d text := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure); d2 text; begin
  d2 := replace(d, $y$    when 'owner_session' then
      return oma_owner_session(a->>'id_hash');
$y$, '');
  if d2 = d and position('owner_session' in d) > 0 then raise exception 'owner_session branch not found as written'; end if;
  if d2 <> d then execute d2; end if;
end $u$;
drop function if exists oma_owner_session(text);
drop trigger if exists oma_auth_sessions_github on oma_auth_sessions;
drop function if exists oma_auth_session_github();
alter table oma_auth_sessions drop column if exists github;
commit;
