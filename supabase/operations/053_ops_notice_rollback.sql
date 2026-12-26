-- Undo of 053_ops_notice.sql, whatever was applied after it. Idempotent. What is lost: who the notice was for (one row, no address in it).
-- Set OPS_NOTICE and OWNER_DASH to "0" and deploy first,
-- and undo 063_owner_session.sql before this: it reads that row.
begin;
set local lock_timeout = '3s';
do $u$ declare d text := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure); d2 text; begin
  d2 := replace(d, $y$    when 'ops_mail' then
      return oma_ops_mail();
$y$, '');
  if d2 = d and position('oma_ops_' in d) > 0 then raise exception 'ops_mail branch not found as written'; end if;
  if d2 <> d then execute d2; end if;
end $u$;
do $u$ declare d text := pg_get_functiondef('public.oma_mail_room(integer,text)'::regprocedure); d2 text; begin
  d2 := replace(d, $y$kind = 'alert' and account_id is null and created_at$y$, $y$kind = 'alert' and created_at$y$);
  if d2 <> d then execute d2; end if;
end $u$;
drop function if exists oma_ops_mail();
drop function if exists oma_ops_owner_set(text, text);
drop table if exists oma_private.ops_owner;
commit;
