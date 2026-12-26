-- Undo of 051_mail_waiting.sql. Set MAIL_WAITING to "0" and deploy first. Idempotent. Loses who was told of what and who ticked the box; the log of the
-- messages sent keeps its rows until their time (so the check of oma_mails.kind and the one line of oma_mail_share stay).
begin;
set local lock_timeout = '3s';
do $u$ declare d text := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure); d2 text; begin
  d2 := replace(d, $y$    when 'mail_wait_due' then
      return oma_mail_wait_due((a->>'limit')::int, (a->>'hour')::int, (a->>'day_max')::int);
    when 'mail_wait_none' then
      return oma_mail_wait_none(a->'accounts');
    when 'mail_wait_take' then
      return oma_mail_wait_take((a->>'account')::uuid, a->'items', a->>'unsub', (a->>'hour')::int, (a->>'day_max')::int);
    when 'mail_wait_done' then
      return oma_mail_wait_done((a->>'mail')::uuid, a->>'outcome', a->>'code');
    when 'mail_wait_set' then
      return oma_mail_wait_set((a->>'account')::uuid, (a->>'on')::boolean);
    when 'mail_wait_on' then
      return oma_mail_wait_on(a->>'session');
$y$, '');
  if d2 = d and position('mail_wait_' in d) > 0 then raise exception 'mail_wait branches not found as written'; end if;
  if d2 <> d then execute d2; end if;
end $u$;
do $n$ declare d text := pg_get_functiondef('public.oma_mail_new(text,uuid,text,integer,text,text,boolean)'::regprocedure); d2 text; begin
  d2 := replace(d, $y$(kind = p_kind or (p_kind = 'accepted' and kind = 'waiting'))$y$, 'kind = p_kind');
  if d2 <> d then execute d2; end if;
end $n$;
drop function if exists oma_mail_wait_due(integer, integer, integer), oma_mail_wait_none(json), oma_mail_wait_take(uuid, json, text, integer, integer),
  oma_mail_wait_done(uuid, text, text), oma_mail_wait_set(uuid, boolean), oma_mail_wait_on(text), oma_mail_wait_room(integer, integer);
drop table if exists oma_mail_told, oma_mail_waits;
commit;
