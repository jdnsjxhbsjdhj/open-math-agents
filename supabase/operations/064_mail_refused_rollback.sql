-- Undo of 064_mail_refused.sql. Set MAIL_REFUSED to "0" and deploy first. Idempotent. Loses who ticked the box and what was told; the log of the messages
-- sent keeps its rows until their time (so the check of oma_mails.kind and the word in oma_mail_share stay). Nothing of a credit was here.
begin;
set local lock_timeout = '3s';
do $u$ declare d text := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure); d2 text; begin
  d2 := replace(d, $y$    when 'mail_ref_due' then
      return oma_mail_ref_due((a->>'limit')::int, (a->>'max')::int, (a->>'day_max')::int);
    when 'mail_ref_none' then
      return oma_mail_ref_none(a->'accounts');
    when 'mail_ref_take' then
      return oma_mail_ref_take((a->>'account')::uuid, a->'items', a->>'unsub', (a->>'max')::int, (a->>'day_max')::int);
    when 'mail_ref_done' then
      return oma_mail_ref_done((a->>'mail')::uuid, a->>'outcome', a->>'code');
    when 'mail_ref_set' then
      return oma_mail_ref_set((a->>'account')::uuid, (a->>'on')::boolean);
    when 'mail_ref_on' then
      return oma_mail_ref_on(a->>'session');
$y$, '');
  if d2 = d and position('mail_ref_due' in d) > 0 then raise exception 'the branches of 064 were not found as written'; end if;
  if d2 <> d then execute d2; end if;
end $u$;
do $n$ declare r record; d text; begin
  for r in select * from (values
    ('oma_mail_new(text,uuid,text,integer,text,text,boolean)', $x$(p_kind = 'accepted' and kind in ('waiting', 'shorter', 'refused'))$x$, $x$(p_kind = 'accepted' and kind in ('waiting', 'shorter'))$x$),
    ('oma_mail_wait_room(integer,integer)', $x$kind in ('accepted', 'waiting', 'shorter', 'refused')$x$, $x$kind in ('accepted', 'waiting', 'shorter')$x$),
    ('oma_mail_short_room(integer,integer)', $x$kind in ('accepted', 'waiting', 'shorter', 'refused')$x$, $x$kind in ('accepted', 'waiting', 'shorter')$x$)) v(f, a, b) loop
    if to_regprocedure('public.' || r.f) is null then continue; end if;
    d := pg_get_functiondef(('public.' || r.f)::regprocedure);
    if position(r.a in d) > 0 then execute replace(d, r.a, r.b); end if;
  end loop;
end $n$;
drop function if exists oma_mail_ref_room(integer, integer), oma_mail_ref_set(uuid, boolean), oma_mail_ref_on(text), oma_mail_ref_due(integer, integer, integer),
  oma_mail_ref_none(json), oma_mail_ref_take(uuid, json, text, integer, integer), oma_mail_ref_done(uuid, text, text);
drop table if exists oma_mail_refused, oma_mail_refs;
commit;
