-- Undo of 062_shorter_news.sql. Set MAIL_SHORTER and ACCOUNT_SHORTER to "0" and deploy first. Idempotent. Loses who ticked the box and what was found; the log
-- of the messages sent keeps its rows until their time (so the check of oma_mails.kind and the word in oma_mail_share stay). Nothing of a credit was here.
begin;
set local lock_timeout = '3s';
do $u$ declare d text := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure); d2 text; begin
  d2 := replace(d, $y$    when 'short_scan' then
      return oma_short_scan((a->>'limit')::int);
    when 'short_who' then
      return oma_short_who(a->'rows');
    when 'short_len' then
      return oma_short_len(a->'rows');
    when 'short_mine' then
      return oma_short_mine(a->>'handle', (a->>'days')::int);
    when 'mail_short_take' then
      return oma_mail_short_take(a->>'unsub', (a->>'max')::int, (a->>'day_max')::int);
    when 'mail_short_done' then
      return oma_mail_short_done((a->>'mail')::uuid, a->>'outcome', a->>'code');
    when 'mail_short_set' then
      return oma_mail_short_set((a->>'account')::uuid, (a->>'on')::boolean);
    when 'mail_short_on' then
      return oma_mail_short_on(a->>'session');
$y$, '');
  if d2 = d and position('short_scan' in d) > 0 then raise exception 'the branches of 062 were not found as written'; end if;
  if d2 <> d then execute d2; end if;
end $u$;
do $n$ declare r record; d text; begin
  for r in select * from (values
    ('oma_mail_new(text,uuid,text,integer,text,text,boolean)', $x$(p_kind = 'accepted' and kind in ('waiting', 'shorter'))$x$, $x$(p_kind = 'accepted' and kind = 'waiting')$x$),
    ('oma_mail_wait_room(integer,integer)', $x$kind in ('accepted', 'waiting', 'shorter')$x$, $x$kind in ('accepted', 'waiting')$x$)) v(f, a, b) loop
    if to_regprocedure('public.' || r.f) is null then continue; end if;
    d := pg_get_functiondef(('public.' || r.f)::regprocedure);
    if position(r.a in d) > 0 then execute replace(d, r.a, r.b); end if;
  end loop;
end $n$;
drop function if exists oma_short_scan(integer), oma_short_who(json), oma_short_len(json), oma_short_mine(text, integer), oma_mail_short_room(integer, integer), oma_mail_short_set(uuid, boolean),
  oma_mail_short_on(text), oma_mail_short_take(text, integer, integer), oma_mail_short_done(uuid, text, text);
drop table if exists oma_mail_shorts, oma_shortened, oma_shortened_to;
commit;
