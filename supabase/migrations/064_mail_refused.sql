-- 064: "your file was refused" (lib/refusedcore.ts, lib/refusedmail.ts, lib/mailcore.ts runRefused, docs/account-mail.md). After 041, 046, 051 and 062.
-- 041 applied again puts its own oma_mail_new and oma_mail_share back: apply 051, 062, then this file again. To undo 062 or 051, undo this one first.
--
--   oma_mail_refs       new: who ticked the box of these emails and when (nobody else has a row), when the account is looked at next, and the loan to the
--                       run that is looking. It goes with the address (oma_mail_addresses)
--   oma_mail_refused    new: what an account was told was refused: one row per pull request and commit, or per receipt, so nothing is told twice. A row
--                       without a message is a pull request that was already refused when the box was ticked: never told. Kept 400 days
--   oma_mails.kind      also takes 'refused' (the check is made again; the table is small, it holds 180 days of messages)
--   oma_mail_new, oma_mail_wait_room, oma_mail_short_room, oma_mail_share   one condition of each: the share of the accepted emails counts these messages
--                       too, so all kinds together still never pass p_day_max, and confirmations, resets and warnings keep their whole share
--   oma_mail_ref_*      new functions, and their branches of oma_api
-- Who: a confirmed address, the box of the accepted emails ticked and, since then, the box of these. The stop link is 041's: it turns all of them off.
-- No reason is stored here, and none comes in: the Worker sends numbers only. Credits, points, verdicts and the queue are neither read nor written.
-- Additive and idempotent. Not applied, or MAIL_REFUSED not "1": nothing changes and nothing is sent.

begin;
set local lock_timeout = '3s';

do $chk$ begin
  if to_regclass('public.oma_mail_shorts') is null or to_regprocedure('public.oma_mail_short_room(integer,integer)') is null
     or to_regprocedure('public.oma_mail_wait_room(integer,integer)') is null then
    raise exception '064 needs 041_account_mail.sql, 046_mail_pull_requests.sql, 051_mail_waiting.sql and 062_shorter_news.sql: apply them first';
  end if;
end $chk$;

-- (the kinds that are there, and this one: whatever another migration added stays)
do $kind$ declare d text; begin
  select pg_get_constraintdef(oid) into d from pg_constraint where conrelid = 'public.oma_mails'::regclass and conname = 'oma_mails_kind_check';
  if d is null or position('''shorter''::text' in d) = 0 then raise exception 'oma_mails_kind_check not as expected'; end if;
  if position('''refused''' in d) = 0 then
    alter table oma_mails drop constraint oma_mails_kind_check;
    execute 'alter table oma_mails add constraint oma_mails_kind_check ' || replace(d, '''shorter''::text', '''shorter''::text, ''refused''::text');
  end if;
end $kind$;

create table if not exists oma_mail_refs (
  account_id uuid primary key references oma_mail_addresses(account_id) on delete cascade,
  asked_at timestamptz not null default now(),
  primed boolean not null default false,   -- the pull requests already refused when the box was ticked are written down: they are never told
  next_at timestamptz not null default now(),
  leased_until timestamptz
);
create table if not exists oma_mail_refused (
  account_id uuid not null references oma_accounts(id) on delete cascade,
  item text not null check (item ~ '^(pr|r):[0-9]{1,12}$'),    -- a pull request's number, or a receipt's
  mark text not null default '' check (mark ~ '^[0-9a-f]{0,40}$'),   -- the commit the refusal is about: a later commit refused again is told again
  mail_id uuid,                                                 -- null: refused before the box was ticked
  created_at timestamptz not null default now(),
  primary key (account_id, item, mark)
);
create index if not exists oma_mail_refused_mail on oma_mail_refused (mail_id) where mail_id is not null;
create index if not exists oma_mail_refused_created on oma_mail_refused (created_at);
alter table oma_mail_refs enable row level security;
alter table oma_mail_refused enable row level security;
revoke all on oma_mail_refs, oma_mail_refused from public, anon, authenticated;

-- One condition in each of four functions as they are, not the whole of them again.
do $new$
declare r record; d text;
begin
  for r in select * from (values
    ('oma_mail_new(text,uuid,text,integer,text,text,boolean)', $x$(p_kind = 'accepted' and kind in ('waiting', 'shorter'))$x$, $x$(p_kind = 'accepted' and kind in ('waiting', 'shorter', 'refused'))$x$),
    ('oma_mail_wait_room(integer,integer)', $x$kind in ('accepted', 'waiting', 'shorter')$x$, $x$kind in ('accepted', 'waiting', 'shorter', 'refused')$x$),
    ('oma_mail_short_room(integer,integer)', $x$kind in ('accepted', 'waiting', 'shorter')$x$, $x$kind in ('accepted', 'waiting', 'shorter', 'refused')$x$),
    ('oma_mail_share(text,integer)', $x$when 'shorter' then p_day_max$x$, $x$when 'shorter' then p_day_max when 'refused' then p_day_max$x$)) v(f, a, b) loop
    d := pg_get_functiondef(('public.' || r.f)::regprocedure);
    if position(r.b in d) > 0 then continue; end if;
    if position(r.a in d) = 0 then raise exception '%: the condition was not found', r.f; end if;
    execute replace(d, r.a, r.b);
  end loop;
end
$new$;

-- How many of these emails may still leave now: at most p_max in 24 hours, no more than the emails about accepted work, long waits and shorter versions
-- leave of their share, none once half of p_day_max is used by all the messages together, none in the 12 hours after the service said its own daily
-- limit was reached, nor in the hour after it refused one of these.
create or replace function oma_mail_ref_room(p_max integer, p_day_max integer) returns integer
language sql stable security definer set search_path = public, pg_temp as $$
  select case when exists (select 1 from oma_mails where created_at > now() - interval '12 hours'
      and (code = 'E_DAILY_LIMIT_EXCEEDED' or (kind = 'refused' and state = 'not_sent' and created_at > now() - interval '1 hour'))) then 0
    else (select greatest(0, least(coalesce(p_max, 0) - count(*) filter (where kind = 'refused'),
      oma_mail_share('accepted', coalesce(p_day_max, 0)) - count(*) filter (where kind in ('accepted', 'waiting', 'shorter', 'refused')), floor(coalesce(p_day_max, 0) * 0.5) - count(*)))::int
      from oma_mails where created_at > now() - interval '24 hours' and state <> 'not_sent') end
$$;

-- The box of these emails, on or off. On needs the box of 041 on, as those of 051 and 062: the stop link turns all of them off. Off forgets that it was
-- ever asked for, and what was told.
create or replace function oma_mail_ref_set(p_account uuid, p_on boolean) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
begin
  if p_on is null then return json_build_object('error', 'bad_request'); end if;
  if not p_on then
    delete from oma_mail_refs where account_id = p_account;
    delete from oma_mail_refused where account_id = p_account;
    return json_build_object('ok', true);
  end if;
  -- (ticked again after the first box was turned off and on: it starts again from now, as if never asked for)
  delete from oma_mail_refused f using oma_mail_refs w, oma_mail_addresses a
    where f.account_id = p_account and w.account_id = p_account and a.account_id = p_account and a.accepted and w.asked_at < a.accepted_since;
  insert into oma_mail_refs (account_id) select account_id from oma_mail_addresses where account_id = p_account and accepted
    on conflict (account_id) do update set
      primed = case when oma_mail_refs.asked_at >= (select accepted_since from oma_mail_addresses where account_id = p_account) then oma_mail_refs.primed else false end,
      next_at = case when oma_mail_refs.asked_at >= (select accepted_since from oma_mail_addresses where account_id = p_account) then oma_mail_refs.next_at else now() end,
      asked_at = case when oma_mail_refs.asked_at >= (select accepted_since from oma_mail_addresses where account_id = p_account) then oma_mail_refs.asked_at else now() end;
  return json_build_object('ok', found);
end $$;

-- Whether it is on, for a live session's own account (as oma_mail_wait_on): {"on"}.
create or replace function oma_mail_ref_on(p_session text) returns json
language sql stable security definer set search_path = public, pg_temp as $$
  select json_build_object('on', exists (select 1 from oma_auth_sessions s join oma_mail_addresses a on a.account_id = s.account_id and a.accepted
    join oma_mail_refs w on w.account_id = a.account_id and w.asked_at >= a.accepted_since where s.id_hash = p_session and s.expires_at > now()))
$$;

-- The accounts to look at now, each lent to this run for 30 minutes, those waiting longest first: [{"account", "handle", "since"}]. `since`: nothing
-- refused before it is told (the box was ticked then, or 14 days ago). None while no message may leave.
create or replace function oma_mail_ref_due(p_limit integer, p_max integer, p_day_max integer) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare r json;
begin
  if oma_mail_ref_room(p_max, p_day_max) < 1 then return '[]'::json; end if;
  delete from oma_mail_refused where created_at < now() - interval '400 days';
  with due as (
    select w.account_id, i.handle, w.asked_at from oma_mail_refs w
      join oma_mail_addresses a on a.account_id = w.account_id and a.accepted and w.asked_at >= a.accepted_since and a.email is not null and a.confirmed_at is not null
      join oma_identities i on i.account_id = w.account_id and i.provider = 'github' and i.handle is not null
    where w.next_at <= now() and (w.leased_until is null or w.leased_until <= now())
    order by w.next_at, w.account_id limit least(greatest(coalesce(p_limit, 0), 0), 200) for update of w skip locked
  ), lent as (
    update oma_mail_refs w set leased_until = now() + interval '30 minutes' from due where w.account_id = due.account_id returning w.account_id, due.handle, due.asked_at
  )
  select coalesce(json_agg(json_build_object('account', account_id, 'handle', handle,
    'since', to_char(greatest(asked_at, now() - interval '14 days') at time zone 'UTC', 'YYYY-MM-DD"T"HH24:MI:SS.MS"Z"'))), '[]'::json) into r from lent;
  return r;
end $$;

-- Nothing of theirs is refused now: looked at again in an hour. Their pull requests count as seen from here on.
create or replace function oma_mail_ref_none(p_accounts json) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
begin
  update oma_mail_refs set leased_until = null, primed = true, next_at = now() + interval '1 hour'
    where account_id in (select value::uuid from json_array_elements_text(coalesce(p_accounts, '[]'::json))) and leased_until > now();
  return json_build_object('ok', true);
end $$;

-- One lent account and all that is refused of its owner's now ([{"key", "mark"}], 1000 at most). The first time, its pull requests are only written
-- down. When something was never told, no such message left in 24 hours for the account or its mailbox (one mailbox can be on several accounts), and
-- there is room, opens one message: {"mail", "email", "fresh": [{"key", "mark"}] it is about}. Else {"next": why not}. Ends the loan.
create or replace function oma_mail_ref_take(p_account uuid, p_items json, p_unsub text, p_max integer, p_day_max integer) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare a oma_mail_addresses; w oma_mail_refs; v_id uuid; v_fresh json; v_last timestamptz; v_why text; v_next timestamptz;
begin
  if p_unsub is null then return json_build_object('error', 'bad_request'); end if;
  if json_array_length(coalesce(p_items, '[]'::json)) > 1000 then return json_build_object('error', 'too_many'); end if;
  select * into a from oma_mail_addresses where account_id = p_account for update;
  if not found or not a.accepted or a.email is null or a.confirmed_at is null then return json_build_object('next', 'off'); end if;
  select * into w from oma_mail_refs where account_id = p_account and leased_until > now() and asked_at >= a.accepted_since for update;
  if not found then return json_build_object('next', 'not_lent'); end if;
  if not w.primed then
    insert into oma_mail_refused (account_id, item, mark)
      select distinct p_account, key, coalesce(mark, '') from json_to_recordset(coalesce(p_items, '[]'::json)) as j(key text, mark text) where key like 'pr:%' on conflict do nothing;
  end if;
  perform pg_advisory_xact_lock(hashtext('oma_mail_new'));   -- (the lock of 041: one count at a time)
  select max(created_at) into v_last from oma_mails where kind = 'refused' and state <> 'not_sent' and (mailbox = a.mailbox or account_id = p_account) and created_at > now() - interval '24 hours';
  select json_agg(json_build_object('key', x.key, 'mark', x.mark)) into v_fresh
    from (select distinct key, coalesce(mark, '') as mark from json_to_recordset(coalesce(p_items, '[]'::json)) as j(key text, mark text)) x
    where not exists (select 1 from oma_mail_refused t where t.account_id = p_account and t.item = x.key and t.mark = x.mark);
  if v_fresh is null then v_why := 'told'; v_next := now() + interval '1 hour';
  elsif v_last is not null then v_why := 'day'; v_next := v_last + interval '24 hours';
  elsif oma_mail_ref_room(p_max, p_day_max) < 1 then v_why := 'room'; v_next := now() + interval '1 hour';
  else
    insert into oma_mails (kind, account_id, mailbox, unsub) values ('refused', p_account, a.mailbox, p_unsub) returning id into v_id;
    insert into oma_mail_refused (account_id, item, mark, mail_id)
      select p_account, j->>'key', j->>'mark', v_id from json_array_elements(v_fresh) j on conflict do nothing;
    v_next := now() + interval '24 hours';
  end if;
  update oma_mail_refs set leased_until = null, primed = true, next_at = v_next where account_id = p_account;
  if v_id is null then return json_build_object('next', v_why); end if;
  return json_build_object('mail', v_id, 'email', a.email, 'fresh', v_fresh);
end $$;

-- What became of a message: oma_mail_done, and refused at the door (not_sent) these count as not told; a dead address turns the emails off.
create or replace function oma_mail_ref_done(p_mail uuid, p_outcome text, p_code text) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare r json; v_account uuid;
begin
  select account_id into v_account from oma_mails where id = p_mail and kind = 'refused';
  if not found then return json_build_object('ok', false); end if;
  r := oma_mail_done(p_mail, p_outcome, p_code);
  if (r->>'ok')::boolean is not true then return r; end if;
  if p_outcome = 'not_sent' then
    delete from oma_mail_refused where mail_id = p_mail;
    update oma_mail_refs set next_at = now() + interval '1 hour' where account_id = v_account;
  elsif p_outcome = 'bad_address' and v_account is not null then
    perform oma_mail_accepted(v_account, false);
  end if;
  return r;
end $$;

do $grants$
declare f text;
begin
  foreach f in array array['oma_mail_ref_room(integer,integer)', 'oma_mail_ref_set(uuid,boolean)', 'oma_mail_ref_on(text)', 'oma_mail_ref_due(integer,integer,integer)',
    'oma_mail_ref_none(json)', 'oma_mail_ref_take(uuid,json,text,integer,integer)', 'oma_mail_ref_done(uuid,text,text)'] loop
    execute 'revoke all on function ' || f || ' from public, anon, authenticated';
    execute 'grant execute on function ' || f || ' to service_role';
  end loop;
end
$grants$;

-- Extend the secret-gated dispatcher without replacing any of its branches (as 030, 041, 046, 051 and 062 do).
do $mig$
declare d text; d2 text;
begin
  d := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure);
  if position($x$when 'mail_ref_due' then$x$ in d) > 0 then return; end if;
  d2 := replace(d,
    $x$    else
      raise exception 'unknown function %', p_fn;$x$,
    $y$    when 'mail_ref_due' then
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
    else
      raise exception 'unknown function %', p_fn;$y$);
  if d2 = d then raise exception 'oma_api: unknown-function branch not found'; end if;
  execute d2;
end
$mig$;

commit;
