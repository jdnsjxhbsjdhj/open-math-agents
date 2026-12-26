-- 051: "your files have been waiting for a long time" (lib/latecore.ts, lib/mailcore.ts runWaiting, docs/account-mail.md). After
-- 041 and 046. Applying 041 again puts its own oma_mail_share and oma_mail_new back: apply 051 again after it.
--
--   oma_mail_waits      new: who ticked the box of these messages and when (nobody else has a row), when the account is looked at next, and the loan
--                       to the run that is looking. It goes with the address (oma_mail_addresses)
--   oma_mail_told       new: what an account was told of: one row per item and state, so the same thing is never told twice
--   oma_mails.kind      also takes 'waiting' (the check is made again; the table is small, it holds 180 days of messages)
--   oma_mail_share      as in 041, plus 'waiting': the limits of these messages are below, not a share of 041's
--   oma_mail_new        one condition of 041's changed: the share of the accepted emails counts these messages too. So all kinds together never
--                       pass p_day_max, and confirmations, resets and warnings keep their whole share whatever leaves here
--   oma_mail_wait_due, oma_mail_wait_take, oma_mail_wait_none, oma_mail_wait_done, oma_mail_wait_set, oma_mail_wait_on   new
-- Who: the accounts with a confirmed address, the box "pull requests and proofs" ticked (oma_mail_addresses.accepted) and, since then, the box of
-- these messages. The first one alone is not enough: it was ticked for accepted work. The stop link is 041's (oma_mail_unsubscribe): it turns both
-- off, and ticking the first again does not bring the second back (asked_at against accepted_since).
-- Points, credits and profiles are neither read nor written. Additive and idempotent. Not applied, or MAIL_WAITING not "1": nothing is sent.

begin;
set local lock_timeout = '3s';

do $chk$ begin
  if to_regclass('public.oma_mail_addresses') is null or to_regprocedure('public.oma_mail_want(uuid,boolean)') is null then
    raise exception '051 needs 041_account_mail.sql and 046_mail_pull_requests.sql: apply them first';
  end if;
end $chk$;

do $kind$ begin
  if not exists (select 1 from pg_constraint where conrelid = 'public.oma_mails'::regclass and conname = 'oma_mails_kind_check' and pg_get_constraintdef(oid) like '%''waiting''%') then
    alter table oma_mails drop constraint if exists oma_mails_kind_check;
    alter table oma_mails add constraint oma_mails_kind_check check (kind in ('confirm', 'reset', 'notice', 'accepted', 'alert', 'waiting'));
  end if;
end $kind$;

create table if not exists oma_mail_waits (
  account_id uuid primary key references oma_mail_addresses(account_id) on delete cascade,
  asked_at timestamptz not null default now(),
  next_at timestamptz not null default now(),
  leased_until timestamptz
);
create table if not exists oma_mail_told (
  account_id uuid not null references oma_accounts(id) on delete cascade,
  item text not null check (item ~ '^(pr|r):[0-9]{1,12}$'),    -- a pull request's number, or a receipt's
  state text not null check (state ~ '^[a-z]{2,12}$'),
  mail_id uuid not null,
  created_at timestamptz not null default now(),
  primary key (account_id, item, state)
);
create index if not exists oma_mail_told_mail on oma_mail_told (mail_id);
create index if not exists oma_mail_told_created on oma_mail_told (created_at);
alter table oma_mail_waits enable row level security;
alter table oma_mail_told enable row level security;
revoke all on oma_mail_waits, oma_mail_told from public, anon, authenticated;

-- (whole, so that the room of 041 is never said to be low because of these messages, which leave by themselves when it is)
create or replace function oma_mail_share(p_kind text, p_day_max integer) returns integer
language sql immutable set search_path = public, pg_temp as $$
  select case p_kind when 'notice' then ceil(p_day_max * 0.3)::int when 'confirm' then floor(p_day_max * 0.25)::int when 'accepted' then floor(p_day_max * 0.2)::int
    when 'reset' then p_day_max - ceil(p_day_max * 0.3)::int - floor(p_day_max * 0.25)::int - floor(p_day_max * 0.2)::int when 'waiting' then p_day_max else 0 end
$$;

-- The accepted emails and these fit in the accepted ones' share together. (one condition of the function as it is, not the whole of it again)
do $new$
declare d text; d2 text;
begin
  d := pg_get_functiondef('public.oma_mail_new(text,uuid,text,integer,text,text,boolean)'::regprocedure);
  if position($x$or (p_kind = 'accepted' and kind = 'waiting')$x$ in d) > 0 then return; end if;
  d2 := replace(d, $x$state <> 'not_sent' and kind = p_kind) >= v_max$x$, $y$state <> 'not_sent' and (kind = p_kind or (p_kind = 'accepted' and kind = 'waiting'))) >= v_max$y$);
  if d2 = d then raise exception 'oma_mail_new: the count of the share not found'; end if;
  execute d2;
end
$new$;

-- How many may still leave now: at most p_hour in an hour, a tenth of p_day_max in 24 hours, no more than the accepted emails leave of their
-- share, and none once half of p_day_max is used by all the messages together: resets, confirmations and warnings come first.
create or replace function oma_mail_wait_room(p_hour integer, p_day_max integer) returns integer
language sql stable security definer set search_path = public, pg_temp as $$
  select greatest(0, least(coalesce(p_hour, 0) - count(*) filter (where kind = 'waiting' and created_at > now() - interval '1 hour'),
    floor(coalesce(p_day_max, 0) * 0.1) - count(*) filter (where kind = 'waiting'),
    oma_mail_share('accepted', coalesce(p_day_max, 0)) - count(*) filter (where kind in ('accepted', 'waiting')), floor(coalesce(p_day_max, 0) * 0.5) - count(*)))::int
  from oma_mails where created_at > now() - interval '24 hours' and state <> 'not_sent'
$$;

-- The accounts to look at now, each lent to this run for 30 minutes, those never looked at first: [{"account", "handle"}]. None while no
-- message may leave.
create or replace function oma_mail_wait_due(p_limit integer, p_hour integer, p_day_max integer) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare r json;
begin
  if oma_mail_wait_room(p_hour, p_day_max) < 1 then return '[]'::json; end if;
  delete from oma_mail_told where created_at < now() - interval '400 days';
  with due as (
    select w.account_id, i.handle from oma_mail_waits w
      join oma_mail_addresses a on a.account_id = w.account_id and a.accepted and w.asked_at >= a.accepted_since and a.email is not null and a.confirmed_at is not null
      join oma_identities i on i.account_id = w.account_id and i.provider = 'github' and i.handle is not null
    where w.next_at <= now() and (w.leased_until is null or w.leased_until <= now())
    order by w.next_at, w.account_id limit least(greatest(coalesce(p_limit, 0), 0), 200) for update of w skip locked
  ), lent as (
    update oma_mail_waits w set leased_until = now() + interval '30 minutes' from due where w.account_id = due.account_id returning w.account_id, due.handle
  )
  select coalesce(json_agg(json_build_object('account', account_id, 'handle', handle)), '[]'::json) into r from lent;
  return r;
end $$;

-- The box of these messages, on or off. On needs the box of 041 on. Off forgets that it was ever asked for.
create or replace function oma_mail_wait_set(p_account uuid, p_on boolean) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
begin
  if p_on is null then return json_build_object('error', 'bad_request'); end if;
  if not p_on then delete from oma_mail_waits where account_id = p_account; return json_build_object('ok', true); end if;
  insert into oma_mail_waits (account_id) select account_id from oma_mail_addresses where account_id = p_account and accepted
    on conflict (account_id) do update set asked_at = now();
  return json_build_object('ok', found);
end $$;

-- Whether it is on, for a live session's own account (as oma_mail_state): {"on"}.
create or replace function oma_mail_wait_on(p_session text) returns json
language sql stable security definer set search_path = public, pg_temp as $$
  select json_build_object('on', exists (select 1 from oma_auth_sessions s join oma_mail_addresses a on a.account_id = s.account_id and a.accepted
    join oma_mail_waits w on w.account_id = a.account_id and w.asked_at >= a.accepted_since where s.id_hash = p_session and s.expires_at > now()))
$$;

-- Nothing of theirs waits for long: looked at again in a day.
create or replace function oma_mail_wait_none(p_accounts json) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
begin
  update oma_mail_waits set leased_until = null, next_at = now() + interval '1 day'
    where account_id in (select value::uuid from json_array_elements_text(coalesce(p_accounts, '[]'::json))) and leased_until > now();
  return json_build_object('ok', true);
end $$;

-- One lent account and all it has waiting for long ([{"key", "state"}]). When some of it was never told in that state, no such message
-- left in 7 days for the account or its mailbox (one mailbox can be on several accounts), and there is room, opens one message:
-- {"mail", "email", "fresh": the keys it is about}. Else {"next": why not}. Ends the loan.
create or replace function oma_mail_wait_take(p_account uuid, p_items json, p_unsub text, p_hour integer, p_day_max integer) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare a oma_mail_addresses; v_id uuid; v_fresh json; v_last timestamptz; v_why text; v_next timestamptz;
begin
  if p_unsub is null then return json_build_object('error', 'bad_request'); end if;
  select * into a from oma_mail_addresses where account_id = p_account for update;
  if not found or not a.accepted or a.email is null or a.confirmed_at is null then return json_build_object('next', 'off'); end if;
  perform 1 from oma_mail_waits where account_id = p_account and leased_until > now() and asked_at >= a.accepted_since for update;
  if not found then return json_build_object('next', 'not_lent'); end if;
  perform pg_advisory_xact_lock(hashtext('oma_mail_new'));   -- (the lock of 041: one count at a time)
  select max(created_at) into v_last from oma_mails where kind = 'waiting' and state <> 'not_sent' and (mailbox = a.mailbox or account_id = p_account) and created_at > now() - interval '7 days';
  select json_agg(x.key) into v_fresh from (select distinct key, state from json_to_recordset(coalesce(p_items, '[]'::json)) as j(key text, state text)) x
    where not exists (select 1 from oma_mail_told t where t.account_id = p_account and t.item = x.key and t.state = x.state);
  if v_last is not null then v_why := 'week'; v_next := v_last + interval '7 days';
  elsif v_fresh is null then v_why := 'told'; v_next := now() + interval '1 day';
  elsif oma_mail_wait_room(p_hour, p_day_max) < 1 then v_why := 'room'; v_next := now() + interval '1 hour';
  else
    insert into oma_mails (kind, account_id, mailbox, unsub) values ('waiting', p_account, a.mailbox, p_unsub) returning id into v_id;
    insert into oma_mail_told (account_id, item, state, mail_id)
      select distinct p_account, key, state, v_id from json_to_recordset(p_items) as j(key text, state text) on conflict do nothing;
    v_next := now() + interval '7 days';
  end if;
  update oma_mail_waits set leased_until = null, next_at = v_next where account_id = p_account;
  if v_id is null then return json_build_object('next', v_why); end if;
  return json_build_object('mail', v_id, 'email', a.email, 'fresh', v_fresh);
end $$;

-- What became of a message: oma_mail_done, and refused at the door (not_sent) these items count as not told; a dead address turns the emails off.
create or replace function oma_mail_wait_done(p_mail uuid, p_outcome text, p_code text) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare r json; v_account uuid;
begin
  select account_id into v_account from oma_mails where id = p_mail and kind = 'waiting';
  if not found then return json_build_object('ok', false); end if;
  r := oma_mail_done(p_mail, p_outcome, p_code);
  if (r->>'ok')::boolean is not true then return r; end if;
  if p_outcome = 'not_sent' then
    delete from oma_mail_told where mail_id = p_mail;
    update oma_mail_waits set next_at = now() + interval '1 hour' where account_id = v_account;
  elsif p_outcome = 'bad_address' and v_account is not null then
    perform oma_mail_accepted(v_account, false);
  end if;
  return r;
end $$;

do $grants$
declare f text;
begin
  foreach f in array array['oma_mail_share(text,integer)', 'oma_mail_wait_room(integer,integer)', 'oma_mail_wait_due(integer,integer,integer)', 'oma_mail_wait_none(json)',
    'oma_mail_wait_take(uuid,json,text,integer,integer)', 'oma_mail_wait_done(uuid,text,text)',
    'oma_mail_wait_set(uuid,boolean)', 'oma_mail_wait_on(text)'] loop
    execute 'revoke all on function ' || f || ' from public, anon, authenticated';
    execute 'grant execute on function ' || f || ' to service_role';
  end loop;
end
$grants$;

-- Extend the secret-gated dispatcher without replacing any of its branches (as 030, 041 and 046 do).
do $mig$
declare d text; d2 text;
begin
  d := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure);
  if position($x$when 'mail_wait_due' then$x$ in d) > 0 then return; end if;
  d2 := replace(d,
    $x$    else
      raise exception 'unknown function %', p_fn;$x$,
    $y$    when 'mail_wait_due' then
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
    else
      raise exception 'unknown function %', p_fn;$y$);
  if d2 = d then raise exception 'oma_api: unknown-function branch not found'; end if;
  execute d2;
end
$mig$;

commit;
