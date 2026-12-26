-- 062: "your proof was shortened by somebody" (lib/shortercore.ts, lib/shorternews.ts, docs/account-mail.md). After 041, 046 and 051.
-- 041 applied again puts its own oma_mail_new back: apply 051, then 062 again. 051 alone, applied again after this file, refuses and changes nothing. To undo
-- 051, undo this one first.
--
--   oma_shortened       new: one row for each shorter proof merged in place of somebody else's: whose it replaced, by whom, both lengths. Made from
--                       oma_events and oma_solutions, all of it public already. Kept 400 days
--   oma_shortened_to    new, one row: the last event looked at. It starts at the newest event of the day this file is applied: nothing older is ever told
--   oma_mail_shorts     new: who ticked the box of these emails and when (nobody else has a row). It goes with the address (oma_mail_addresses)
--   oma_mails.kind      also takes 'shorter' (the check is made again; the table is small, it holds 180 days of messages)
--   oma_mail_new, oma_mail_wait_room, oma_mail_share   one condition of each: the share of the accepted emails counts these messages too, so all kinds
--                       together still never pass p_day_max, and confirmations, resets and warnings keep their whole share
--   oma_short_*, oma_mail_short_*   new functions, and their branches of oma_api
-- Credits, points, solutions and events are read, never written. Additive and idempotent. Not applied, or the switches off: nothing changes.

begin;
set local lock_timeout = '3s';

do $chk$ begin
  if to_regclass('public.oma_mail_waits') is null or to_regprocedure('public.oma_mail_wait_room(integer,integer)') is null then
    raise exception '062 needs 041_account_mail.sql, 046_mail_pull_requests.sql and 051_mail_waiting.sql: apply them first';
  end if;
end $chk$;

-- (the kinds that are there, and this one: whatever another migration added stays)
do $kind$ declare d text; begin
  select pg_get_constraintdef(oid) into d from pg_constraint where conrelid = 'public.oma_mails'::regclass and conname = 'oma_mails_kind_check';
  if d is null or position('''waiting''::text' in d) = 0 then raise exception 'oma_mails_kind_check not as expected'; end if;
  if position('''shorter''' in d) = 0 then
    alter table oma_mails drop constraint oma_mails_kind_check;
    execute 'alter table oma_mails add constraint oma_mails_kind_check ' || replace(d, '''waiting''::text', '''waiting''::text, ''shorter''::text');
  end if;
end $kind$;

create table if not exists oma_shortened (
  event_id bigint primary key,       -- oma_events, kind 'shorter'
  problem_id text not null,
  owner text,                        -- whose version was on main until then; null: not known yet (oma_short_who)
  by_handle text not null,
  link text not null,                -- the pull request or receipt of the shorter one, and of the one it replaced
  old_link text,
  old_len integer check (old_len > 0),
  new_len integer check (new_len > 0 and new_len < old_len),
  unit text check (unit in ('lines', 'characters')),
  tries smallint not null default 0, -- readings that did not give both lengths: after three, it is told without them
  at timestamptz not null,           -- when it was credited
  mail_id uuid,
  check ((old_len is null) = (new_len is null) and (old_len is null) = (unit is null))
);
create index if not exists oma_shortened_owner on oma_shortened (lower(owner), at desc);
create index if not exists oma_shortened_unread on oma_shortened (event_id) where old_len is null and tries < 3;
create index if not exists oma_shortened_mail on oma_shortened (mail_id) where mail_id is not null;
create table if not exists oma_shortened_to (k boolean primary key default true check (k), id bigint not null);
insert into oma_shortened_to (id) select coalesce(max(id), 0) from oma_events on conflict (k) do nothing;
create table if not exists oma_mail_shorts (
  account_id uuid primary key references oma_mail_addresses(account_id) on delete cascade,
  asked_at timestamptz not null default now(),
  last_at timestamptz                -- the last message opened: whoever had none for the longest time goes first
);
alter table oma_shortened enable row level security;
alter table oma_shortened_to enable row level security;
alter table oma_mail_shorts enable row level security;
revoke all on oma_shortened, oma_shortened_to, oma_mail_shorts from public, anon, authenticated;

-- One condition in each of three functions as they are, not the whole of them again.
do $new$
declare r record; d text;
begin
  for r in select * from (values
    ('oma_mail_new(text,uuid,text,integer,text,text,boolean)', $x$(p_kind = 'accepted' and kind = 'waiting')$x$, $x$(p_kind = 'accepted' and kind in ('waiting', 'shorter'))$x$),
    ('oma_mail_wait_room(integer,integer)', $x$kind in ('accepted', 'waiting')$x$, $x$kind in ('accepted', 'waiting', 'shorter')$x$),
    ('oma_mail_share(text,integer)', $x$when 'waiting' then p_day_max$x$, $x$when 'waiting' then p_day_max when 'shorter' then p_day_max$x$)) v(f, a, b) loop
    d := pg_get_functiondef(('public.' || r.f)::regprocedure);
    if position(r.b in d) > 0 then continue; end if;
    if position(r.a in d) = 0 then raise exception '%: the condition was not found', r.f; end if;
    execute replace(d, r.a, r.b);
  end loop;
end
$new$;

-- The new shorter proofs since the last look, written down with whose version each replaced: the last shorter one before it, else the first proof
-- credited (a problem closed by a reduction has no file of its own: those credits, "#closed", are left out). One's own are left out. Many first proofs are in
-- the site's ledger of merged pull requests and not in oma_solutions, or are credited late: their author is not known here, and is written down as not known.
-- Then those whose lengths are still to be read, oldest first: [{"id", "path", "link", "old_link"}], of the last 30 days and of people with a
-- GitHub login here only: nobody else can see this news. And those of the last 14 days without a known author: {"id", "problem", "at"}, for oma_short_who.
create or replace function oma_short_scan(p_limit integer) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare v_from bigint; v_to bigint; r json;
begin
  select id into v_from from oma_shortened_to where k for update skip locked;
  if v_from is null then return '[]'::json; end if;   -- (another run is at it)
  -- (up to two minutes ago: an event being written now may have a smaller number than one already there)
  select max(id) into v_to from (select id, created_at from oma_events where id > v_from order by id limit 100000) e where created_at < now() - interval '2 minutes';
  if v_to is not null then
    insert into oma_shortened (event_id, problem_id, owner, by_handle, link, old_link, at)
      select e.id, e.problem_id, w.handle, e.handle, e.detail, w.link, e.created_at
      from oma_events e left join lateral (
        select handle, link from (
          (select p.handle, p.detail as link, 1 as o from oma_events p where p.kind = 'shorter' and p.problem_id = e.problem_id and p.id < e.id order by p.id desc limit 1)
          union all
          (select s.handle, s.pr_url, 2 from oma_solutions s where s.problem_id = e.problem_id and s.verdict = 'accepted' and s.pr_url not like '%#closed' and s.created_at < e.created_at
            order by s.created_at, s.pr_url limit 1)) x order by o limit 1) w on true
      where e.id > v_from and e.id <= v_to and e.kind = 'shorter' and e.handle is not null and e.detail is not null and (w.handle is null or lower(w.handle) <> lower(e.handle))
    on conflict (event_id) do nothing;
    update oma_shortened_to set id = v_to where k;
    delete from oma_shortened where at < now() - interval '400 days';
  end if;
  select coalesce(json_agg(j), '[]'::json) into r from (
    (select json_build_object('id', event_id, 'path', 'proofs/' || problem_id || '.lean', 'link', link, 'old_link', old_link) as j from (select * from oma_shortened o where old_len is null and tries < 3 and at > now() - interval '30 days'
      and exists (select 1 from oma_identities i where i.provider = 'github' and lower(i.handle) = lower(o.owner)) order by event_id limit least(greatest(coalesce(p_limit, 0), 0), 50)) s)
    union all
    (select json_build_object('id', event_id, 'problem', problem_id, 'at', at) from oma_shortened where owner is null and at > now() - interval '14 days' order by event_id desc limit 200)) x;
  return r;
end $$;

-- Whose version those were, once the site's whole list of first proofs has it: [{"id", "owner", "link"}]. One's own is no news. A known author never changes.
create or replace function oma_short_who(p_rows json) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
begin
  delete from oma_shortened s using json_to_recordset(coalesce(p_rows, '[]'::json)) as x(id bigint, owner text)
    where s.event_id = x.id and s.owner is null and lower(x.owner) = lower(s.by_handle);
  update oma_shortened s set owner = x.owner, old_link = x.link from json_to_recordset(coalesce(p_rows, '[]'::json)) as x(id bigint, owner text, link text)
    where s.event_id = x.id and s.owner is null and x.owner <> '';
  return json_build_object('ok', true);
end $$;

-- What was read: [{"id", "old", "new", "unit"}], or without lengths when they could not be told.
create or replace function oma_short_len(p_rows json) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
begin
  update oma_shortened s set tries = s.tries + 1, old_len = j.old, new_len = j.new, unit = j.unit
    from (select id, case when ok then old end as old, case when ok then new end as new, case when ok then unit end as unit from (
      select *, coalesce(new > 0 and new < old and unit in ('lines', 'characters'), false) as ok
      from json_to_recordset(coalesce(p_rows, '[]'::json)) as x(id bigint, old integer, new integer, unit text)) y) j
    where s.event_id = j.id and s.old_len is null;
  return json_build_object('ok', true);
end $$;

-- What of a handle's was shortened in the last p_days days, each problem once, latest first, 50 at most: {"total", "rows"}.
create or replace function oma_short_mine(p_handle text, p_days integer) returns json
language sql stable security definer set search_path = public, pg_temp as $$
  with mine as (select distinct on (problem_id) * from oma_shortened where lower(owner) = lower(p_handle) and at > now() - make_interval(days => least(greatest(coalesce(p_days, 0), 0), 400))
    order by problem_id, at desc, event_id desc)
  select json_build_object('total', (select count(*) from mine), 'rows', (select coalesce(json_agg(json_build_object(
      'id', problem_id, 'by', by_handle, 'link', link, 'old', old_len, 'new', new_len, 'unit', unit, 'at', at) order by at desc, event_id desc), '[]'::json)
    from (select * from mine order by at desc, event_id desc limit 50) x))
$$;

-- How many emails may still leave now: at most p_max in 24 hours, no more than the accepted emails and those about a long wait leave of their share,
-- none once half of p_day_max is used by all the messages together, none in the 12 hours after the service said its own daily limit was reached, nor in the
-- hour after it refused one of these.
create or replace function oma_mail_short_room(p_max integer, p_day_max integer) returns integer
language sql stable security definer set search_path = public, pg_temp as $$
  select case when exists (select 1 from oma_mails where created_at > now() - interval '12 hours'
      and (code = 'E_DAILY_LIMIT_EXCEEDED' or (kind = 'shorter' and state = 'not_sent' and created_at > now() - interval '1 hour'))) then 0
    else (select greatest(0, least(coalesce(p_max, 0) - count(*) filter (where kind = 'shorter'),
      oma_mail_share('accepted', coalesce(p_day_max, 0)) - count(*) filter (where kind in ('accepted', 'waiting', 'shorter')), floor(coalesce(p_day_max, 0) * 0.5) - count(*)))::int
      from oma_mails where created_at > now() - interval '24 hours' and state <> 'not_sent') end
$$;

-- The box of these emails, on or off. On needs the box of 041 on, as that of 051: the stop link turns all of them off. Off forgets that it was ever asked for.
create or replace function oma_mail_short_set(p_account uuid, p_on boolean) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
begin
  if p_on is null then return json_build_object('error', 'bad_request'); end if;
  if not p_on then delete from oma_mail_shorts where account_id = p_account; return json_build_object('ok', true); end if;
  insert into oma_mail_shorts (account_id) select account_id from oma_mail_addresses where account_id = p_account and accepted
    on conflict (account_id) do update set asked_at = case when oma_mail_shorts.asked_at >= (select accepted_since from oma_mail_addresses where account_id = p_account) then oma_mail_shorts.asked_at else now() end;
  return json_build_object('ok', found);
end $$;

-- Whether it is on, for a live session's own account (as oma_mail_wait_on): {"on"}.
create or replace function oma_mail_short_on(p_session text) returns json
language sql stable security definer set search_path = public, pg_temp as $$
  select json_build_object('on', exists (select 1 from oma_auth_sessions s join oma_mail_addresses a on a.account_id = s.account_id and a.accepted
    join oma_mail_shorts w on w.account_id = a.account_id and w.asked_at >= a.accepted_since where s.id_hash = p_session and s.expires_at > now()))
$$;

-- Opens the next message, if somebody is due and there is room: everything of theirs shortened since they ticked the box and in the last 14 days, never told
-- before, its lengths read or given up. At most one in 24 hours for an account and for its mailbox. {"mail", "email", "total", "items": the latest 10}, or null.
create or replace function oma_mail_short_take(p_unsub text, p_max integer, p_day_max integer) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare a record; v_id uuid; v_total integer; v_items json;
begin
  if p_unsub is null then return json_build_object('error', 'bad_request'); end if;
  perform pg_advisory_xact_lock(hashtext('oma_mail_new'));   -- (the lock of 041: one count at a time)
  if oma_mail_short_room(p_max, p_day_max) < 1 then return null; end if;
  select w.account_id, w.asked_at, m.email, m.mailbox, i.handle into a from oma_mail_shorts w
    join oma_mail_addresses m on m.account_id = w.account_id and m.accepted and w.asked_at >= m.accepted_since and m.email is not null and m.confirmed_at is not null
    join oma_identities i on i.account_id = w.account_id and i.provider = 'github' and i.handle is not null
    where exists (select 1 from oma_shortened s where lower(s.owner) = lower(i.handle) and s.at > greatest(w.asked_at, now() - interval '14 days') and s.mail_id is null and (s.old_len is not null or s.tries >= 3))
      and not exists (select 1 from oma_mails o where o.kind = 'shorter' and o.state <> 'not_sent' and o.created_at > now() - interval '24 hours' and (o.account_id = w.account_id or o.mailbox = m.mailbox))
    order by w.last_at nulls first, w.asked_at, w.account_id limit 1 for update of w, m skip locked;
    -- (skip locked: the other emails lock the address, then the count above; waiting here for an address could block both)
  if not found then return null; end if;
  insert into oma_mails (kind, account_id, mailbox, unsub) values ('shorter', a.account_id, a.mailbox, p_unsub) returning id into v_id;
  with every as (
    update oma_shortened s set mail_id = v_id where lower(s.owner) = lower(a.handle) and s.at > greatest(a.asked_at, now() - interval '14 days') and s.mail_id is null
      and (s.old_len is not null or s.tries >= 3) returning s.*
  ), told as (select distinct on (problem_id) * from every order by problem_id, at desc, event_id desc) select count(*), (select json_agg(json_build_object('id', problem_id, 'by', by_handle, 'link', link, 'old', old_len, 'new', new_len, 'unit', unit, 'at', at) order by at desc, event_id desc)
      from (select * from told order by at desc, event_id desc limit 10) x) into v_total, v_items from told;
  update oma_mail_shorts set last_at = now() where account_id = a.account_id;
  return json_build_object('mail', v_id, 'email', a.email, 'total', v_total, 'items', v_items);
end $$;

-- What became of a message: oma_mail_done, and refused at the door (not_sent) it was not told; a dead address turns the emails off.
create or replace function oma_mail_short_done(p_mail uuid, p_outcome text, p_code text) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare r json; v_account uuid;
begin
  select account_id into v_account from oma_mails where id = p_mail and kind = 'shorter';
  if not found then return json_build_object('ok', false); end if;
  r := oma_mail_done(p_mail, p_outcome, p_code);
  if (r->>'ok')::boolean is not true then return r; end if;
  if p_outcome = 'not_sent' then update oma_shortened set mail_id = null where mail_id = p_mail;
  elsif p_outcome = 'bad_address' and v_account is not null then perform oma_mail_accepted(v_account, false); end if;
  return r;
end $$;

do $grants$
declare f text;
begin
  foreach f in array array['oma_short_scan(integer)', 'oma_short_who(json)', 'oma_short_len(json)', 'oma_short_mine(text,integer)', 'oma_mail_short_room(integer,integer)', 'oma_mail_short_set(uuid,boolean)',
    'oma_mail_short_on(text)', 'oma_mail_short_take(text,integer,integer)', 'oma_mail_short_done(uuid,text,text)'] loop
    execute 'revoke all on function ' || f || ' from public, anon, authenticated';
    execute 'grant execute on function ' || f || ' to service_role';
  end loop;
end
$grants$;

-- Extend the secret-gated dispatcher without replacing any of its branches (as 030, 041, 046 and 051 do).
do $mig$
declare d text; d2 text;
begin
  d := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure);
  if position($x$when 'short_scan' then$x$ in d) > 0 then return; end if;
  d2 := replace(d,
    $x$    else
      raise exception 'unknown function %', p_fn;$x$,
    $y$    when 'short_scan' then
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
    else
      raise exception 'unknown function %', p_fn;$y$);
  if d2 = d then raise exception 'oma_api: unknown-function branch not found'; end if;
  execute d2;
end
$mig$;

commit;
