-- 053: the operations notice (lib/opsnotice.ts, docs/ops-notice.md). Needs 041_account_mail.sql. Any order with the ones after it.
--
-- What it adds: the one person it is for (oma_private.ops_owner, a single row, empty until oma_ops_owner_set is run by hand), and
-- oma_ops_mail with its branch in oma_api. That one takes no argument: whoever asks, and whatever is asked, the message is for that
-- person. It opens at most 4 in 24 hours. The row holds the numeric id of the GitHub login, the account and the SHA-256 of the
-- address confirmed that day, not the address. All three must still be true together, or nobody is written to: a login renamed changes nothing;
-- a login unlinked or moved to another account, an address changed or removed, or an account deleted ends it until it is set again.
-- Its messages are rows of oma_mails of kind 'alert' with an account; those of oma_mail_room have none. One condition is added to that function, as
-- it is found, so that a notice does not hide the "most of today's emails are used" message.
-- The private page /owner reads the same row, through its own function (063_owner_session.sql).
-- No other table or function is changed. Idempotent: the row stays. Not applied, or no row: nothing is sent. (Running 041 again puts its
-- oma_mail_room back: run 053 after it.)
begin;
set local lock_timeout = '3s';

do $chk$ begin
  if to_regclass('public.oma_mail_addresses') is null then raise exception '053 needs 041_account_mail.sql: apply it first'; end if;
end $chk$;

create table if not exists oma_private.ops_owner (
  one boolean primary key default true check (one),   -- never two rows
  github text not null check (github ~ '^[1-9][0-9]{0,19}$'),
  account_id uuid not null references oma_accounts(id) on delete cascade,
  address_sha text not null check (address_sha ~ '^[0-9a-f]{64}$'),
  set_at timestamptz not null default now()
);
alter table oma_private.ops_owner enable row level security;
revoke all on oma_private.ops_owner from public, anon, authenticated, service_role;

-- Run by hand, once, in the SQL editor: no role of the site may call it and no route leads to it. p_login must be the login the account
-- has for that id, so that a wrong number sets nobody. Never answers with an address.
create or replace function oma_ops_owner_set(p_github text, p_login text) returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare v_account uuid; v_handle text; v_email text;
begin
  select account_id, handle into v_account, v_handle from oma_identities where provider = 'github' and subject = p_github;
  if not found or p_login is null or lower(v_handle) is distinct from lower(p_login) then return json_build_object('error', 'no_such_login'); end if;
  select email into v_email from oma_mail_addresses where account_id = v_account and email is not null and confirmed_at is not null;
  if not found then return json_build_object('error', 'no_confirmed_address'); end if;
  insert into oma_private.ops_owner (github, account_id, address_sha) values (p_github, v_account, encode(sha256(convert_to(v_email, 'UTF8')), 'hex'))
    on conflict (one) do update set github = excluded.github, account_id = excluded.account_id, address_sha = excluded.address_sha, set_at = now();
  return json_build_object('ok', true);
end $$;

-- {"mail", "email"}; {} nobody set, or no longer the same login, account and confirmed address; {"error": "limit"} 4 left in the last 24 hours.
create or replace function oma_ops_mail() returns json
language plpgsql security definer set search_path = public, pg_temp as $$
declare a oma_mail_addresses; v_id uuid;
begin
  select m.* into a from oma_private.ops_owner o
    join oma_identities i on i.provider = 'github' and i.subject = o.github and i.account_id = o.account_id
    join oma_mail_addresses m on m.account_id = o.account_id and m.confirmed_at is not null and encode(sha256(convert_to(m.email, 'UTF8')), 'hex') = o.address_sha;
  if not found then return '{}'::json; end if;
  perform pg_advisory_xact_lock(hashtext('oma_mail_new'));
  if (select count(*) from oma_mails where kind = 'alert' and account_id is not null and created_at > now() - interval '24 hours' and state <> 'not_sent') >= 4 then
    return json_build_object('error', 'limit');
  end if;
  insert into oma_mails (kind, account_id, mailbox) values ('alert', a.account_id, a.mailbox) returning id into v_id;
  return json_build_object('mail', v_id, 'email', a.email);
end $$;

revoke all on function oma_ops_owner_set(text, text) from public, anon, authenticated, service_role;
revoke all on function oma_ops_mail() from public, anon, authenticated;
grant execute on function oma_ops_mail() to service_role;

do $room$
declare d text := pg_get_functiondef('public.oma_mail_room(integer,text)'::regprocedure); d2 text;
begin
  if position($x$kind = 'alert' and account_id is null and created_at$x$ in d) > 0 then return; end if;
  d2 := replace(d, $x$kind = 'alert' and created_at$x$, $y$kind = 'alert' and account_id is null and created_at$y$);
  if d2 = d then raise exception 'oma_mail_room: its own alert not found'; end if;
  execute d2;
end
$room$;

-- Extend the secret-gated dispatcher without replacing any of its branches (as 030, 041 and 046 do).
do $mig$
declare d text; d2 text;
begin
  d := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure);
  if position($x$return oma_ops_mail();$x$ in d) > 0 then return; end if;
  if position($x$when 'ops_mail' then$x$ in d) > 0 then raise exception 'oma_api: an ops_mail branch that is not this file''s'; end if;
  d2 := replace(d,
    $x$    else
      raise exception 'unknown function %', p_fn;$x$,
    $y$    when 'ops_mail' then
      return oma_ops_mail();
    else
      raise exception 'unknown function %', p_fn;$y$);
  if d2 = d then raise exception 'oma_api: unknown-function branch not found'; end if;
  execute d2;
end
$mig$;

commit;
