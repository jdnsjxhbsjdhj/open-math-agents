-- 052: attempt records, on top of 029 (which stays as published). 029 keeps one row per desk session that ran a check or
-- ended: model, optional token counts, number of local Lean checks, kinds of failure, outcome, duration. This file makes it
-- fit to switch on:
--   1. the record function: the 24-hour lease rule of 032 (so 032 need not run again), the first outcome stays, at most
--      1,000 checks counted per session, a model name that cannot hold an address, a link or a long text, and a lock limit;
--   2. two indexes nothing reads are replaced by one on started_at;
--   3. rows older than 90 days become daily totals by model, without names or problems, and are deleted (attempt_prune);
--   4. attempt_stats: counts by model for the owner's page (app/owner/attempts). No public page reads any of this.
-- Needs 029. Apply 029 inside a transaction with a lock limit (docs/attempt-records.md): its foreign key waits for open
-- writes on oma_leases, and claims would queue behind it. This file takes no lock on oma_leases or oma_solutions.
-- One transaction, idempotent. Not while another migration edits oma_api. Undo: supabase/operations/052_attempt_records_rollback.sql
begin;
set local lock_timeout = '3s';

do $$ begin
  if to_regclass('public.oma_attempt_telemetry') is null
     or to_regprocedure('public.oma_attempt_telemetry_record(uuid,integer,bigint,bigint,text,text,boolean,text)') is null then
    raise exception '052: apply 029_attempt_telemetry.sql first';
  end if;
end $$;

drop index if exists oma_attempt_telemetry_problem, oma_attempt_telemetry_model;
create index if not exists oma_attempt_telemetry_started on oma_attempt_telemetry (started_at);

create or replace function oma_attempt_telemetry_record(
  p_lease uuid, p_lean_attempt_delta integer, p_input_tokens bigint, p_output_tokens bigint,
  p_model text, p_failure_category text, p_finish boolean, p_outcome text
) returns json language plpgsql security definer set search_path = public, pg_temp set lock_timeout = '1s' as $$
declare
  v oma_leases;
  v_model text := nullif(btrim(p_model), '');
begin
  if coalesce(p_lean_attempt_delta, -1) not between 0 and 1
     or p_input_tokens < 0 or p_input_tokens > 1000000000
     or p_output_tokens < 0 or p_output_tokens > 1000000000
     or (p_failure_category is not null and p_failure_category not in ('lint','compile','timeout','forbidden_axiom','checker_fault'))
     or (p_finish and (p_outcome is null or p_outcome not in ('submitted','released'))) then
    return json_build_object('error', 'bad_telemetry');
  end if;
  -- The site already keeps only names of known models (lib/attemptmodel.ts); whatever else arrives is not stored as typed.
  if v_model !~ '^[A-Za-z0-9 ._:/()+,\[\]-]{1,60}$' or v_model like '%://%' then v_model := 'other'; end if;
  -- the rule of oma_note (032): an old lease id, public in a pull request, writes nothing
  select * into v from oma_leases where id = p_lease
    and (created_at > now() - interval '24 hours' or (status = 'active' and beat_at > now() - interval '15 minutes'));
  if not found then return json_build_object('error', 'unknown_lease'); end if;
  insert into oma_attempt_telemetry as t (
    lease_id, problem_id, handle, model, input_tokens, output_tokens, lean_verification_attempts,
    failure_categories, outcome, started_at, completed_at, duration_seconds
  ) values (
    v.id, v.problem_id, v.handle, v_model, p_input_tokens, p_output_tokens,
    p_lean_attempt_delta, case when p_failure_category is null then '{}' else array[p_failure_category] end,
    case when p_finish then p_outcome end, v.created_at,
    case when p_finish then now() end,
    case when p_finish then greatest(0, floor(extract(epoch from now() - v.created_at))::integer) end
  ) on conflict (lease_id) do update set
    model = coalesce(excluded.model, t.model),
    input_tokens = coalesce(excluded.input_tokens, t.input_tokens),
    output_tokens = coalesce(excluded.output_tokens, t.output_tokens),
    lean_verification_attempts = t.lean_verification_attempts + excluded.lean_verification_attempts,
    failure_categories = (select coalesce(array_agg(distinct c order by c), '{}') from unnest(t.failure_categories || excluded.failure_categories) c),
    outcome = coalesce(t.outcome, excluded.outcome),
    completed_at = coalesce(t.completed_at, excluded.completed_at),
    duration_seconds = coalesce(t.duration_seconds, excluded.duration_seconds),
    updated_at = now()
  where t.lean_verification_attempts < 1000 or excluded.outcome is not null;
  return json_build_object('ok', true);
end $$;
revoke all on function oma_attempt_telemetry_record(uuid, integer, bigint, bigint, text, text, boolean, text) from public, anon, authenticated;
grant execute on function oma_attempt_telemetry_record(uuid, integer, bigint, bigint, text, text, boolean, text) to service_role;

-- What is left of the old rows: totals only, no name, no problem, no session.
create table if not exists oma_attempt_days (
  day date not null,
  model text not null,
  attempts integer not null default 0,
  submitted integer not null default 0,
  released integer not null default 0,
  no_outcome integer not null default 0,
  accepted integer not null default 0,
  checks bigint not null default 0,
  primary key (day, model)
);
alter table oma_attempt_days enable row level security;
revoke all on oma_attempt_days from public, anon, authenticated;

-- Accepted: the same person's result on the same problem was accepted after the session began.
create or replace function oma_attempt_prune(p_days integer, p_limit integer) returns json
language plpgsql security definer set search_path = public, pg_temp set lock_timeout = '1s' as $$
declare n integer;
begin
  with old as (
    delete from oma_attempt_telemetry where lease_id in (
      select lease_id from oma_attempt_telemetry
      where started_at < now() - make_interval(days => greatest(coalesce(p_days, 90), 1))
      order by started_at limit least(greatest(coalesce(p_limit, 5000), 1), 20000) for update skip locked)
    returning *
  ), sums as (
    insert into oma_attempt_days as d (day, model, attempts, submitted, released, no_outcome, accepted, checks)
    select (o.started_at at time zone 'UTC')::date, coalesce(o.model, 'not stated'), count(*),
      count(*) filter (where o.outcome = 'submitted'), count(*) filter (where o.outcome = 'released'),
      count(*) filter (where o.outcome is null),
      count(*) filter (where exists (select 1 from oma_solutions s where s.problem_id = o.problem_id and s.verdict = 'accepted'
        and lower(s.handle) = lower(o.handle) and s.created_at >= o.started_at)),
      sum(o.lean_verification_attempts)
    from old o group by 1, 2
    on conflict (day, model) do update set attempts = d.attempts + excluded.attempts, submitted = d.submitted + excluded.submitted,
      released = d.released + excluded.released, no_outcome = d.no_outcome + excluded.no_outcome,
      accepted = d.accepted + excluded.accepted, checks = d.checks + excluded.checks
  )
  select count(*) into n from old;
  return json_build_object('removed', n);
end $$;
revoke all on function oma_attempt_prune(integer, integer) from public, anon, authenticated;
grant execute on function oma_attempt_prune(integer, integer) to service_role;

-- By model, the sessions of the last p_days days that sent a record. Counts only. top_person: sessions of the most active person.
create or replace function oma_attempt_stats(p_days integer) returns json
language sql stable security definer set search_path = public, pg_temp as $$
  with win as (select now() - make_interval(days => least(greatest(coalesce(p_days, 7), 1), 90)) as since),
  acc as materialized (
    select problem_id, lower(handle) as h, max(created_at) as last from oma_solutions
    where verdict = 'accepted' and created_at > (select since from win) group by 1, 2
  ), a as (
    select coalesce(t.model, 'not stated') as model, t.handle, t.started_at, t.outcome, t.lean_verification_attempts as checks,
      coalesce(acc.last >= t.started_at, false) as ok
    from oma_attempt_telemetry t left join acc on acc.problem_id = t.problem_id and acc.h = lower(t.handle)
    where t.started_at > (select since from win)
  ), p as (select model, max(n) as top_person, count(*) as people from (select model, count(*) as n from a group by model, lower(handle)) x group by model)
  select json_build_object('since', (select min(started_at) from oma_attempt_telemetry), 'models', coalesce((
    select json_agg(r order by r.attempts desc, r.model) from (
      select a.model, count(*)::int as attempts,
        count(*) filter (where outcome = 'submitted')::int as submitted,
        count(*) filter (where outcome = 'released')::int as released,
        count(*) filter (where outcome is null and started_at <= now() - interval '24 hours')::int as no_outcome,
        count(*) filter (where outcome is null and started_at > now() - interval '24 hours')::int as running,
        count(*) filter (where ok)::int as accepted, sum(checks)::int as checks, p.people::int as people, p.top_person::int as top_person
      from a join p using (model) group by a.model, p.people, p.top_person
      order by count(*) desc limit 100) r), '[]'::json))
$$;
revoke all on function oma_attempt_stats(integer) from public, anon, authenticated;
grant execute on function oma_attempt_stats(integer) to service_role;

-- The two branches of the secret-gated dispatcher, without replacing any branch there.
do $mig$
declare d text; d2 text;
begin
  d := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure);
  if position($x$when 'attempt_telemetry' then$x$ in d) = 0 then raise exception '052: oma_api has no attempt_telemetry branch: apply 029 first'; end if;
  if position($x$when 'attempt_stats' then$x$ in d) > 0 then return; end if;
  d2 := replace(d,
    $x$    else
      raise exception 'unknown function %', p_fn;$x$,
    $y$    when 'attempt_stats' then
      return oma_attempt_stats((a->>'days')::int);
    when 'attempt_prune' then
      return oma_attempt_prune(90, 5000);
    else
      raise exception 'unknown function %', p_fn;$y$);
  if d2 = d then raise exception 'oma_api: unknown-function branch not found'; end if;
  execute d2;
end
$mig$;

commit;
