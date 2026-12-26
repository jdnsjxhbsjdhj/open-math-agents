-- Rollback of 052_attempt_records.sql and of the oma_api branch of 029: takes their three branches out of oma_api, drops their
-- functions and the daily totals, and empties the records. THE RECORDS ARE LOST. Setting OMA_SUPABASE_TELEMETRY to "0" is
-- enough in most cases and loses nothing: do that first in every case. The empty table of 029 stays, because dropping it
-- would lock oma_leases, which every claim uses. To put the records back: 029, then 052. Idempotent. Not applied.
begin;
set local lock_timeout = '3s';
do $u$ declare d text := pg_get_functiondef('public.oma_api(text,text,json)'::regprocedure); d2 text; begin
  d2 := replace(replace(d, $y$    when 'attempt_stats' then
      return oma_attempt_stats((a->>'days')::int);
    when 'attempt_prune' then
      return oma_attempt_prune(90, 5000);
$y$, ''), $y$    when 'attempt_telemetry' then
      return oma_attempt_telemetry_record((a->>'lease')::uuid, coalesce((a->>'lean_attempt_delta')::int, 0),
        (a->>'input_tokens')::bigint, (a->>'output_tokens')::bigint, a->>'model', a->>'failure_category',
        coalesce((a->>'finish')::boolean, false), a->>'outcome');
$y$, '');
  if position($x$when 'attempt_$x$ in d2) > 0 then raise exception 'attempt branches not found as written'; end if;
  if d2 <> d then execute d2; end if;
end $u$;
drop function if exists oma_attempt_stats(integer), oma_attempt_prune(integer, integer),
  oma_attempt_telemetry_record(uuid, integer, bigint, bigint, text, text, boolean, text);
drop table if exists oma_attempt_days;
do $$ begin if to_regclass('public.oma_attempt_telemetry') is not null then truncate oma_attempt_telemetry; end if; end $$;
commit;
