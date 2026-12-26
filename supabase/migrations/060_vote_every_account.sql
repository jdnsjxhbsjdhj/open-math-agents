-- 060: every signed-in account counts in the votes for the next fields at once, also one less than a day old. Needs 054_field_votes.sql.
-- Replaces two functions of 054 and nothing else: no table, no row, no right is changed, and votes already saved count from now on.
-- Undo: run the definitions of oma_vote_state and oma_vote_totals of 054 again. Idempotent.
begin;
set local lock_timeout = '3s';

-- "young" stays in the answer, always false, for copies of the site that still read it.
create or replace function oma_vote_state(p_account uuid, p_known text[]) returns json
language sql stable security definer set search_path = public, pg_temp as $$
  select json_build_object(
    'votes', (select coalesce(json_agg(field order by created_at, field), '[]'::json) from oma_field_votes where account_id = p_account and field = any(p_known)),
    'young', false)
$$;

-- What everybody may see: votes by field, and how many people they come from. It also deletes the codes of the addresses of the days before.
create or replace function oma_vote_totals(p_known json) returns json
language sql volatile security definer set search_path = public, pg_temp as $$
  delete from oma_vote_places where day < (now() at time zone 'utc')::date;
  with counted as (select account_id, field from oma_field_votes where field = any(oma_vote_known(p_known)))
  select json_build_object(
    'votes', (select coalesce(json_object_agg(field, n), '{}'::json) from (select field, count(*) n from counted group by field) t),
    'voters', (select count(distinct account_id) from counted))
$$;

commit;
