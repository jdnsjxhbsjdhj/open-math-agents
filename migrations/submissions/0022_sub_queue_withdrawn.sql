-- The submissions database (production: oma-submissions, binding SUBMISSIONS): one partial index for "Withdraw my proof"
-- (lib/withdrawcore.ts). A withdrawn file ends in state 'rejected' with a reason of its own; the public counts of the queue
-- (lib/submitstore.ts scanCounts) take those out of the refused ones by reading this index alone. Without it they are not
-- told apart in these counts, and nothing fails: best applied before the site with ACCOUNT_WITHDRAW "1" is online, harmless after
-- (a running copy of the Worker that missed it once asks again only when it restarts). Undo: tools/0022_sub_queue_withdrawn_rollback.sql.
-- Partial: only withdrawn rows are in it, so the lanes' writes do not maintain it. Not created by the Worker: building it reads
-- every row of sub_queue once (as 0021). Idempotent and additive only. Apply (owner, once, at a quiet time):
--   npx wrangler d1 execute oma-submissions --remote --file migrations/submissions/0022_sub_queue_withdrawn.sql
-- It belongs to the submissions database only: never run it against oma-catalog or lts-bio-desk.
CREATE INDEX IF NOT EXISTS sub_queue_withdrawn ON sub_queue (seq)
  WHERE state = 'rejected' AND reason >= 'withdrawn by its author' AND reason < 'withdrawn by its authos';
