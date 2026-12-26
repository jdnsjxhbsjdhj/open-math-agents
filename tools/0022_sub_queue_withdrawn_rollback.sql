-- Undo of migrations/submissions/0022_sub_queue_withdrawn.sql: the submissions database (production: oma-submissions, binding SUBMISSIONS).
-- NOT a migration (kept out of migrations/ so that no migration run applies it). Idempotent; no row changes. The site may stay
-- online and the button on: GET /api/queue then counts withdrawn files among the rejected ones again, and nothing fails.
--   npx wrangler d1 execute oma-submissions --remote --file tools/0022_sub_queue_withdrawn_rollback.sql
DROP INDEX IF EXISTS sub_queue_withdrawn;
