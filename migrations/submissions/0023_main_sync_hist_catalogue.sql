-- The submissions database (production: oma-submissions, binding SUBMISSIONS): main_sync_hist.catalogue, the tree ids of
-- content/proposals and content/physics/problems per published commit of main (tools/main_sync.py facts "catalogue";
-- lib/mainindex.ts MAIN_CATALOGUE_DIRS), read by the accept lane's admission (lib/acceptadmit.ts catalogue_changed /
-- catalogue_unknown). Rows from before: NULL (unknown: the admission defers).
--
-- A NO-OP, on purpose, like 0012, 0015, 0017 and 0018: deploy-cloudflare deploys the Worker without running SQL, and
-- lib/submitstore.ts init (HIST_COLUMNS) adds the column when missing ("duplicate column" ignored); D1 (SQLite) has no
-- ADD COLUMN IF NOT EXISTS, so an ALTER here would fail after the Worker added it. Applying this file, in any order, any
-- number of times, changes nothing and never fails. The statement below reads nothing and writes nothing.
SELECT 1 WHERE 0;
