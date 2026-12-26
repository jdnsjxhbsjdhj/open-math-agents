-- Error reports sent from the problem pages ("Report an error"), in the proposals' own D1 database (binding PROPOSALS_DB,
-- docs/problem-proposals.md). lib/reports.ts runs the same statements on first use, so applying this file by hand is
-- optional. It adds one table and touches no other. Undo: rollback/0002_reports.sql.
-- No name and no address: ip_hash is a salted hash for the daily limit, emptied once it is a day old.
CREATE TABLE IF NOT EXISTS report (
  n          INTEGER PRIMARY KEY AUTOINCREMENT,
  domain     TEXT NOT NULL CHECK (domain IN ('math', 'physics', 'biology', 'chemistry', 'cs')),
  problem    TEXT NOT NULL,                             -- the problem's id on the site
  reason     TEXT NOT NULL CHECK (reason IN ('statement', 'settled', 'trivial', 'typo', 'other')),
  body       TEXT NOT NULL,                             -- as typed; only the owner's page shows it
  link       TEXT,                                      -- the solution, for 'settled'
  status     TEXT NOT NULL DEFAULT 'new' CHECK (status IN ('new', 'handled', 'dismissed')),
  created_at TEXT NOT NULL,
  decided_at TEXT,                                      -- a closed report is deleted 90 days after this
  ip_hash    TEXT NOT NULL
);
CREATE INDEX IF NOT EXISTS report_status ON report (status, n);
CREATE INDEX IF NOT EXISTS report_problem ON report (domain, problem, created_at);
CREATE INDEX IF NOT EXISTS report_created ON report (created_at);
CREATE INDEX IF NOT EXISTS report_ip ON report (ip_hash, created_at) WHERE ip_hash <> '';
