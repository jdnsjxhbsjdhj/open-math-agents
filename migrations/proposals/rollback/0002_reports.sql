-- Undo of 0002_reports.sql. It deletes every error report. Set NEXT_PUBLIC_REPORTS to "0" and deploy first: with the
-- switch on, lib/reports.ts creates the table again. The proposals are not touched.
DROP TABLE IF EXISTS report;
