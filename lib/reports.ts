import type { D1 } from "@/lib/proposals";
import { KEEP_CLOSED_DAYS, REPORTS_PER_ADDRESS, REPORTS_PER_PROBLEM, REPORTS_PER_SITE, type Reason, type ReportDomain, type ReportInput, type ReportStatus } from "@/lib/reports-core";

/**
 * Storage of the error reports (rules: lib/reports-core.ts): one table in the database of the proposals, PROPOSALS_DB
 * (lib/proposals.ts), created on first use (migrations/proposals/0002_reports.sql). Read only by the owner's page.
 * No name and no address are stored: ip_hash is a salted hash, for the daily limit only, and is emptied once it is a day
 * old; a closed report is deleted KEEP_CLOSED_DAYS after the decision. Both happen when a report arrives or the list is read.
 */
export const REPORT_SCHEMA = [
  `CREATE TABLE IF NOT EXISTS report (n INTEGER PRIMARY KEY AUTOINCREMENT, domain TEXT NOT NULL CHECK (domain IN ('math', 'physics', 'biology', 'chemistry', 'cs')), problem TEXT NOT NULL, reason TEXT NOT NULL CHECK (reason IN ('statement', 'settled', 'trivial', 'typo', 'other')), body TEXT NOT NULL, link TEXT, status TEXT NOT NULL DEFAULT 'new' CHECK (status IN ('new', 'handled', 'dismissed')), created_at TEXT NOT NULL, decided_at TEXT, ip_hash TEXT NOT NULL)`,
  `CREATE INDEX IF NOT EXISTS report_status ON report (status, n)`,
  `CREATE INDEX IF NOT EXISTS report_problem ON report (domain, problem, created_at)`,
  `CREATE INDEX IF NOT EXISTS report_created ON report (created_at)`,
  `CREATE INDEX IF NOT EXISTS report_ip ON report (ip_hash, created_at) WHERE ip_hash <> ''`,
];
let ready: Promise<void> | null = null;
function schema(db: D1): Promise<void> {
  const p = ready ?? db.batch(REPORT_SCHEMA.map((s) => db.prepare(s))).then(() => undefined, (e: unknown) => { ready = null; throw e; });
  ready = p;
  return p;
}

export type Report = {
  n: number; domain: ReportDomain; problem: string; reason: Reason; body: string; link: string | null;
  status: ReportStatus; created_at: string; decided_at: string | null; same: number;
};

const DAY = 24 * 3600 * 1000;
const forget = (db: D1, now: Date) => [
  db.prepare("UPDATE report SET ip_hash = '' WHERE ip_hash <> '' AND created_at <= ?").bind(new Date(now.getTime() - DAY).toISOString()),
  db.prepare("DELETE FROM report WHERE status IN ('handled', 'dismissed') AND decided_at < ?").bind(new Date(now.getTime() - KEEP_CLOSED_DAYS * DAY).toISOString()),
];

export type SaveResult = { ok: true } | { ok: false; error: "too_many_from_you" | "too_many_on_problem" | "too_many_today" };

/** Stores a checked report. The limits are part of the insert, so requests at the same moment cannot pass them; the same
 * report sent twice by the same sender in a day is kept once and answered as saved. */
export async function saveReport(db: D1, r: ReportInput, ipHash: string, now = new Date()): Promise<SaveResult> {
  await schema(db);
  const since = new Date(now.getTime() - DAY).toISOString();
  const twin = "ip_hash = ? AND created_at > ? AND domain = ? AND problem = ? AND reason = ? AND body = ? AND link IS ?";
  const twinArgs = [ipHash, since, r.domain, r.problem, r.reason, r.text, r.link];
  await db.batch(forget(db, now));
  const put = await db.prepare(
    `INSERT INTO report (domain, problem, reason, body, link, created_at, ip_hash) SELECT ?, ?, ?, ?, ?, ?, ?
     WHERE NOT EXISTS (SELECT 1 FROM report WHERE ${twin})
       AND (SELECT COUNT(*) FROM report WHERE ip_hash = ? AND created_at > ?) < ?
       AND (SELECT COUNT(*) FROM report WHERE domain = ? AND problem = ? AND created_at > ?) < ?
       AND (SELECT COUNT(*) FROM report WHERE created_at > ?) < ?`,
  ).bind(r.domain, r.problem, r.reason, r.text, r.link, now.toISOString(), ipHash, ...twinArgs,
    ipHash, since, REPORTS_PER_ADDRESS, r.domain, r.problem, since, REPORTS_PER_PROBLEM, since, REPORTS_PER_SITE).run();
  if ((put.meta.changes ?? 0) > 0) return { ok: true };
  const why = await db.prepare(
    `SELECT EXISTS (SELECT 1 FROM report WHERE ${twin}) AS twin, (SELECT COUNT(*) FROM report WHERE ip_hash = ? AND created_at > ?) AS mine,
       (SELECT COUNT(*) FROM report WHERE domain = ? AND problem = ? AND created_at > ?) AS here`,
  ).bind(...twinArgs, ipHash, since, r.domain, r.problem, since).first<{ twin: number; mine: number; here: number }>();
  if (why?.twin) return { ok: true };
  if ((why?.mine ?? 0) >= REPORTS_PER_ADDRESS) return { ok: false, error: "too_many_from_you" };
  return { ok: false, error: (why?.here ?? 0) >= REPORTS_PER_PROBLEM ? "too_many_on_problem" : "too_many_today" };
}

/** The owner's list: one status; the waiting ones oldest first, the closed ones newest first. `same`: waiting reports on
 * the same problem. Never the address hash. */
export async function listReports(db: D1, status: ReportStatus, now = new Date(), limit = 200): Promise<{ counts: Record<ReportStatus, number>; items: Report[] }> {
  await schema(db);
  await db.batch(forget(db, now));
  const [byStatus, rows] = await db.batch<Record<string, unknown>>([
    db.prepare("SELECT status, COUNT(*) AS c FROM report GROUP BY status"),
    db.prepare(
      `SELECT n, domain, problem, reason, body, link, status, created_at, decided_at,
         (SELECT COUNT(*) FROM report s WHERE s.domain = report.domain AND s.problem = report.problem AND s.status = 'new') AS same
       FROM report WHERE status = ? ORDER BY n ${status === "new" ? "ASC" : "DESC"} LIMIT ?`,
    ).bind(status, limit),
  ]);
  const counts: Record<ReportStatus, number> = { new: 0, handled: 0, dismissed: 0 };
  for (const x of byStatus.results) counts[x.status as ReportStatus] = Number(x.c);
  return { counts, items: rows.results as Report[] };
}

/** The owner's mark (or back to waiting). It touches this table only. False when there is no such report. */
export async function markReport(db: D1, n: number, status: ReportStatus, now = new Date()): Promise<boolean> {
  await schema(db);
  const r = await db.prepare("UPDATE report SET status = ?, decided_at = ? WHERE n = ?").bind(status, status === "new" ? null : now.toISOString(), n).run();
  return (r.meta.changes ?? 0) > 0;
}
