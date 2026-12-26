/**
 * Files that can still land: the distinct paths that open pull requests carry and that main does not have, shown next
 * to the counts of pull requests on /live/queue, /live/status and the owner's dashboard. Off unless LANDABLE_COUNT is
 * "1" (lib/opsstatus.ts reads the switch; the collector's cron asks here, a page view never does).
 *
 * Where the number comes from: nothing new is asked of GitHub. The PR ledger (pr_ledger_c9_rows, put by
 * tools/pr_ledger.py; docs/pr-ledger-put.md) holds one row per path of proofs/, statements/ and reductions/ that some
 * pull request holds, read from the file list of every open pull request, "[batch]" ones included. A row with a filing
 * that is not merged is a path an open pull request carries. Drafts and pull requests opened into another branch are
 * included: the ledger holds them like the others (docs/pr-ledger-put.md, "Holds") and no column tells them apart.
 * The site's index of main (main_files at main_sync.load_gen) says whether main has the path.
 *
 * When there is no number: the ledger is the accept's, and so is its gate (lib/acceptshadow.ts ledgerKnown, the very SQL
 * the accept runs: seeded by a complete sweep, no generation in flight, through_at at most 60 minutes old, the site's
 * main confirmed within 30 minutes). While that gate is closed (the ledger is being seeded again, the sender is off, the
 * index of main is loading) or a read fails, the answer is null and the pages show nothing. Never an estimate.
 *
 * What it is not: these files are not checked. Some will be refused (they do not compile, a shorter one lands first),
 * so the count is an upper bound of what will land. A proof that would replace a longer one on main is not counted
 * (main has the path). A path a merged pull request has just put on main is usually not counted either (its row is
 * merged), but not always: a merge beside another hold, or one found by the bootstrap look-back, is sent as a plain
 * filing (merged = 0, docs/pr-ledger-put.md, "Merged rows") and is counted until the index of main has the path, 30
 * minutes at most.
 *
 * Pure but for the database it is given: tests/landable.test.mjs runs it on SQLite. READ ONLY: two SELECTs, no DDL.
 */
import type { D1Like } from "@/lib/submitstore";
import { PR_LEDGER_MAIN_USABLE_MS, PR_LEDGER_MAX_LAG_MS, ledgerKnown } from "@/lib/acceptshadow";

/** proofs: paths under proofs/. other: under statements/ and reductions/. through: the ledger's through_at (ms), the
 *  latest moment the count vouches for. */
export type Landable = { proofs: number; other: number; through: number };

export const landableOn = (v: unknown) => String(v ?? "").trim() === "1";

const GATE = ledgerKnown("(SELECT through_at FROM pr_ledger_c9_head WHERE k = 1)", "?1", "?2", "?3");
/** The gate alone: point reads. Asked first, so that an unknown ledger (today's case while it is seeded) costs no scan.
 *  The same text as LEDGER_KNOWN_NOW_SQL (lib/ledgerstatus.ts); built here from the same function, since the count below
 *  needs the expression inside its own statement anyway. */
export const LANDABLE_GATE_SQL = `SELECT ${GATE} AS known`;
/**
 * The count, with the gate again in the SAME statement (one snapshot): a ledger invalidated between the two reads gives
 * known = 0 here and no number. One pass over the ledger's rows, and one lookup by primary key in main_files for each
 * row that an open pull request holds. An aggregate without GROUP BY: always exactly one row.
 */
export const LANDABLE_SQL = `SELECT ${GATE} AS known, (SELECT through_at FROM pr_ledger_c9_head WHERE k = 1) AS through_at,
  COUNT(*) AS files, COALESCE(SUM(r.path >= 'proofs/' AND r.path < 'proofs0'), 0) AS proofs
  FROM pr_ledger_c9_rows r
  WHERE r.filing_at IS NOT NULL AND r.merged = 0
    AND NOT EXISTS (SELECT 1 FROM main_files m WHERE m.path = r.path AND m.load_gen = (SELECT load_gen FROM main_sync WHERE k = 1))`;

const count = (v: unknown): number | null => (typeof v === "number" && Number.isSafeInteger(v) && v >= 0 ? v : null);

/** The count as of now, or null: the ledger is not known, a table is missing, a read failed, or the answer is off shape. */
export async function readLandable(db: D1Like | null | undefined, now: number): Promise<Landable | null> {
  if (!db) return null;
  try {
    const at = [new Date(now).toISOString(), new Date(now - PR_LEDGER_MAX_LAG_MS).toISOString(), new Date(now - PR_LEDGER_MAIN_USABLE_MS).toISOString()];
    const gate = await db.prepare(LANDABLE_GATE_SQL).bind(...at).first<{ known: unknown }>();
    if (Number(gate?.known) !== 1) return null;
    const r = await db.prepare(LANDABLE_SQL).bind(...at).first<{ known: unknown; through_at: unknown; files: unknown; proofs: unknown }>();
    const files = count(r?.files), proofs = count(r?.proofs), through = typeof r?.through_at === "string" ? Date.parse(r.through_at) : NaN;
    // (a put's through_at may be up to 5 minutes ahead of the site's clock, docs/pr-ledger-put.md 2.3: shown as now, never later)
    if (Number(r?.known) !== 1 || files === null || proofs === null || proofs > files || !Number.isFinite(through) || through > now + 5 * 60_000) return null;
    return { proofs, other: files - proofs, through: Math.min(through, now) };
  } catch { return null; }
}
