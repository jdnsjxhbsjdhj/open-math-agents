import "server-only";
import { env } from "cloudflare:workers";
import { mailSettings, runWaitingMail } from "@/lib/accountmail";
import { LATE_DAYS, LATE_FILES_SQL, lateBefore, lateFile, latePrs, reductionFor, withMain, type Late, type LateRow, type ListedPr } from "@/lib/latecore";

/**
 * "Your files have been waiting for a long time": what each person looked at has waiting, for the emails of lib/mailcore.ts runWaiting (docs/account-mail.md).
 * Started by the merger's own post of the open pull requests (app/api/pending/route.ts, every 15 minutes), after its answer and outside the
 * minute's cron, whose memory is nearly used up: the list is already read there. A run costs one database call when nobody is due or no message may
 * leave; else one or two questions to D1 for everybody together, one call for those with nothing waiting, and three calls a message.
 *
 * Off unless MAIL_WAITING is "1", with MAIL_ENABLED and MAIL_ACCEPTED: then nothing is read, asked or sent.
 */
type D1 = { prepare(sql: string): { bind(...v: unknown[]): { all<T>(): Promise<{ results: T[] }> } } };

/** (as lib/work.ts ON_MAIN_SQL and the last line of its FACTS_SQL: that file loads the whole catalogue) An empty path: the copy of main is whole and seen since ?2. */
export const ON_MAIN_SQL = `SELECT path FROM main_files WHERE path IN (SELECT value FROM json_each(?1)) AND load_gen = (SELECT load_gen FROM main_sync WHERE k = 1)
UNION ALL SELECT '' FROM main_sync WHERE k = 1 AND pending IS NULL AND commit_sha <> '' AND observed_at > ?2`;
const PATHS = 5_000;

export async function lateOf(db: D1, prs: readonly ListedPr[], handles: string[], now: number): Promise<Map<string, Late[]>> {
  const names = [...new Set(handles)], out = latePrs(prs, new Set(names), now);
  const { results } = await db.prepare(LATE_FILES_SQL).bind(JSON.stringify(names), lateBefore(now)).all<LateRow>();
  for (const r of results.sort((a, b) => a.seq - b.seq)) {
    const list = out.get(r.handle);
    if (list) list.push(lateFile(r)); else out.set(r.handle, [lateFile(r)]);
  }
  const paths = [...new Set([...out.values()].flat().flatMap((i) => [i.path, reductionFor(i.path) ?? i.path]))], onMain = new Set<string>();
  for (let i = 0; i < paths.length; i += PATHS) {
    for (const r of (await db.prepare(ON_MAIN_SQL).bind(JSON.stringify(paths.slice(i, i + PATHS)), new Date(now - 3600_000).toISOString()).all<{ path: string }>()).results) onMain.add(r.path);
  }
  for (const [h, items] of out) out.set(h, withMain(items, onMain, onMain.has("")));
  return out;
}

/** Never throws; never logs a name or an address. */
export async function runWaitMail(prs: readonly ListedPr[], now = Date.now()): Promise<void> {
  const db = (env as unknown as { SUBMISSIONS?: D1 }).SUBMISSIONS;
  if (!mailSettings().waiting || !db) return;
  try {
    const r = await runWaitingMail(LATE_DAYS, (handles) => lateOf(db, prs, handles, now));
    if (r.looked) console.log({ event: "mail_waiting_run", ...r });
  } catch {
    console.error({ event: "mail_error", at: "waiting_run" });
  }
}
