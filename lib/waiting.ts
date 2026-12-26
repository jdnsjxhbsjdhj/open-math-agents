import "server-only";
import { env } from "cloudflare:workers";
import { cachedJSON, inBackground } from "@/lib/edgecache";
import { siteTable, waitingCreditOn, waitingOn, WAITING_CREDIT_SQL, WAITING_SENT_SQL, type SiteWaiting } from "@/lib/waitingcore";

/**
 * The files each person has waiting in the site's queue, for the line "Waiting" of a profile (lib/waitingcore.ts). One
 * D1 statement for everybody, at most every 10 minutes for the whole network (as the queue's shape, lib/work.ts readLine):
 * a profile view reads the kept table and never the database for itself. A table past its 10 minutes is used for 30 more
 * while the next is made behind the page. GitHub is not asked.
 */
type Db = { prepare(sql: string): { all<T>(): Promise<{ results: T[] }> } };
type Row = { h: string | null; k: string | null; n: number };
const readTable = () => {
  const credit = waitingCreditOn();
  return cachedJSON<Record<string, SiteWaiting>>(credit ? "profile-waiting:credit-v1" : "profile-waiting:v1", 600, async () => {
    const d = (env as unknown as { SUBMISSIONS?: Db }).SUBMISSIONS;
    if (!d) throw new Error("no SUBMISSIONS binding");
    return siteTable((await d.prepare(credit ? WAITING_CREDIT_SQL : WAITING_SENT_SQL).all<Row>()).results);
  }, { staleFor: 1800, global: true });
};

/** How long a profile waits for the table at most; a slower read ends behind the page, for the next view. */
export const WAITING_MS = 1500;
/** After a failed read this isolate asks the database nothing for a minute, however many profiles are opened (as lib/work.ts rawPause). */
export const waitingPause = { until: 0 };
/** One person's site files waiting; null: switched off, or not read in time (they are then left out of the line). */
export async function siteWaiting(handle: string, ms = WAITING_MS): Promise<SiteWaiting | null> {
  if (!waitingOn() || Date.now() < waitingPause.until) return null;
  let timer: ReturnType<typeof setTimeout> | undefined;
  try {
    const p = readTable();
    // (a failure is not kept by the cache: without the pause every profile that is drawn would ask again; a slow read is no failure)
    inBackground(p.catch(() => { waitingPause.until = Date.now() + 60_000; }), "profile waiting");
    const table = await Promise.race([p, new Promise<null>((yes) => { timer = setTimeout(() => yes(null), ms); })]);
    if (!table) return null;
    const h = handle.toLowerCase();
    return Object.hasOwn(table, h) ? table[h] : [0, 0, 0];
  } catch {
    return null;
  } finally {
    clearTimeout(timer);
  }
}
