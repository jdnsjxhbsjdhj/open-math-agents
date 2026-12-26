import "server-only";
import { env } from "cloudflare:workers";
import { mailSettings, runRefusedMail } from "@/lib/accountmail";
import { REFUSED_ITEMS, type RefusedFound } from "@/lib/mailcore";
import { REFUSED_FILES_SQL, REFUSED_ROWS, refusedBounds, refusedCut, refusedOf, type RefusedPr, type RefusedRow } from "@/lib/refusedcore";

/**
 * "Your file was refused": what each person looked at has refused, for the emails of lib/mailcore.ts runRefused (docs/account-mail.md).
 * Started by the merger's own post of the open pull requests (app/api/pending/route.ts, every 15 minutes), after its answer and outside the minute's
 * cron, as the emails about a long wait: the list is already read there. A run costs one database call when nobody is due or no message may leave;
 * else one question to D1 for everybody together, one call for those with nothing refused, and three calls a message. Only when that answer is full
 * (REFUSED_ROWS rows): one more question for each person it may have cut short.
 * The queue, the verdicts and the credits are only read. A file of the queue is told only once it has stayed refused MAIL_REFUSED_WAIT minutes (60).
 *
 * Off unless MAIL_REFUSED is "1", with MAIL_ENABLED and MAIL_ACCEPTED: then nothing is read, asked or sent.
 */
type D1 = { prepare(sql: string): { bind(...v: unknown[]): { all<T>(): Promise<{ results: T[] }> } } };

/**
 * What is refused of these people now (GitHub names in lower case, each with the time nothing before which is told), and in `cut` those whose list could
 * not be read whole: a run leaves them alone (lib/mailcore.ts runRefused), since a part of a list is never handed over as all of it.
 * The query answers REFUSED_ROWS rows at most for everybody together, so one person's thousands of files could hide somebody else's. When the answer is
 * full, each person it may have cut short (refusedCut) is asked about alone, unless that person alone already has more rows in it than a run handles.
 * Only somebody whose own answer is full again, or who was not asked again, stays in `cut`.
 */
export async function refusedNow(db: D1, prs: readonly RefusedPr[], people: readonly { handle: string; since: string }[], now: number, waitMin = 0): Promise<RefusedFound> {
  const b = refusedBounds(people, now, waitMin);
  const ask = async (names: string[]) => (await db.prepare(REFUSED_FILES_SQL).bind(JSON.stringify(names), b.received, b.since, b.until).all<RefusedRow>()).results;
  let rows = await ask([...new Set(people.map((p) => p.handle.toLowerCase()))]);
  const cut = refusedCut(rows, people, now), held = (name: string) => rows.reduce((k, r) => k + (r.handle === name ? 1 : 0), 0);
  for (const name of [...cut].filter((x) => held(x) <= REFUSED_ITEMS)) {
    const own = await ask([name]);
    rows = rows.filter((r) => r.handle !== name).concat(own);
    if (own.length < REFUSED_ROWS) cut.delete(name);
  }
  const found: RefusedFound = refusedOf(prs, rows, people, now, waitMin);
  if (cut.size) found.cut = cut;
  return found;
}

/** Never throws; never logs a name, an address or a reason. */
export async function runRefusedNews(prs: readonly RefusedPr[], now = Date.now()): Promise<void> {
  const db = (env as unknown as { SUBMISSIONS?: D1 }).SUBMISSIONS;
  const cfg = mailSettings();
  if (!cfg.refused || !db) return;
  try {
    const r = await runRefusedMail((people) => refusedNow(db, prs, people, now, cfg.refusedWait));
    if (r.looked) console.log({ event: "mail_refused_run", ...r });
  } catch {
    console.error({ event: "mail_error", at: "refused_run" });
  }
}
