/**
 * Work of one person that is waiting, counted apart from the points (components/WaitingLine.tsx; the Worker's
 * PROFILE_WAITING = "1"; without it nothing is counted, read or shown). These are counts of files and pull requests, never
 * points: nothing here is added to a score, a rank or a total, and some of this work will be refused. A count that goes
 * down is the normal end of a wait (merged, credited or refused), and the line says so.
 *
 *  - sent: no verdict yet. The person's open pull requests titled with a problem id that the merger's list has as sent,
 *    queued, being checked, or checked with the verdict not written yet (lib/submissions.ts openStates), plus the files they
 *    sent through the site that are queued or with a checking server (sub_queue queued, claimed).
 *  - landing: passed, waiting to be merged (the site's words for them: components/LiveView.tsx "Passed, waiting to be merged"). Open pull requests Lean accepted that wait for their merge (state "review").
 *  - owed, held: files of the site that are on main and whose credit is not recorded yet (sub_queue landed, credit owed) or
 *    is on hold until its due time (credit held: tools/site_batch.sh credit_one). Counted only with PROFILE_WAITING_CREDIT
 *    = "1" as well: no public page says today what became of a merged file's credit.
 * Never counted: rejected or withdrawn work, files set aside for a maintainer, credit withheld or refused, desk events
 * with no pull request on the list, and pull requests whose title is no problem id.
 * Pure: tests/profile-waiting.test.mjs runs it as it is.
 */
import { N } from "@/lib/i18n";

export const waitingOn = () => process.env.PROFILE_WAITING === "1";
/** Also the merged site files whose credit is on its way or on hold, on the public profile (see above). */
export const waitingCreditOn = () => waitingOn() && process.env.PROFILE_WAITING_CREDIT === "1";

export type Waiting = { sent: number; landing: number; owed: number; held: number };
/** One person's files in the site's queue: [sent, credit owed, credit held]. */
export type SiteWaiting = [number, number, number];
export const NONE: Waiting = { sent: 0, landing: 0, owed: 0, held: 0 };

const SENT = new Set(["sent", "queued", "checking", "verdict"]);
const count = (n: unknown) => (typeof n === "number" && Number.isSafeInteger(n) && n > 0 ? n : 0);

/**
 * The counts of one profile: its open pull requests, from the list the page already has (`items`: lib/submissions.ts
 * submissionsOf), and its site files (`site`: lib/waiting.ts; null or absent when they could not be read: they are then
 * left out, never guessed). Each pull request counts once, whatever the list repeats.
 */
export function waitingCounts(items: readonly { state: string; pr: number | null }[], site?: SiteWaiting | null): Waiting {
  const seen = new Set<number>();
  let sent = 0, landing = 0;
  for (const s of items) {
    if (s.pr == null || seen.has(s.pr)) continue;
    if (SENT.has(s.state)) sent++;
    else if (s.state === "review") landing++;
    else continue;
    seen.add(s.pr);
  }
  return { sent: sent + count(site?.[0]), landing, owed: count(site?.[1]), held: count(site?.[2]) };
}
export const waitingTotal = (w: Waiting | null | undefined) => (w ? count(w.sent) + count(w.landing) + count(w.owed) + count(w.held) : 0);

/** What the line says, in order: a sentence of the site's language files and its count. Nothing waiting: nothing. */
export const WAITING_TEXT = {
  sent: N("{n} sent, no verdict yet"), landing: N("{n} passed, waiting to be merged"),
  owed: N("{n} merged, credit on its way"), held: N("{n} merged, credit on hold"),
} as const satisfies Record<keyof Waiting, string>;
export function waitingParts(w: Waiting | null | undefined): { key: keyof Waiting; text: string; n: number }[] {
  if (!w) return [];
  return (Object.keys(WAITING_TEXT) as (keyof Waiting)[]).filter((k) => count(w[k]) > 0).map((key) => ({ key, text: WAITING_TEXT[key], n: w[key] }));
}

/**
 * The site's queue per person, one statement for everyone (lib/waiting.ts keeps the answer 10 minutes for the whole
 * network): each arm walks one range of the index sub_queue_state_credit (state, credit), sub_queue first (CROSS JOIN),
 * and looks each receipt up by its number. About two rows read per file waiting, whatever the number of profiles shown.
 * k: "s" sent, or the credit state ("owed", "held"). A receipt's name, path and state are public (GET /r/<number>).
 */
export const WAITING_SENT_SQL = `SELECT lower(r.handle) AS h, 's' AS k, COUNT(*) AS n FROM sub_queue q CROSS JOIN sub_receipts r ON r.seq = q.seq
  WHERE q.state IN ('queued', 'claimed') GROUP BY 1`;
export const WAITING_CREDIT_SQL = `${WAITING_SENT_SQL}
UNION ALL SELECT lower(r.handle), q.credit, COUNT(*) FROM sub_queue q CROSS JOIN sub_receipts r ON r.seq = q.seq
  WHERE q.state = 'landed' AND q.credit IN ('owed', 'held') GROUP BY 1, 2`;

const KINDS = ["s", "owed", "held"];
/** The statement's rows as one small table: lower-case name -> [sent, owed, held]. */
export function siteTable(rows: readonly { h: string | null; k: string | null; n: number }[]): Record<string, SiteWaiting> {
  const out: Record<string, SiteWaiting> = Object.create(null);
  for (const r of rows) {
    const i = KINDS.indexOf(String(r.k)), n = count(Number(r.n));
    if (i < 0 || !r.h || !n) continue;
    const h = String(r.h).toLowerCase(), row: number[] = (out[h] ??= [0, 0, 0]);
    row[i] += n;
  }
  return out;
}
