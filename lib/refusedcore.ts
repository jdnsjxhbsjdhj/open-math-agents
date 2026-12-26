/**
 * What of somebody's was refused, and why in plain words: what the "your file was refused" emails (lib/refusedmail.ts, lib/mailcore.ts runRefused,
 * docs/account-mail.md) are about. No I/O: tests/refused.test.mjs.
 *
 * Two places say "refused", and both are only read here:
 *   - a pull request sent on GitHub: the merger's list of the open ones (app/api/pending/route.ts, every 15 minutes) has `st: "rejected"`, the reason and
 *     the commit it is about. A pull request that was closed is no longer on it: GitHub tells its author. A row without that commit is not told: the
 *     merger sends one while it has lost its reasons (tools/pending_states.py), and the same refusal would be told again once they are back.
 *   - a file sent through the site: its row of the queue is in state 'rejected' (sub_queue; one its author withdrew is left out).
 * The reason is the checker's or the merger's own message. It can quote the file, so it is never copied into a message: lib/refusal.ts picks the
 * site's own words for it, and here only words without anything taken from the message are kept, except whole numbers (a line, a size).
 */
import { helpHref, refusal } from "@/lib/refusal";
import type { RefusedItem } from "@/lib/mailcore";
import { pathOfPr, type ListedPr } from "@/lib/latecore";

const DAY_MS = 86_400_000;
/** Nothing refused longer ago than this is told, whenever the box was ticked. */
export const REFUSED_DAYS = 14;
const HEAD = /^[0-9a-f]{40}$/;

/** Refused only because the same thing is merged or queued already, which can be the author's own file sent twice (lib/submitstore.ts: "someone else's was
 * merged first, or the same file"; tools/site_batch.sh: "an earlier receipt has this file"). No message says "refused" about those: the file may be merged. */
export const NOT_TOLD: ReadonlySet<string> = new Set(["merged", "nothing-new", "sent-twice"]);

const PAGE = "Its page has the checker's message.";
/** The site's words for a reason. A sentence that needs a value which is not a whole number is left out, never filled. */
export function wordsOf(reason: string | null | undefined): Pick<RefusedItem, "why" | "title" | "say" | "next" | "fix" | "ours" | "help"> {
  const r = refusal(reason), vars = (r.vars ?? {}) as Record<string, unknown>;
  const fill = (s: string | undefined): string => {
    if (!s) return "";
    let ok = true;
    const out = s.replace(/\{(\w+)\}/g, (_, k: string) => { const v = String(vars[k] ?? ""); if (!/^\d{1,9}$/.test(v)) ok = false; return Number(v).toLocaleString("en-US"); });
    return ok ? out : "";
  };
  // (help: where the page "My proof was refused. What now?" has this reason; chosen from the key, never from the message)
  const flags = { ...(r.fix ? { fix: true } : {}), ...(r.ours ? { ours: true } : {}), help: helpHref(r.key) };
  // (not known here: lib/refusal.ts would show the message itself; a message does not)
  if (r.key === "other") return { why: r.key, title: "Another reason", say: "We have no plain words for this one yet.", next: PAGE, ...flags };
  return { why: r.key, title: r.title, say: fill(r.say), next: fill(r.next) || PAGE, ...flags };
}

/** A row of the merger's list, with the commit a refusal is about when the merger sends it. */
export type RefusedPr = ListedPr & { reasonHead?: string };
/** The open pull requests of these people (GitHub names in lower case) that the merger refused, lowest number first. The list has no date of the
 * refusal: the database tells them once for each commit (oma_mail_refused), and never those refused before the box was ticked. */
export function refusedPrs(prs: readonly RefusedPr[], handles: ReadonlySet<string>): Map<string, RefusedItem[]> {
  const out = new Map<string, RefusedItem[]>();
  for (const p of prs.filter((x) => x.st === "rejected" && Number.isSafeInteger(x.pr) && x.pr > 0 && typeof x.reasonHead === "string" && HEAD.test(x.reasonHead) && handles.has(x.by.toLowerCase())).sort((a, b) => a.pr - b.pr)) {
    const item: RefusedItem = { key: `pr:${p.pr}`, mark: p.reasonHead as string, path: pathOfPr(p), ...wordsOf(p.reason) };
    if (NOT_TOLD.has(item.why)) continue;
    const by = p.by.toLowerCase(), list = out.get(by);
    if (list) list.push(item); else out.set(by, [item]);
  }
  return out;
}

/** At most this many rows an answer, the newest first. */
export const REFUSED_ROWS = 4000;
/**
 * The files these people (?1, a JSON list) sent through the site since ?2 that were refused since ?3 and no later than ?4, by the submission index of
 * each name: never a scan of the queue. One its author withdrew is left out (lib/submitstore.ts WITHDRAWN_ROW). ?4 is now less the wait
 * (MAIL_REFUSED_WAIT): a row refused more recently is not read yet. It is read at a later look if it is still refused then; one checked again or put back
 * in the queue meanwhile is no longer in state 'rejected' and is never told.
 */
export const REFUSED_FILES_SQL = `SELECT lower(s.handle) AS handle, q.seq AS seq, substr(q.reason, 1, 300) AS reason, q.updated_at AS at, r.path AS path
  FROM json_each(?1) h CROSS JOIN sub_submissions s ON s.handle = h.value COLLATE NOCASE AND s.received_at >= ?2
  CROSS JOIN sub_queue q INDEXED BY sub_queue_submission ON q.submission = s.id CROSS JOIN sub_receipts r ON r.seq = q.seq
  WHERE q.state = 'rejected' AND q.updated_at >= ?3 AND q.updated_at <= ?4 AND NOT (COALESCE(q.reason, '') >= 'withdrawn by its author' AND COALESCE(q.reason, '') < 'withdrawn by its authos')
  ORDER BY q.updated_at DESC, q.seq DESC LIMIT ${REFUSED_ROWS}`;
export type RefusedRow = { handle: string; seq: number; reason: string | null; at: string; path: string };
/**
 * Whose files an answer of REFUSED_FILES_SQL may not hold whole (GitHub names in lower case). The query stops at REFUSED_ROWS rows, the newest first, for
 * all the names together. A full answer can lack rows refused at or before the time of its last one: everybody whose own `since` is not later than that
 * row is named, the others have all of theirs. Fewer rows than the limit: nobody. (A time that cannot be read names everybody: never "whole" by mistake.)
 */
export function refusedCut(rows: readonly RefusedRow[], people: readonly { handle: string; since: string }[], now: number): Set<string> {
  if (rows.length < REFUSED_ROWS) return new Set();
  const floor = now - REFUSED_DAYS * DAY_MS, last = Date.parse(rows[rows.length - 1].at);
  return new Set(people.filter((p) => !(Math.max(floor, Date.parse(p.since) || floor) > last)).map((p) => p.handle.toLowerCase()));
}
export const refusedFile = (r: RefusedRow): RefusedItem => ({ key: `r:${r.seq}`, mark: "", path: r.path, ...wordsOf(r.reason) });

/** What the queue is asked: files sent in the last 60 days (as the accepted emails), refused since the earliest `since` of these people. */
export function refusedBounds(people: readonly { since: string }[], now: number, waitMin = 0): { received: string; since: string; until: string } {
  const floor = now - REFUSED_DAYS * DAY_MS, times = people.map((p) => Date.parse(p.since)).filter((t) => Number.isFinite(t));
  return { received: new Date(now - 60 * DAY_MS).toISOString(), since: new Date(Math.max(floor, times.length ? Math.min(...times) : floor)).toISOString(), until: new Date(now - waitOf(waitMin)).toISOString() };
}
/** The wait in milliseconds: a whole number of minutes from 0 to a day, else none. */
const waitOf = (min: number) => (Number.isSafeInteger(min) && min > 0 ? Math.min(min, 1440) * 60_000 : 0);

/** Everything refused of each person: the pull requests, then the site's files refused since that person's own `since` and at least `waitMin` minutes
 * ago, newest first. (The merger's list has no time of a refusal: a pull request is not held back.) */
export function refusedOf(prs: readonly RefusedPr[], rows: readonly RefusedRow[], people: readonly { handle: string; since: string }[], now: number, waitMin = 0): Map<string, RefusedItem[]> {
  const until = now - waitOf(waitMin);
  const floor = now - REFUSED_DAYS * DAY_MS, since = new Map(people.map((p) => [p.handle.toLowerCase(), Math.max(floor, Date.parse(p.since) || floor)]));
  const out = refusedPrs(prs, new Set(since.keys()));
  for (const r of rows) {
    const from = since.get(r.handle), at = Date.parse(r.at);
    if (from === undefined || !Number.isSafeInteger(Number(r.seq)) || !(Number(r.seq) > 0) || !(at >= from) || !(at <= until)) continue;
    const item = refusedFile(r), list = out.get(r.handle);
    if (NOT_TOLD.has(item.why)) continue;
    if (list) list.push(item); else out.set(r.handle, [item]);
  }
  return out;
}
