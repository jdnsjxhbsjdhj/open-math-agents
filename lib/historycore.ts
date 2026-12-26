/**
 * "History and progress" on a problem's page (NEXT_PUBLIC_HISTORY=1): the dated changes of its statement, and the share of its split that is
 * proved. The dates come from data/history.json (scripts/history.mjs), cut into small static files (lib/historyfile.ts). Pure: no read, no
 * clock. A date is never guessed, and "no change" is said only of days that were compared.
 */
import { SOURCES, type HistoryShard } from "@/lib/historyfile";
import { N } from "@/lib/i18n";

export type HistoryKind = "added" | "lean-changed" | "text-changed" | "confirmed" | "known" | "flagged" | "community-flagged" | "community-checked";
type Vars = Record<string, string | number>;
/** `text`: a sentence for tx(text, vars). `source`: what `url` is. */
export type HistoryChange = { at: string; kind: HistoryKind; text: string; vars?: Vars; url: string | null; source: "commit" | "pull" | "issue" | "file" | null };
/** `read` false: the dates could not be read, or are not known for this problem; never "no change". `note` says up to when it was looked at, `how` in which way. */
export type History = { read: boolean; upTo: string | null; changes: HistoryChange[]; more: number; note: [string, Vars?]; how?: [string, Vars?] };

const DAY = /^\d{4}-\d\d-\d\d$/, MAX = 40;
const isDay = (d: unknown): d is string => typeof d === "string" && DAY.test(d) && !Number.isNaN(Date.parse(d));
const isShard = (s: unknown): s is HistoryShard => {
  const x = s as HistoryShard | null;
  return !!x && x.v === 1 && isDay(x.from) && isDay(x.upTo) && !!x.e && typeof x.e === "object" && !!x.red && typeof x.red === "object";
};
const dayOf = (from: string, n: unknown): string | null => (Number.isSafeInteger(n) && (n as number) >= 0 && (n as number) < 36_500 ? new Date(Date.parse(from) + (n as number) * 86_400_000).toISOString().slice(0, 10) : null);
/** The commits of one file on GitHub: every version with its date, author and difference. */
const commits = (repo: string, file: string) => `${repo}/commits/main/${file.split("/").map(encodeURIComponent).join("/")}`;

const CHANGED: Record<string, [HistoryKind, string]> = {
  L: ["lean-changed", N("The Lean statement was changed.")], c: ["lean-changed", N("Only the comments in the file of the Lean statement were changed.")],
  x: ["lean-changed", N("The Lean statement was taken out.")], y: ["lean-changed", N("The Lean statement was put back.")],
  t: ["text-changed", N("The title was changed.")], s: ["text-changed", N("The text of the problem was changed.")], b: ["text-changed", N("The title and the text of the problem were changed.")],
};
const RED: Record<string, string> = { L: N("The Lean file of the reduction that this step comes from was changed."), c: N("Only the comments in the Lean file of the reduction that this step comes from were changed.") };
const UNREAD = N("The dates of the changes cannot be read just now. Please try again in a few minutes.");
const NOT_IN = N("There is no dated record for this one: the changes were last collected on {day}.");
const NONE = N("Compared up to {day}: no change.");
const SOME = N("Compared up to {day}: every change found is listed.");
const LATER = N("Compared up to {day}. Something newer is not dated here yet.");
const STEP_LATER = N("The changes were last collected on {day}, before this step was added.");
// (how it was compared, behind "Details"; the Lean statement is named only when the problem has one)
const HOW = N("The title, the text and the Lean statement were compared day by day from {day1} to {day2}. Two changes on one day count as one.");
const HOW_NO_LEAN = N("The title and the text were compared day by day from {day1} to {day2}. Two changes on one day count as one. The problem has no Lean statement in this record.");
const HOW_STEP = N("The Lean file of the reduction was compared day by day up to {day}. Two changes on one day count as one.");

export type Verdicts = {
  maintainers?: { state: "confirmed" | "known" | "flagged"; date?: string; pr?: number } | null;
  community?: { state: "known" | "flagged" | "checked"; date?: string; issue?: number } | null;
};
const VERDICT = {
  confirmed: N("The maintainers confirmed that the Lean statement says what the problem says."),
  known: N("The maintainers found the result already settled elsewhere."),
  flagged: N("The maintainers flagged the statement: new proofs wait."),
};
const COMMUNITY = {
  known: N("A community review found the result already settled elsewhere."),
  flagged: N("A community review flagged the Lean statement."),
  checked: N("A community review found the Lean statement faithful and the result new."),
};
/** The reviews that carry a date (they come with the site itself, whatever the dates file says). */
export function verdictChanges(v: Verdicts, repo: string): HistoryChange[] {
  const out: HistoryChange[] = [], num = (x: unknown): x is number => Number.isSafeInteger(x) && (x as number) > 0;
  const m = v.maintainers, c = v.community;
  if (m && isDay(m.date)) out.push({ at: m.date, kind: m.state, text: VERDICT[m.state], ...(num(m.pr) ? { url: `${repo}/pull/${m.pr}`, source: "pull" } : { url: commits(repo, "content/open_review.json"), source: "file" }) });
  if (c && isDay(c.date)) out.push({ at: c.date, kind: c.state === "checked" ? "community-checked" : c.state === "known" ? "known" : "community-flagged", text: COMMUNITY[c.state],
    ...(num(c.issue) ? { url: `${repo}/issues/${c.issue}`, source: "issue" } : { url: commits(repo, "content/community_review.json"), source: "file" }) });
  return out;
}

/** The order of two things of one day: what was added comes before what was changed or judged. */
const RANK: Record<HistoryKind, number> = { added: 0, "text-changed": 1, "lean-changed": 1, "community-checked": 2, "community-flagged": 2, flagged: 3, known: 3, confirmed: 3 };
function pack(read: boolean, upTo: string | null, list: HistoryChange[], note: History["note"], how?: History["how"]): History {
  const all = list.map((c, i) => ({ c, i })).sort((a, b) => b.c.at.localeCompare(a.c.at) || RANK[b.c.kind] - RANK[a.c.kind] || b.i - a.i).map((x) => x.c);
  return { read, upTo: read ? upTo : null, changes: all.slice(0, MAX), more: Math.max(0, all.length - MAX), note, ...(how ? { how } : {}) };
}

/** What the page shows of a problem. `shard`: the small file as it was read (anything: checked here), null when it could not be. */
export function historyFrom(shard: unknown, id: string, verdicts: Verdicts, repo: string): History {
  const reviews = verdictChanges(verdicts, repo);
  if (!isShard(shard)) return pack(false, null, reviews, [UNREAD]);
  const e = Object.hasOwn(shard.e, id) ? shard.e[id] : null, { from, upTo } = shard;
  if (!e) return pack(false, null, reviews, [NOT_IN, { day: upTo }]);
  const list: HistoryChange[] = [], lean = `statements/${id}.lean`;
  const src = typeof e.f === "number" ? SOURCES[e.f] : undefined, text = src && (src.endsWith("/") ? `${src}${id}.json` : src);
  const a = dayOf(from, e.a), s = dayOf(from, e.s);
  if (a) list.push({ at: a, kind: "added", text: e.a === 0 ? N("Already in the catalogue on the first day compared.") : N("Added to the catalogue."), url: text ? commits(repo, text) : null, source: text ? "file" : null });
  if (s) list.push({ at: s, kind: "added", text: N("The Lean statement was added."), url: commits(repo, lean), source: "file" });
  for (const [n, file] of e.r ?? []) { const at = dayOf(from, n); if (at) list.push({ at, kind: "text-changed", text: N("The text was rewritten from the linked source, to be clearer."), url: commits(repo, `content/rewrites/${file}`), source: "file" }); }
  for (const [n, k] of e.c ?? []) {
    const at = dayOf(from, n), w = Object.hasOwn(CHANGED, k) ? CHANGED[k] : null;
    // (the Lean of a problem of formal-conjectures is in the catalogue's file, not in a file of its own)
    const file = w?.[0] === "lean-changed" && e.s !== undefined ? lean : text;
    if (at && w) list.push({ at, kind: w[0], text: w[1], url: file ? commits(repo, file) : null, source: file ? "file" : null });
  }
  const changed = list.some((c) => c.kind !== "added");
  // (the catalogue's first file holds the Lean of all its problems; the others have a file of their own, or none)
  const hasLean = e.s !== undefined || e.f === 0 || list.some((c) => c.kind === "lean-changed");
  return pack(true, upTo, [...list, ...reviews], [e.n ? LATER : changed ? SOME : NONE, { day: upTo }], [hasLean ? HOW : HOW_NO_LEAN, { day1: from, day2: upTo }]);
}

/** The same for a step: its date and pull request are the page's own; the file says whether its reduction was changed since. */
export function stepHistoryFrom(shard: unknown, reduction: string, step: { created_at: string; reduction_pr: string } | null, verdicts: Verdicts, repo: string): History {
  const list = verdictChanges(verdicts, repo), at = step?.created_at?.slice(0, 10);
  const pr = step && step.reduction_pr.startsWith(`${repo}/pull/`) ? step.reduction_pr : null;
  if (isDay(at)) list.push({ at, kind: "added", text: N("The step was added with its reduction."), url: pr ?? commits(repo, `reductions/${reduction}.lean`), source: pr ? "pull" : "file" });
  if (!isShard(shard)) return pack(false, null, list, [UNREAD]);
  const { from, upTo } = shard;
  if (!isDay(at) || at > upTo) return pack(false, null, list, [isDay(at) ? STEP_LATER : NOT_IN, { day: upTo }]);
  const seen = (Object.hasOwn(shard.red, reduction) ? shard.red[reduction] : []).flatMap(([n, k]): HistoryChange[] => {
    const d = dayOf(from, n);
    return d && Object.hasOwn(RED, k) ? [{ at: d, kind: "lean-changed", text: RED[k], url: commits(repo, `reductions/${reduction}.lean`), source: "file" }] : [];
  });
  return pack(true, upTo, [...list, ...seen], [seen.length ? SOME : NONE, { day: upTo }], [HOW_STEP, { day: upTo }]);
}

export type ProgressStep = { reduction: string; state: "proved" | "open" | "dropped" };
export type Progress = { proved: number; total: number; percent: number | null; complete: boolean; reduction: string; ways: number; note: [string, Vars?] };
const MEASURES = N("Counts steps, not their difficulty.");
const FURTHEST = N("The furthest of {n} splits. Counts steps, not their difficulty.");
const COMPLETE = N("Every step is proved. The final check is still to come.");

/** The share of steps proved in one split: the direct steps only, in the split with the largest share among those with no refuted or
 * dropped step (the first one when equal). Null: solved, no split, or none still standing. Never 100: a full split says so in words. */
export function progressOf(steps: readonly ProgressStep[] | null, solved: boolean): Progress | null {
  if (solved || !steps?.length) return null;
  const ways = new Map<string, { proved: number; total: number; dropped: boolean }>();
  for (const s of steps) {
    const w = ways.get(s.reduction) ?? { proved: 0, total: 0, dropped: false };
    w.total++; if (s.state === "proved") w.proved++; if (s.state === "dropped") w.dropped = true;
    ways.set(s.reduction, w);
  }
  const alive = [...ways].filter(([, w]) => !w.dropped);
  if (!alive.length) return null;
  const [reduction, { proved, total }] = alive.reduce((a, b) => (b[1].proved * a[1].total > a[1].proved * b[1].total ? b : a)), complete = proved === total;
  return { proved, total, complete, percent: complete ? null : Math.floor((100 * proved) / total), reduction, ways: alive.length,
    note: complete ? [COMPLETE] : alive.length > 1 ? [FURTHEST, { n: alive.length }] : [MEASURES] };
}
