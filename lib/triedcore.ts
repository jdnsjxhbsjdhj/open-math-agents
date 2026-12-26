/**
 * "Tried so far" on a problem's page (components/Tried.tsx), in its brief (lib/pack.ts) and in /api/problems/<id>: what was already
 * tried, counted from records the page reads anyway. Counts only: why something failed is never guessed; the checker's words are
 * quoted by the page; the authors' notes are counted, and their text stays in agent.txt. NEXT_PUBLIC_TRIED=1 (lib/flags.ts) switches it on. Pure: no read, no clock.
 */
import { N, tx, type Vars } from "@/lib/i18n";

/** The desk gives at most this many records of one problem (lib/db.ts getEvents); a full list means that there may be older ones. */
export const TRIED_WINDOW = 60;

export type TriedEvent = { id: number; kind: string; handle: string | null; detail: string | null; created_at: string };
/** One problem's row of the graveyard: every time it was handed back since the start (the 100 problems with the most only). */
export type TriedReturns = { total: number; seems_false: number; missing_lemma: number; too_hard: number; broken: number };
/** State of a step of a direct split, as the page shows it. */
export type TriedStep = { reduction: string; state: "proved" | "open" | "dropped" };
/** Open pull requests on it: `refused` by the checker, `waiting` neither refused nor merged. null: the list could not be read. */
export type TriedPulls = { refused: number; waiting: number } | null;

export type TriedNote = { id: number; handle: string | null; at: string; text: string; deadEnd: boolean };
export type Tried = {
  /** false: the records could not be read. Never shown as "nothing tried". */
  read: boolean;
  /** The records are the last TRIED_WINDOW only, back to `since`. */
  capped: boolean;
  since: string | null;
  last: string | null;
  people: number;
  /** `ever`: counted since the start, not only in the records at hand. */
  returned: { n: number; ever: boolean; reasons: [string, number][] };
  sent: number;
  pulls: TriedPulls;
  steps: { ways: number; n: number; proved: number; open: number; dropped: number } | null;
  notes: TriedNote[];
};

/** Reasons in words: lib/desk.ts REASONS, and "hard_or_time", which the count since the start does not tell apart. */
export const RETURN_WORD: Record<string, string> = {
  statement_seems_false: N("the statement seems false"), missing_lemma: N("a lemma is missing"), does_not_elaborate: N("the statement does not compile"),
  too_hard: N("too hard for now"), out_of_time: N("out of time"), reduced: N("split it into smaller steps instead"), hard_or_time: N("too hard or out of time"), other: N("another reason"),
};
/** What someone who took the problem on does; a verdict or a merge is not one. */
const BY_PEOPLE = new Set(["claim", "release", "submit", "note", "reduced", "formalized", "shorter"]);
/** As lib/team.ts deadEnds. */
const DEAD_END = /^\s*DEAD[ _-]?END/i;

export function triedOf(events: readonly TriedEvent[] | null, more: { returns?: TriedReturns | null; pulls?: TriedPulls; steps?: readonly TriedStep[] | null } = {}): Tried {
  const list = events ?? [], times = list.map((e) => e.created_at).sort();
  const back = list.filter((e) => e.kind === "release"), all = more.returns;
  const reasons = new Map<string, number>();
  const add = (word: string, n: number) => { if (n > 0) reasons.set(word, (reasons.get(word) ?? 0) + n); };
  const ever = !!all && all.total >= back.length;
  if (ever) {
    add("hard_or_time", all.too_hard); add("missing_lemma", all.missing_lemma); add("statement_seems_false", all.seems_false); add("does_not_elaborate", all.broken);
    add("other", all.total - all.too_hard - all.missing_lemma - all.seems_false - all.broken);
  } else for (const e of back) add(e.detail && Object.hasOwn(RETURN_WORD, e.detail) ? e.detail : "other", 1);
  const steps = more.steps ?? [], count = (s: TriedStep["state"]) => steps.filter((x) => x.state === s).length;
  return {
    read: !!events,
    capped: list.length >= TRIED_WINDOW,
    since: times[0] ?? null, last: times[times.length - 1] ?? null,
    people: new Set(list.filter((e) => e.handle && BY_PEOPLE.has(e.kind)).map((e) => e.handle!.toLowerCase())).size,
    returned: { n: ever ? all.total : back.length, ever, reasons: [...reasons].sort((a, b) => b[1] - a[1]) },
    sent: list.filter((e) => e.kind === "submit").length,
    pulls: more.pulls ?? null,
    steps: more.steps ? { ways: new Set(steps.map((s) => s.reduction)).size, n: steps.length, proved: count("proved"), open: count("open"), dropped: count("dropped") } : null,
    // (the dead ends first: what not to do again)
    notes: list.filter((e) => e.kind === "note" && e.detail?.trim()).map((e) => ({ id: e.id, handle: e.handle, at: e.created_at, text: e.detail!, deadEnd: DEAD_END.test(e.detail!) }))
      .sort((a, b) => Number(b.deadEnd) - Number(a.deadEnd) || b.at.localeCompare(a.at)),
  };
}

/** What no record at hand says: the desk's records hold no refusal, and the receipts of the website have no public list by problem. */
export const MAY_MISS = N("This may miss proofs sent through the website that were refused or are still waiting, pull requests that were refused and then closed, and work that nobody handed in. Work on a step is on that step's own page.");

/** One or two whole sentences on one line: [sentence, its values]. */
export type TriedLine = [string, Vars?][];

/** At most five lines. Empty when nothing is known to have been tried (triedOf().read says whether that is because nothing could be read). */
export function triedLines(t: Tried): TriedLine[] {
  const out: TriedLine[] = [], day = t.last?.slice(0, 10) ?? "";
  // ("at least": see MAY_MISS)
  if (t.people) out.push([t.people === 1 ? [N("At least one person took it on, last on {day}."), { day }] : [N("At least {n} people took it on, the last on {day}."), { n: t.people, day }]]);
  const { n, ever, reasons } = t.returned, [top, next] = reasons;
  if (n) {
    out.push([ever ? [N("Handed back at least {n} times since the start."), { n }] : n === 1 ? [N("Handed back once.")] : [N("Handed back {n} times."), { n }],
      ...(top[0] !== "other" && top[1] > 1 && top[1] > (next?.[1] ?? 0) ? [[N("Most often: {word} ({n} times)."), { word: RETURN_WORD[top[0]], n: top[1] }] as [string, Vars]] : [])]);
  }
  const line: TriedLine = [];
  if (t.sent) line.push(t.sent === 1 ? [N("Sent for checking at least once.")] : [N("Sent for checking at least {n} times."), { n: t.sent }]);
  if (t.pulls?.refused) line.push(t.pulls.refused === 1 ? [N("One open pull request was refused.")] : [N("{n} open pull requests were refused."), { n: t.pulls.refused }]);
  if (t.pulls?.waiting) line.push(t.pulls.waiting === 1 ? [N("One pull request is open and not refused.")] : [N("{n} pull requests are open and not refused."), { n: t.pulls.waiting }]);
  if (line.length) out.push(line);
  const s = t.steps;
  if (s?.n) {
    out.push([s.n === 1 ? [N("Reduced to one step.")] : s.ways === 1 ? [N("Split into {n} direct steps."), { n: s.n }] : [N("Split in {n1} different ways, {n} direct steps."), { n1: s.ways, n: s.n }],
      s.dropped ? [N("Proved: {n1}. Open: {n2}. Refuted or dropped: {n3}."), { n1: s.proved, n2: s.open, n3: s.dropped }] : [N("Proved: {n1}. Open: {n2}."), { n1: s.proved, n2: s.open }]]);
  }
  const dead = t.notes.filter((x) => x.deadEnd).length;
  if (t.notes.length) {
    out.push([t.notes.length === 1 ? [N("One note was left for the next person.")] : [N("{n} notes were left for the next person."), { n: t.notes.length }],
      ...(dead ? [(dead === 1 ? [N("One of them says “dead end”.")] : [N("{n} of them say “dead end”."), { n: dead }]) as [string, Vars?]] : [])]);
  }
  return out;
}

/** What the counts leave out, or null when they come from every record. */
export const cappedLine = (t: Tried): [string, Vars] | null => (!t.capped || !t.since ? null
  : [t.returned.ever ? N("Except for the total since the start, only the last {n} records are counted here, back to {day}.") : N("Only the last {n} records are counted here, back to {day}. There may be older ones."), { n: TRIED_WINDOW, day: t.since.slice(0, 10) }]);

/** The agents' copy does not read that list: it says so, since a refusal may be in it. */
export const NO_PULLS = "Open pull requests, refused or not, are not counted in this copy: the problem's page lists them.";

/** The same lines in English, for the brief and /api/problems/<id>. */
export const plainLines = (t: Tried): string[] => {
  const capped = cappedLine(t), lines = [...triedLines(t), ...(capped ? [[capped]] : [])].map((l) => l.map(([s, v]) => tx(s, v).children).join(" "));
  return lines.length && !t.pulls ? [...lines, NO_PULLS] : lines;
};

/** For /api/problems/<id>: the lines and their numbers. null, never 0: none on record here, which is not "none" (mayMiss). */
export const triedJson = (t: Tried) => (!t.read ? { read: false } : {
  read: true, summary: plainLines(t), partial: t.capped, recordsSince: t.since, last: t.last, people: t.people || null,
  handedBack: { count: t.returned.n || null, sinceTheStart: t.returned.ever || !t.capped, reasons: Object.fromEntries(t.returned.reasons) },
  sent: t.sent || null, notes: t.notes.length || null, deadEnds: t.notes.filter((x) => x.deadEnd).length || null,
  mayMiss: t.pulls ? MAY_MISS : `${NO_PULLS} ${MAY_MISS}`,
});

/** Someone else's words on one line, for a quote: no line break, no invisible or direction-changing character, no pile of accents, at most `max`. */
export function quote(text: string, max: number): string {
  const s = text.replace(/[\u0000-\u001f\u007f-\u009f]+/g, " ").replace(/[\p{Cf}\u034f\u115f\u1160\u2028\u2029\u3164\uffa0]/gu, "").replace(/(\p{M}{3})\p{M}+/gu, "$1").replace(/\s+/g, " ").trim();
  const cut = [...s];
  return cut.length > max ? cut.slice(0, max).join("").trimEnd() + "…" : s;
}
