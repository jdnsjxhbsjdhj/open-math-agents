/**
 * What somebody sent over 14 days ago that still waits, and in which state: what the "waiting for a long time" emails are about
 * (lib/waitmail.ts, docs/account-mail.md). Pure, no imports: tests/late.test.mjs.
 *
 * Usual, measured: of 910 pull requests merged up to 21 Dec 2026, nine in ten had been open under 10.4 days and 99 in 100 under 17.5; of the
 * site's files in 12 past queues, nine in ten were decided within about 18 days (lib/waitcore.ts siteRange). 14 days (owner's
 * choice, 24 Dec 2026) is past most waits, not past all that are usual for a file of the site: the message gives the number of days and does not
 * say "longer than usual". It is counted from the day a file was sent: no list says since when it is in its present state.
 */
export const LATE_DAYS = 14;
const DAY_MS = 86_400_000;
export const lateBefore = (now: number): string => new Date(now - LATE_DAYS * DAY_MS).toISOString();

/**
 * turn: in line, no result. review: a person has to read it. held: the statement of its problem is flagged. aside: the checking machine
 * gave up on it. needs: another file has to be on main first (refused for that, or waiting for it). earlier: somebody's earlier one is decided first. main: a file is on
 * main where this one would go. A refused one is not late: it was decided, and its author was told on the pull request.
 */
export type LateState = "turn" | "review" | "held" | "aside" | "needs" | "earlier" | "main";
/** key: "pr:<number>" or "r:<receipt number>". since: when it was sent. note: more about the state, in our own words only, never text of a file. */
export type Late = { key: string; path: string; since: string; state: LateState; note?: string };

/** A row of the merger's list (lib/submissions.ts PublishedPr). */
export type ListedPr = { pr: number; id: string; by: string; since: string; st?: string; reason?: string; f?: string; kind?: string };
/** Where its file goes, as lib/waitcore.ts pathOf has it. */
export function pathOfPr(p: ListedPr): string {
  if (p.f && /^(proofs|statements|reductions)\/[^/]+\.lean$/.test(p.f)) return p.f;
  const dir = p.kind === "statement" ? "statements" : p.kind === "reduction" || (!p.kind && /\.R\d+$/.test(p.id)) ? "reductions" : "proofs";
  return `${dir}/${p.id}.lean`;
}

/** Refused because the file it depends on was not there yet. */
const EARLY = /filed early|filed before its|unknown reduction target|needs its reduction merged first|prerequisite|has no Lean statement yet/i;

/**
 * The late open pull requests of these people (GitHub names in lower case), oldest first. One being checked or in line for its verdict is
 * left out: it is decided within the hour. So is a refused one, unless it was only sent before the file it needs. Two passes over the list, nothing kept of the rows of others.
 */
export function latePrs(prs: readonly ListedPr[], handles: ReadonlySet<string>, now: number): Map<string, Late[]> {
  const limit = lateBefore(now), mine = new Map<number, ListedPr>(), wanted = new Map<string, number>();
  for (const p of prs) {
    if (p.st === "verdict" || p.st === "checking" || !(Date.parse(p.since) <= Date.parse(limit)) || !handles.has(p.by.toLowerCase()) || (p.st === "rejected" && !EARLY.test(p.reason ?? ""))) continue;
    mine.set(p.pr, p);
    if (!p.st && (p.f || p.kind)) wanted.set(pathOfPr(p).toLowerCase(), Infinity); // (a bare title does not tell a proof from a statement)
  }
  if (wanted.size) for (const p of prs) {
    if (p.st === "rejected" || !(p.f || p.kind)) continue;
    const k = pathOfPr(p).toLowerCase(), first = wanted.get(k);
    if (first !== undefined && p.pr < first) wanted.set(k, p.pr);
  }
  const out = new Map<string, Late[]>();
  for (const p of [...mine.values()].sort((a, b) => a.pr - b.pr)) {
    const path = pathOfPr(p), first = wanted.get(path.toLowerCase()) ?? Infinity, by = p.by.toLowerCase();
    const base = { key: `pr:${p.pr}`, path, since: p.since };
    const late: Late = p.st === "review" ? { ...base, state: "review" }
      : p.st === "rejected" ? { ...base, state: "needs" }
      : first < p.pr ? { ...base, state: "earlier", note: `#${first}` } : { ...base, state: "turn" };
    const list = out.get(by);
    if (list) list.push(late); else out.set(by, [late]);
  }
  return out;
}

/** At most this many rows an answer: 41 people at once, the largest sender ever has sent about 11,000 files. */
export const LATE_FILES_ROWS = 10_000;
/**
 * The files these people (?1, a JSON list) sent through the site before ?2 that are not decided, by the submission index of each name: never a
 * scan of the queue. One being checked now (claimed) is left out.
 */
export const LATE_FILES_SQL = `SELECT lower(s.handle) AS handle, q.seq AS seq, q.state AS state, substr(q.reason, 1, 300) AS reason, s.received_at AS since, r.path AS path
  FROM json_each(?1) h CROSS JOIN sub_submissions s ON s.handle = h.value COLLATE NOCASE AND s.received_at <= ?2
  CROSS JOIN sub_queue q INDEXED BY sub_queue_submission ON q.submission = s.id CROSS JOIN sub_receipts r ON r.seq = q.seq
  WHERE q.state IN ('queued', 'quarantined') LIMIT ${LATE_FILES_ROWS}`;
export type LateRow = { handle: string; seq: number; state: string; reason: string | null; since: string; path: string };
/** (the reasons are the queue's own: lib/waitcore.ts saysFile) */
export function lateFile(r: LateRow): Late {
  const why = (r.reason ?? "").trim(), lane = why.replace(/^accept lane: /, "").replace(/^rejected: lint: a step /, "");
  const base = { key: `r:${r.seq}`, path: r.path, since: r.since };
  if (r.state === "quarantined") return { ...base, state: "aside" };
  if (/flagged in review/.test(why)) return { ...base, state: "held" };
  const first = /^an (?:earlier )?open (?:batch|pull request) from another author\b.*?#(\d{1,7})/.exec(why)?.[1];
  if (first) return { ...base, state: "earlier", note: `#${first}` };
  if (/^its |needs its reduction merged first/.test(lane)) return { ...base, state: "needs" };
  return { ...base, state: "turn" };
}

/** The reduction the proof of a step stands on (lib/waitcore.ts reductionOf). */
export const reductionFor = (path: string): string | null => /^proofs\/(.+\.R\d+)\.H\d+\.lean$/.exec(path)?.[1].replace(/^.*$/, "reductions/$&.lean") ?? null;
/**
 * Of these, those whose place on main is taken are told as that; those a person has to look at stay so. A step in line whose reduction is
 * not on main is not waiting for its turn. `sure`: the copy of main is whole and recent, so what it does not have is not there.
 */
export const withMain = (items: Late[], onMain: ReadonlySet<string>, sure = false): Late[] => items.map((i) => {
  if (i.state === "review" || i.state === "held") return i;
  if (onMain.has(i.path)) return { key: i.key, path: i.path, since: i.since, state: "main" };
  const needs = reductionFor(i.path);
  return sure && i.state === "turn" && needs && !onMain.has(needs) ? { ...i, state: "needs" } : i;
});
