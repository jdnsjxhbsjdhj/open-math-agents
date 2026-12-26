/**
 * "What does not work" in the row "History and progress" of a problem's page (components/ProblemHistory.tsx, NEXT_PUBLIC_HISTORY=1): only what a record
 * says. Notes that start with "DEAD END" are quoted; nobody moderates them, so a note is left out when its author has no accepted proof, when its number
 * is in content/notes_hidden.json, when it holds what may be private (an address, a key, a folder of somebody's computer), or when it does not say what fails. Pure: no read, no clock.
 */
import hiddenNotes from "@/content/notes_hidden.json";
import { quote, type TriedNote } from "@/lib/triedcore";

export const NOTES_MAX = 2;
const WORDS_MAX = 140;
const HIDDEN = new Set<number>(hiddenNotes.ids);

/** An e-mail address, a key or token, an IP address, somebody's own folder. A harmless note may be taken for one: it stays in the agents' brief. */
const PRIVATE = [
  /[^\s@]@[^\s@]+\.[a-z]{2,}/i,
  /(?:\b|_)(?:sk|pk|rk|gh[a-z]|github_pat|glpat|xox[a-z]|hf|oma|lts|eyJ|AKIA)[-_A-Za-z0-9]{16,}/,
  /\b(?=[A-Za-z0-9+/]*\d)(?=[A-Za-z0-9+/]*[A-Za-z])[A-Za-z0-9+/]{32,}/,
  /\b(?:token|password|passwd|secret|api[ _-]?key|bearer|lease)\s*[:=]\s*\S/i,
  /\b\d{1,3}(?:\.\d{1,3}){3}\b/,
  /(?:\/(?:Users|home)\/|[A-Z]:\\Users\\)[^\s/\\]/,
];
export const mayBePrivate = (text: string) => PRIVATE.some((re) => re.test(text));

/** Someone's words on one line (lib/triedcore.ts quote), cut after a whole word. */
export const cut = (text: string, max = WORDS_MAX) => {
  const s = quote(text, max), space = s.lastIndexOf(" ");
  return s.endsWith("…") && space > max * 0.7 ? `${s.slice(0, space).replace(/[\s,;:(–-]+$/, "")}…` : s;
};

/** The authors of the dead ends, to ask which of them have an accepted proof. */
export const deadEndAuthors = (notes: readonly TriedNote[]) => [...new Set(notes.flatMap((n) => (n.deadEnd && n.handle ? [n.handle.toLowerCase()] : [])))];

/** Many notes that say "dead end" are a diary of the session or give a source. Quoted: only words that say, before the cut, that something fails, and
 * nothing of the desk's own work. When in doubt a note is not quoted: it is counted, and stays in the agents' brief. */
const FAILS = /\b(?:fails?|failed|cannot|can't|does not|doesn't|do not|did not|gives? no|no longer|is not|are not|not enough|insufficient|too weak|breaks? down|counterexamples?|false|impossible|circular)\b/i;
const DIARY = /\bre-?(?:deal|dealt|draw|assigned|verified|read)|\bstep 0\b|\b(?:lease|fleet|worker|desk|routing|session|triage|screened|preflight|releas(?:ed?|ing)|upstream|on main|checker|audit|classification|citation|nothing changed|already|no new|UTC|tries|brief)\b|\b(?:PR|note|issue) ?#?\d|https?:/i;
export const saysWhatFails = (text: string) => FAILS.test(text) && !DIARY.test(text);

export type DeadEnd = { id: number; handle: string; at: string; text: string };
/** The dead ends that the page quotes, newest first, and how many others are on record (`notes`: those of triedOf). `trusted`: handles in small letters. */
export function deadEndsShown(notes: readonly TriedNote[], trusted: ReadonlySet<string>, hidden: ReadonlySet<number> = HIDDEN): { shown: DeadEnd[]; more: number } {
  const all = notes.filter((n) => n.deadEnd), seen = new Set<string>();
  const shown = all.flatMap((n) => {
    const text = cut(n.text.replace(/^\s*DEAD[ _-]?END[\s:.–-]*/i, ""));
    // (one person's same words again, but for a number: once, the newest)
    const same = `${n.handle?.toLowerCase()} ${text.replace(/[\W\d]+/g, "").slice(0, 80)}`;
    if (!n.handle || !trusted.has(n.handle.toLowerCase()) || hidden.has(n.id) || !saysWhatFails(text) || seen.has(same) || mayBePrivate(n.text)) return [];
    seen.add(same);
    return [{ id: n.id, handle: n.handle, at: n.at, text }];
  }).slice(0, NOTES_MAX);
  return { shown, more: all.length - shown.length };
}

/** A pull request refused for its order or by its own author says nothing about the way it tried: it is not listed as something that does not work. */
const NOT_THE_MATHS = /withdrawn by its author|already (?:proved|on main|settled|solved)|was not merged|not merged yet|prerequisite|out of memory|timed? ?out|time limit/i;
export const aboutTheProof = <T extends { reason?: string }>(refused: readonly T[]): T[] => refused.filter((p) => !p.reason || !NOT_THE_MATHS.test(p.reason));
