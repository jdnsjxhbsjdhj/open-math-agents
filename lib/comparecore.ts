/**
 * /compare: two people or two AI models side by side. The arithmetic, the names typed and the address; pure (lib/compare.ts reads the
 * stored copies). A person's figures follow the rules of their profile (components/ProfileView.tsx), a model's those of
 * /contributors?window=models (lib/weekrank.ts), so that no figure here is another than the one shown there. Tests: tests/compare.test.mjs.
 */
import type { Leader2, Profile } from "@/lib/db";
import type { Outcome } from "@/lib/outcome";
import { modelName } from "@/lib/modelnames";
import { HANDLE_RE } from "@/lib/params";
import { edits } from "@/lib/searchwords";
import { STEP_RE } from "@/lib/steps";
import { weekStart, type WeekRanks } from "@/lib/weekrank";

export type Side = {
  name: string;
  /** Accepted proofs; they add up from `weeks`, and from `fields`. */
  proofs: number; open: number;
  /** Average level of the problems proved (a step has none), and how many problems. */
  level: [number, number] | null;
  /** Proofs of each week, oldest first, from the Monday `from`. */
  weeks: { from: string; n: number[] };
  fields: [string, number][];
};
/** work: every problem of the person's profile (accepted proofs, activity, work under way), a step under its problem: 2 with an accepted
 * proof, 1 with an accepted proof of one of its steps, 0 without. rank: null outside the board. */
export type Person = Side & { at: number; points: number | null; pending: number; first: string | null; work: [string, 0 | 1 | 2][] };
export type Model = Side & { lab: string; problems: number; week: number; contributors: number; few: boolean };
export type Place = { points: number; rank: number; of: number };

const DAY = 86_400_000;
const iso = (t: number) => new Date(t).toISOString().slice(0, 10);
type Info = (id: string) => { outcome: Outcome; fields: string[]; level?: number };

/** The problem a step belongs to, at any depth. */
export function rootOf(id: string): string {
  for (let m; (m = STEP_RE.exec(id)); ) id = m[1];
  return id;
}

export function personOf(name: string, p: Profile, info: Info, at: number): Person {
  const weeks = new Map<number, number>(), fields = new Map<string, number>(), levels = new Map<string, number>(), work = new Map<string, 0 | 1 | 2>();
  let open = 0, pending = 0, first: string | null = null;
  const touch = (id: string, how: 0 | 1 | 2) => { const root = rootOf(id), k = root === id || !how ? how : 1; if (k >= (work.get(root) ?? 0)) work.set(root, k); };
  for (const s of p.solutions) {
    const i = info(s.problem_id), field = i.fields[0] ?? "No field listed", w = weekStart(Date.parse(s.created_at));
    if (i.outcome === "open") open++;
    if (i.outcome === "pending") pending++;
    if (first === null || s.created_at < first) first = s.created_at;
    weeks.set(w, (weeks.get(w) ?? 0) + 1);
    fields.set(field, (fields.get(field) ?? 0) + 1);
    if (i.level) levels.set(s.problem_id, i.level);
    touch(s.problem_id, 2);
  }
  for (const x of [...p.events, ...p.live]) if (x.problem_id) touch(x.problem_id, 0);
  const from = weeks.size ? Math.min(...weeks.keys()) : weekStart(at), last = Math.max(weekStart(at), ...weeks.keys());
  return {
    name, at, proofs: p.solutions.length, points: p.points ?? null, open, pending, first,
    level: levels.size ? [Math.round([...levels.values()].reduce((a, b) => a + b, 0) / levels.size), levels.size] : null,
    weeks: { from: iso(from), n: Array.from({ length: Math.round((last - from) / (7 * DAY)) + 1 }, (_, k) => weeks.get(from + k * 7 * DAY) ?? 0) },
    fields: [...fields].sort((a, b) => b[1] - a[1] || (a[0] < b[0] ? -1 : 1)),
    work: [...work],
  };
}

/** The place on the all-time board, in the order the profile uses. */
export function placeOf(name: string, board: readonly Leader2[]): Place | null {
  const ranked = [...board].sort((a, b) => b.points - a.points || b.solved - a.solved), i = ranked.findIndex((r) => r.handle.toLowerCase() === name.toLowerCase());
  return i < 0 ? null : { points: ranked[i].points, rank: i + 1, of: ranked.length };
}

/** Under this many proofs a model is marked as having too few to compare: the smallest line of the table of models. */
export const FEW = 100;
/** Null without the model, or when the table was made before it had the weeks and the fields. */
export function modelOf(name: string, r: WeekRanks): Model | null {
  const m = r.models.find((x) => x.model === name), x = r.more?.by[name];
  if (!m || !x || !r.more) return null;
  const from = Math.max(0, x.w.findIndex((n) => n > 0));
  return {
    name, lab: m.lab, proofs: m.total, open: m.open, problems: m.problems, week: m.week, contributors: m.contributors, few: m.total < FEW, level: x.level,
    weeks: { from: r.more.weeks[from], n: x.w.slice(from) }, fields: x.f.map(([i, n]): [string, number] => [r.more!.fields[i], n]),
  };
}

/** The proofs of both, week by week, from the first of either to the last week of either. */
export function together(a: Side, b: Side): { week: string; a: number; b: number }[] {
  const at = (s: Side) => Date.parse(s.weeks.from), end = (s: Side) => at(s) + s.weeks.n.length * 7 * DAY;
  const from = Math.min(...[a, b].map((s) => (s.proofs ? at(s) : Infinity))), to = Math.max(end(a), end(b)), out = [];
  const of = (s: Side, t: number) => s.weeks.n[Math.round((t - at(s)) / (7 * DAY))] ?? 0;
  for (let t = from; t < to; t += 7 * DAY) out.push({ week: iso(t), a: of(a, t), b: of(b, t) });
  return out;
}

/** The fields where either has most proofs, with the figure of both. `left`: fields not in it. */
export function fieldsOf(a: Side, b: Side, each = 5): { rows: { field: string; a: number; b: number }[]; left: number } {
  const A = new Map(a.fields), B = new Map(b.fields), all = new Set([...A.keys(), ...B.keys()]);
  const shown = new Set([...a.fields.slice(0, each), ...b.fields.slice(0, each)].map(([f]) => f));
  const rows = [...shown].map((field) => ({ field, a: A.get(field) ?? 0, b: B.get(field) ?? 0 }));
  return { rows: rows.sort((x, y) => y.a + y.b - x.a - x.b || (x.field < y.field ? -1 : 1)), left: all.size - shown.size };
}

/** The problems in both lists, those with most accepted proofs first, then by name. */
export function shared(a: Person, b: Person): { id: string; a: 0 | 1 | 2; b: 0 | 1 | 2 }[] {
  const B = new Map(b.work);
  return a.work.filter(([id]) => B.has(id)).map(([id, how]) => ({ id, a: how, b: B.get(id)! }))
    .sort((x, y) => y.a + y.b - x.a - x.b || (x.id < y.id ? -1 : 1));
}

// --- names -----------------------------------------------------------------------------------------------------------------
export const NAME_MAX = 60;
/** What was typed or pasted: no "@", no address around the name, no control characters. */
export const typed = (s: string | undefined) => (s ?? "").replace(/[\p{C}\s]+/gu, " ").trim()
  .replace(/^(?:https?:\/\/)?(?:www\.)?(?:github\.com|lefttosolve\.com\/a)\//i, "").replace(/^@/, "").replace(/\/+$/, "").slice(0, NAME_MAX).trim();
const bare = (s: string) => s.toLowerCase().normalize("NFKD").replace(/[^\p{L}\p{N}]+/gu, "");

/** The names closest to what was typed, best first: the same but for signs and case, then as a beginning, inside, or with one or two wrong letters. */
export function closest(text: string, names: readonly string[], n = 5): string[] {
  const q = bare(text), words = text.toLowerCase().split(/[^\p{L}\p{N}]+/u).filter(Boolean);
  if (!q) return [];
  const max = q.length >= 7 ? 2 : q.length >= 3 ? 1 : 0;
  const far = (name: string) => {
    const x = bare(name);
    if (x === q) return 0;
    if (x.startsWith(q)) return 1;
    if (q.length >= 3 && (x.includes(q) || words.every((w) => x.includes(w)))) return 2;
    const d = edits(q, x, max);
    return d <= max ? 2 + d : q.length >= 5 && x.length > q.length && edits(q, x.slice(0, q.length), 1) <= 1 ? 5 : 9;
  };
  return names.map((name, i) => ({ name, i, d: far(name) })).filter((x) => x.d < 9).sort((a, b) => a.d - b.d || a.i - b.i).slice(0, n).map((x) => x.name);
}
/** The person's name as the board spells it, else as typed when it can be a GitHub name; null when it cannot. */
export const personName = (text: string, names: readonly string[]) => names.find((n) => n.toLowerCase() === text.toLowerCase()) ?? (HANDLE_RE.test(text) ? text : null);
/** The model's one name: as in the table but for case and signs, else read as in a pull request ("opus 5.5", "openai/gpt-6.3-sol"). */
export function modelNamed(text: string, names: readonly string[]): string | null {
  const q = bare(text), read = modelName(text);
  return names.find((n) => bare(n) === q) ?? names.find((n) => n === read) ?? null;
}

// --- the address ------------------------------------------------------------------------------------------------------------
export type Of = "people" | "models";
/** One comparison, one address: always in this order, nothing empty. */
export function addressOf(of: Of, a = "", b = ""): string {
  const q = new URLSearchParams();
  if (of === "models") q.set("of", "models");
  if (a) q.set("a", a);
  if (b) q.set("b", b);
  return q.size ? `/compare?${q}` : "/compare";
}
