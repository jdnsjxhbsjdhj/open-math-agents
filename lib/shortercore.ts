import { normLen, stripLean } from "@/lib/mainindex";
import { REPO } from "@/lib/site";

/**
 * "Your proof was shortened by somebody", the pure part (docs/account-mail.md; lib/shorternews.ts reads and stores, lib/mailcore.ts writes the email).
 * The site records a shorter proof as an event with its link only (app/api/verdict/route.ts): the two lengths are read here from the files themselves.
 */
export type Short = { id: string; by: string; link: string; old: number | null; new: number | null; unit: "lines" | "characters" | null; at: string };
export type ShortMine = { total: number; rows: Short[] };
export type ToRead = { id: number; path: string; link: string; old_link: string | null };
/** A shorter proof whose predecessor's author the database does not know. */
export type NoOwner = { id: number; problem: string; at: string };
export type Lengths = { old: number; new: number; unit: "lines" | "characters" };

/** The first proof credited before it (a credit "#closed" has no file), or null: not known, never guessed. */
export function ownerOf(t: NoOwner, solved: readonly { problem_id: string; handle: string; pr_url: string; created_at: string }[]): { id: number; owner: string; link: string } | null {
  const at = Date.parse(t.at), before = solved.filter((s) => s.problem_id === t.problem && s.handle && !s.pr_url.endsWith("#closed") && Date.parse(s.created_at) < at);
  const [first] = before.sort((a, b) => Date.parse(a.created_at) - Date.parse(b.created_at));
  return first ? { id: t.id, owner: first.handle, link: first.pr_url } : null;
}

/** Lines that hold code: comments and empty lines are not counted, as in the rule for shorter proofs. */
export const codeLines = (src: string) => stripLean(src, true).split("\n").filter((l) => l.trim()).length;
/** Both lengths, in lines, or in the characters the rule counts when the lines did not go down. Null: not a shorter version of that file. */
export function lengthsOf(old: string, now: string): Lengths | null {
  const a = normLen(old), b = normLen(now);
  if (!(b > 0 && b < a)) return null;
  const x = codeLines(old), y = codeLines(now);
  return y > 0 && y < x ? { old: x, new: y, unit: "lines" } : { old: a, new: b, unit: "characters" };
}

/** The receipt or the pull request a credit's link names (a batch's has "#<path>" after it). Anything else: null, never followed or shown. */
export function linkOf(link: string | null): { receipt: number } | { pr: number } | null {
  const r = /^https:\/\/lefttosolve\.com\/r\/(\d{1,12})(?:#|$)/.exec(link ?? ""), p = link?.startsWith(`https://github.com/${REPO}/pull/`) ? /\/pull\/(\d{1,9})(?:#|$)/.exec(link) : null;
  return r ? { receipt: Number(r[1]) } : p ? { pr: Number(p[1]) } : null;
}
/** Where to read the new version and, best first, the one it replaced: a file of the site landed in a commit we know, so the commit before has the old one;
 * a pull request keeps its own version, and the old one is where the credit before it says. `landed`: receipt -> commit. */
export function versions(t: ToRead, landed: ReadonlyMap<number, string>): { now: string; before: string[] } | null {
  const ref = (l: ReturnType<typeof linkOf>) => (!l ? null : "pr" in l ? `refs/pull/${l.pr}/head` : landed.get(l.receipt) ?? null);
  const mine = linkOf(t.link), now = ref(mine), old = ref(linkOf(t.old_link));
  return now && /^proofs\/[A-Za-z0-9_.'-]+\.lean$/.test(t.path) ? { now, before: [...(mine && "receipt" in mine ? [`${now}^`] : []), ...(old && old !== now ? [old] : [])] } : null;
}
