/**
 * Why a file was refused, in plain words: { title, one sentence, what to do next } for every reason that the checker, the merger
 * and the site's queue write (tools/check.sh, lint.py, batch_check.sh, verdict_one.sh, site_batch.sh, site_batch_remote.sh,
 * lib/submitstore.ts). Words only: it decides nothing, and what is stored stays the checker's own message.
 *
 * A reason that is not known here is never guessed: `known` is false and components/Refused.tsx shows the message itself.
 * The message can quote the file, so it is untrusted: every rule reads it from its start, up to the first error only, and the
 * values taken out of it are numbers or a short word of plain characters.
 * No I/O: tests/refusal.test.mjs runs it alone, on real messages. Off unless the Worker has REFUSAL_WHY = "1".
 */
import { N, tx, type Vars } from "@/lib/i18n";

export const whyOn = () => process.env.REFUSAL_WHY === "1";

type Words = { title: string; say: string; next?: string; vars?: Vars };
/** ours: it stopped on our side, the proof was not judged. fix: the author can correct the file. */
export type Refusal = Words & { key: string; known: boolean; ours?: true; fix?: true };
type Rule = Words & { key: string; re: RegExp; ours?: true; fix?: true; more?: (m: RegExpExecArray, all: string) => Partial<Words & { fix?: true }> | null };

const NOTHING = N("Nothing to fix. Take another problem.");
const AGAIN = N("Send it again.");
const MESSAGE = N("Change what the checker's message names, then send it again.");
const NEEDS = N("What it depends on is not merged");
const OURS = N("The check stopped on our side. Your file was not judged.");
const LIGHTER = N("Send it again. If it stops again, split the heavy part into smaller lemmas.");
/** It stopped at every one of its tries: the same file again would stop again. */
const everyTry = (_: unknown, all: string) => (/^the checks failed /.test(all) ? { next: N("Split the heavy part into smaller lemmas, then send it again.") } : null);

/** The longest proof that replaces one of `cur` characters (lib/mainindex.ts isShorter: at least 5% and 20 characters shorter). */
export const replaceAt = (cur: number) => Math.min(Math.floor((cur * 95) / 100), cur - 20);

/** The first that matches the message, its prefixes taken off, is the one. */
const RULES: Rule[] = [
  // --- on our side (before the others: some of these messages begin with another reason and end with this one) ---
  { key: "waited", ours: true, re: /^(?!does not compile: )(?:kept since \d|the push to main (?:failed|was refused) with this file alone|.*\((?:kept since \d|the push has failed (?:since \d|with this file alone)|refused with this file alone \d)[^()]*: rejected, so it holds no place|the (?:checking server|run's deadline) .*\(waited a week\)$|a prerequisite of it (?:on main is not the one|reached main after))/,
    title: N("Not merged in time"), say: N("It waited too long on our side. Your file was not judged."), next: AGAIN },
  { key: "memory", ours: true, re: /^(?:the checks failed \d+ times: )?checker (?:produced no verdict: out of memory|infrastructure: Lean ran out of memory)/, title: N("Our machine ran out of memory"), say: OURS, next: LIGHTER, more: everyTry },
  { key: "timeout", ours: true, re: /^(?:the checks failed \d+ times: )?(?:timeout\b|lint took more than )/,
    title: N("Its check ran out of time"), say: N("Our time limit stopped it. Your file was not judged."), next: N("Make it faster for Lean to check, then send it again.") },
  { key: "stopped", ours: true, re: /^(?:the checks failed \d+ times: )?does not compile \(exit \d+/, title: N("The check stopped before its end"), say: OURS, next: LIGHTER, more: everyTry },
  { key: "no-verdict", ours: true, re: /^(?:the checks failed \d+ times\b|(?:the )?checker (?:produced|printed) no verdict|no verdict\b|fault\b|parity:|leanfast:|server: |axiom audit (?:failed|returned|:)|unreadable verdict|unknown verdict|could not (?:read|build|prepare|verify) )/,
    title: N("Our checker gave no verdict"), say: OURS, next: AGAIN },
  { key: "copy", ours: true, re: /^the content does not match its receipt/, title: N("The copy we stored did not match"), say: N("The fault is on our side, not in the file."), next: AGAIN },

  // --- something was merged or sent before ---
  { key: "other-version", re: /^already on main \(a different version\)/, title: N("Already merged in another version"), say: N("One with this name is already merged. We do not take a second one."), next: N("Nothing to fix. Build on the merged one.") },
  { key: "nothing-new", re: /^already on main: this pull request changes nothing/, title: N("Nothing new in it"), say: N("Everything in this pull request is already merged."), next: NOTHING },
  { key: "merged", re: /^already on main(?:: |$)|^already_on_main$|^landed on main from another pull request/, title: N("Already merged"), say: N("A file for this was already merged when its turn came."), next: NOTHING },
  { key: "shorter-first", re: /^a shorter proof was merged first/, title: N("A shorter proof was merged first"), say: N("While this one waited, a proof at least as short was merged."), next: NOTHING },
  { key: "twin", re: /^already proved: twin /, title: N("The same problem is already proved"), say: N("The site lists this problem twice, and the other copy has its proof."), next: NOTHING },
  { key: "adds-nothing", re: /^already proved: \S+ is on main, so a (?:step proof under|reduction of) /, title: N("Already proved, so it adds nothing"), say: N("The problem this was a step towards is already proved."), next: NOTHING },
  { key: "not-shorter", fix: true, re: /^already proved: |^not_shorter$/, title: N("Already proved, and this one is not short enough"),
    say: N("To replace the merged proof, a new one must be at least 5% and 20 characters shorter."), next: N("Take another problem, or make this one clearly shorter."),
    more: (_, all) => {
      const m = /\(yours: (\d{1,8}), current: (\d{1,8})\)/.exec(all);
      if (!m) return null;
      const goal = replaceAt(Number(m[2])), say = N("By the site's count, this proof has {n} characters and the merged one {n1}."), vars = { n: Number(m[1]), n1: Number(m[2]), n2: goal };
      return goal > 0 ? { say, next: N("Take another problem, or get this one to {n2} characters or fewer."), vars } : { say, next: NOTHING, vars, fix: undefined };
    } },
  { key: "sent-twice", re: /^an earlier receipt \(|^an earlier submission |^identical_to_a|^already_received\b/, title: N("An earlier file goes first"), say: N("An earlier file with the same name was in the queue, and that one goes on."), next: N("Nothing to do. If the earlier one is refused, you can send this one again.") },
  { key: "other-first", re: /^an earlier open (?:pull request|batch)|^an open batch from another author/, title: N("Someone else was first"), say: N("An earlier file from another person, for the same problem, was still waiting."), next: N("If theirs is refused, you can send this one again.") },

  // --- what it needs ---
  { key: "flagged", re: /^its statement is flagged|^a proof of a flagged statement|^flagged_in_review\b|^statement_under_review\b/,
    title: N("The problem's statement is in doubt"), say: N("The statement is under review. Its proofs wait until that ends."), next: N("Send it again once the mark is gone.") },
  { key: "early", re: /^filed (?:early\b|before its )/, title: N("Sent too early"), say: N("It arrived before the statement or reduction it needs was merged."), next: N("Once that one is merged, send this again as a new one."),
    more: (_, all) => (/send it again now that it is$/.test(all) ? { next: AGAIN } : null) },
  { key: "needs-refused", re: /^its prerequisite \S+ in this claim was not merged/, title: NEEDS, say: N("It came with a statement or reduction that was not merged."), next: N("Wait until a version of that file is merged. Check that this one fits it, then send it again.") },
  { key: "needs", re: /^its (?:prerequisite )?\S+ (?:is not on main yet|waits\b|was credited at the checking server)|^\S+ has no Lean statement yet: send |^a step needs its reduction merged first/,
    title: NEEDS, say: N("It needs a statement or reduction that was not merged yet."), next: N("Wait until that one is merged, then send this again.") },
  { key: "no-name", fix: true, re: /^unknown (?:problem or step id|reduction target) |^reductions\/\S+ does not declare H/, title: N("No problem has this name"), say: N("The checker found no problem or step with this name."), next: N("Check the name. A step must also wait until its reduction is merged.") },
  { key: "no-statement", fix: true, re: /^\S+ is not a problem waiting for a statement/, title: N("No statement is needed here"), say: N("This problem has its statement already, or is not on the site."), next: N("Check the name, or send a proof.") },

  // --- Lean's answer on the file ---
  { key: "compile", fix: true, re: /^does not compile(?:: |$)|^compiler reported errors|^Lean error/, title: N("Does not compile"), say: N("Lean found an error in the file."), next: N("Fix the error, run the check on your machine, then send it again."),
    more: (_, all) => { const m = /^does not compile: [^\s:]+\.lean:(\d{1,7}):\d+: error/.exec(all); return m && { say: N("Lean stopped on an error at line {line}."), vars: { line: m[1] } }; } },
  { key: "unfinished", fix: true, re: /^uses forbidden axioms: (?:\S+, )*sorryAx\b|^forbidden: ['"](?:sorry|admit|sorryAx)['"]/, title: N("The proof is not finished"), say: N("It still rests on a missing part, which Lean marks with sorry."), next: N("Prove that part, then send it again.") },
  { key: "axiom", fix: true, re: /^uses forbidden axioms/, title: N("Uses an axiom that is not allowed"), say: N("Only Lean's three standard axioms are allowed: propext, Classical.choice and Quot.sound."), next: N("Prove that part without the other axiom, then send it again.") },
  { key: "guard", fix: true, re: /^the statement guard did not confirm /, title: N("Proves another statement"), say: N("The theorem in the file is not the one the site lists for this problem."), next: N("Copy the statement from the problem's page as it is, then send it again.") },
  { key: "no-report", fix: true, re: /^no axiom report for /, title: N("The final theorem could not be read"), say: N("The checker could not tell which axioms the final theorem uses."), next: N("Check the name and form of the final theorem, then send it again.") },
  { key: "headers", fix: true, re: /^replacement proof for \S+ must preserve existing\b/, title: N("The credit lines are missing"), say: N("A shorter proof must keep the credit and source lines of the one it replaces."), next: N("Copy those lines from the merged proof, then send it again.") },

  // --- which file, and how it is written (tools/lint.py: only its first error is read) ---
  { key: "one-file", fix: true, re: /^a pull request must add exactly one file /, title: N("Not one single file"), say: N("A pull request can hold one file only: a proof, a reduction or a statement."), next: N("Take everything else out of the pull request.") },
  { key: "path", fix: true, re: /^the one change must be a new file |^not a submission(?: path|: only new files)|^file must be proofs\//, title: N("The file has the wrong name or place"), say: N("It must be in the right folder and carry the name of its problem."), next: N("Rename it, then send it again.") },
  { key: "size", fix: true, re: /^file larger than (\d{1,6}) KiB/, title: N("The file is too large"), say: N("The limit for this file was {n} KiB."), next: N("Shorten it or split it into steps, then send it again."), more: (m) => ({ vars: { n: Number(m[1]) } }) },
  { key: "imports", fix: true, re: /^first line must be: |^only Mathlib imports may follow |^imports must come first|^import \S+ not allowed|^a statement imports Mathlib only/, title: N("The imports are not right"), say: N("The file must start with the import the site asks for. After it, only Mathlib."), next: MESSAGE },
  { key: "not-allowed", fix: true, re: /^forbidden: |^attribute @\[|^set_option |^no double-quote characters|^NUL byte|^unterminated |^a quote that |^a comment right after a symbol |^raw string literals |^a string with \{ |^an invalid escape sequence |^text Lean may read differently /,
    title: N("Uses something that is not allowed"), say: N("The file has a command or a sign that cannot be sent here."), next: N("Write that part another way, then send it again."),
    more: (_, all) => { const m = /^forbidden: (['"])(#?[A-Za-z_][A-Za-z0-9_.]{0,39})\1(?:;|$)/.exec(all); return m && { say: N("“{what}” cannot be in a file sent here."), vars: { what: m[2] } }; } },
  { key: "itself", fix: true, re: /^the file must not use the upstream declaration /, title: N("Uses the problem to prove itself"), say: N("The file calls the problem's own entry in Lean, which has no proof."), next: N("Prove it without that name, then send it again.") },
  { key: "by-hand", re: /^this problem asks for an explicit asymptotic formula/, title: N("A person must judge this one"), say: N("Lean cannot tell a real formula from the question itself here."), next: N("Open a GitHub issue with the formula and its written proof.") },
  { key: "value", fix: true, re: /^this problem asks for a value: |^define the value exactly once|^OMA\.answer (?:may not|must be) /, title: N("The value is missing or hidden"), say: N("This problem asks for a value, and the file must give it plainly."), next: MESSAGE },
  { key: "step-disproof", re: /^step disproof submissions are not enabled yet/, title: N("A step cannot be refuted here yet"), say: N("The site does not take disproofs of steps for now."), next: N("Report the step as false instead.") },
  { key: "vacuous", fix: true, re: /^the statement of main (?:is a placeholder|is trivially true|concludes True)|^\S+ is defined as (?:True|False): |^Nonempty \(Decidable |^\S+ is a free (?:proposition|predicate) field/,
    title: N("The statement says too little"), say: N("As written, it could be proved without touching the problem."), next: N("State the real problem with every notion defined, then send it again.") },
  { key: "steps", fix: true, re: /^H\d (?:may not mention|is trivially|reaches the target)|^two hypotheses are identical/, title: N("The steps are not real steps"), say: N("Each step must be a smaller problem, neither trivial nor the whole problem again."), next: MESSAGE },
  { key: "form", fix: true, re: /^must contain exactly one `theorem |^the file must open `namespace |^exactly one sorry is allowed|^only `theorem main` may be declared|^declare 2 to 4 hypotheses|^H\d is longer than|^only the H definitions may be declared|^more than \d+ local definitions|^reduction number must be/,
    title: N("Not in the form the site asks"), say: N("A name, a theorem line or the layout differs from what the checker expects."), next: MESSAGE },
];
const NONE: Omit<Refusal, "key" | "known"> = { title: N("No reason recorded"), say: N("The site kept no reason for this one."), next: N("If there is a pull request, its last comment may say why.") };
const FORMAT = { title: N("Format of the file"), say: N("The checker did not accept how the file is written.") };
const OTHER = { title: N("Not explained here yet"), say: N("In the checker's own words:") };

/** Who passed the message on, then what the purge, the lint or the week's wait put around it. */
const LANE = /^(?:checking server: |accept lane: rejected: )/, WRAP = /^(?:already_on_main: (?=already on main)|not_shorter: (?=already proved)|lint(?: \(trusted re-check\))?: )/;
export function refusal(reason: string | null | undefined): Refusal {
  const all = (reason ?? "").replace(/\s+/g, " ").trim().slice(0, 2000).replace(LANE, "");
  if (!all) return { key: "none", known: true, ...NONE };
  const bare = all.replace(WRAP, "");
  for (const { re, more, ...r } of RULES) {
    const m = re.exec(bare);
    if (m) return { ...r, ...more?.(m, bare), known: true };
  }
  return /^lint(?: \(trusted re-check\))?: /.test(all) ? { key: "format", known: false, fix: true, ...FORMAT } : { key: "other", known: false, ...OTHER };
}
/** The same as one English text, for the live view, whose lines are made once for everyone. Null for a reason not known here. */
export function refusalLine(reason: string | null | undefined): string | null {
  const r = refusal(reason);
  return r.known && reason ? `${r.title}. ${tx(r.say, r.vars).children}` : null;
}
/**
 * "My proof was refused. What now?" (app/refused/page.tsx): one public page, the same for everybody. Off unless the Worker has REFUSED_HELP = "1":
 * then the page answers, and each place that shows a refusal (components/Refused.tsx) links to it.
 */
export const helpOn = () => process.env.REFUSED_HELP === "1";
export const HELP_PATH = "/refused";
/** The entries of the page, in its order (the most frequent reasons first), and the reasons of RULES each one explains. */
export const HELP_ENTRIES: Record<string, readonly string[]> = {
  "not-shorter": ["not-shorter", "shorter-first"],
  "on-main": ["merged", "nothing-new"],
  "proved": ["twin", "adds-nothing"],
  "other-version": ["other-version"],
  "lint": ["format", "one-file", "path", "size", "imports", "not-allowed", "itself", "value", "vacuous", "steps", "form"],
  "early": ["early"],
  "compile": ["compile"],
  "timeout": ["timeout"],
  "no-verdict": ["no-verdict", "memory", "stopped"],
  "waited": ["waited"],
  "other-first": ["other-first"],
  "needs": ["needs", "needs-refused"],
};
/** Where the page explains this reason (lib/refusal.ts key): its entry, or the top of the page for a reason without one. */
export function helpHref(key: string): string {
  const entry = Object.keys(HELP_ENTRIES).find((e) => HELP_ENTRIES[e].includes(key));
  return entry ? `${HELP_PATH}#${entry}` : HELP_PATH;
}
/** For the tests. */
export const REFUSAL_KEYS = [...RULES.map((r) => r.key), "none", "format", "other"];
