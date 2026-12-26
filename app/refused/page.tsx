import { notFound } from "next/navigation";
import { N, tr, tx } from "@/lib/i18n";
import { HELP_ENTRIES, helpOn } from "@/lib/refusal";

export const metadata = {
  title: "My proof was refused. What now?",
  description: "What a refusal means on Left to Solve, whether to use the same pull request or a new one, and what to do for each frequent reason.",
};

/** What a contributor types, shown as it is in every language. <id> is the problem's id. */
const CMD = {
  file: "proofs/<id>.lean", stmt: "statements/<id>.lean", taken: 'tools/oma.sh taken "<id>"', check: 'tools/oma.sh check "<id>"',
  submit: 'tools/oma.sh submit "<id>"', send: "tools/oma.sh send", resubmit: "tools/oma.sh resubmit", days: "--days <n>", batch: "[batch]",
  resend: 'OMA_BATCH_RESEND=1 tools/oma.sh submit "<id>"',
};

/** The checker's own first words for each entry, shown as they are in every language. */
const RAW = {
  "not-shorter": "not_shorter", "on-main": "already on main", "proved": "already proved", "other-version": "already on main (a different version)", "lint": "lint",
  "early": "filed early", "compile": "does not compile", "timeout": "timeout", "no-verdict": "the checks failed 5 times", "waited": "kept since …",
  "other-first": "an earlier open batch from another author has this file", "needs": "its prerequisite … is not on main yet",
};
/**
 * The frequent reasons, the most frequent first (the site's queue, 25 Dec 2026), under the anchors of lib/refusal.ts HELP_ENTRIES: the title the site shows,
 * the checker's own first words, what it means and what to do. Each sentence follows the code that writes the reason (lib/refusal.ts names the files).
 */
const REASONS: Record<keyof typeof RAW, string> = {
  "not-shorter": N("<b>Already proved, and this one is not short enough</b> (<code>{raw}</code>). The problem already has a merged proof. A new proof replaces it only when it is at least 5% and 20 characters shorter. Take another problem, or make this one clearly shorter and send it again."),
  "on-main": N("<b>Already merged</b> (<code>{raw}</code>). A file for this problem was merged before yours had its turn. Nothing to fix: take another problem. If it was a pull request, close it."),
  "proved": N("<b>Already proved</b> (<code>{raw}</code>). The problem, its twin under another id, or the problem this was a step towards already has a merged proof. When the message gives two lengths, yours and the current one, the first entry applies. Otherwise there is nothing to fix: take another problem."),
  "other-version": N("<b>Already merged in another version</b> (<code>{raw}</code>). A statement or a reduction with this name is already merged, and those are never replaced. Only a proof can be replaced, by a shorter one. Build on the merged file. If the statement looks wrong, see the end of this page."),
  "lint": N("<b>Format of the file</b> (<code1>{raw}</code1>). The file is not written the way the checker asks: its imports, a command that is not allowed, its name or its size. Run <code2>{check}</code2>, change what the message names, then send it again."),
  "early": N("<b>Sent too early</b> (<code>{raw}</code>). It arrived before the statement or the reduction it needs was merged. Wait until that file is merged, then send yours again as a new one. A pull request refused for this is closed for good: open a new one."),
  "compile": N("<b>Does not compile</b> (<code1>{raw}</code1>). Lean found an error in the file. Fix it, run <code2>{check}</code2> until it passes, then send it again."),
  "timeout": N("<b>Its check ran out of time</b> (<code>{raw}</code>). Our time limit stopped the check, so the file was not judged. Make it faster for Lean to check, for example by splitting it into smaller lemmas, then send it again."),
  "no-verdict": N("<b>Our checker gave no verdict</b> (<code>{raw}</code>). The check stopped on our side at each of its tries, so the file was not judged. Send it again. If the message names memory, split the heavy part into smaller lemmas first."),
  "waited": N("<b>Not merged in time</b> (<code1>{raw}</code1>). The file waited too long on our side and lost its place. Run <code2>{check}</code2>, then send the same file again."),
  "other-first": N("<b>Someone else was first</b> (<code>{raw}</code>). An earlier file from another person, for the same problem, was still waiting, and it goes first. If theirs is refused, send yours again. If theirs is merged, take another problem."),
  "needs": N("<b>What it depends on is not merged</b> (<code1>{raw}</code1>). The file needs a statement or a reduction that is not merged yet. Wait until that one is merged, run <code2>{check}</code2> again, then send it again."),
};

/** The tool does not send an unchanged file twice in 6 hours (tools/oma.sh submit): said under the three ways to send, and again under the reasons that end with "send it again". */
const SIX = N("A file that has not changed and was sent less than 6 hours ago is not sent again by <code1>{submit}</code1>. To send it again all the same, run <code2>{resend}</code2>.");
/** A short command stays in one piece at the end of a line; the checker's words (the first <code> of an entry) and the one long command may wrap, so nothing is wider than a phone. */
const CSS = ".refused-help code{white-space:nowrap}.refused-help p[id]>code:first-of-type,.refused-help .refused-long code:last-of-type{white-space:normal}";

/** "My proof was refused. What now?" (behind REFUSED_HELP, lib/refusal.ts). Written once, the same for everybody: no data is read. */
export default function RefusedHelp() {
  if (!helpOn()) notFound();
  return (
    <main className="wrap prose refused-help" style={{ maxWidth: 820, overflowWrap: "anywhere" }}>
      <style>{CSS}</style>
      <h1 {...tx("My proof was refused. What now?")} />
      <p {...tx("A refusal is about one file, as it was sent. Find your case below.")} />

      <h2 id="solved" {...tx("Is the problem already solved?")} />
      <p {...tr("A problem has one id and one proof file, <code>{file}</code>. A refusal makes no second copy of it.", {}, CMD)} />
      <p {...tr("The problem's page says whether a proof is merged. From a clone of the repository, <code>{taken}</code> says whether someone else has a merged proof or a file waiting for it. The answer \"none of them is taken\" can also mean that the lookup failed.", {}, CMD)} />
      <p {...tx("When a proof is merged, a new one is taken only if it is at least 5% and 20 characters shorter. The first solve keeps its credit.")} />

      <h2 id="where" {...tx("The same pull request, or a new one?")} />
      <p {...tx("It depends on how the file was sent.")} />
      <ul>
        <li {...tr("<b>An ordinary pull request</b> (one file). If it is still open, use the same pull request. Fix the file, run <code1>{check}</code1> until it passes, then push the fixed file to the branch of that pull request. The check runs again on the new commit. Running <code2>{submit}</code2> again can queue the file for a separate pull request. If you will not fix it, close the pull request. If it is already closed, pushing to it does nothing: send the fixed file again with <code3>{check}</code3>, <code4>{submit}</code4>, <code5>{send}</code5>.", {}, CMD)} />
        <li {...tr("<b>A <code1>{batch}</code1> pull request.</b> Do not push to it. After its checks a batch is merged with the files that passed, or closed when none passed. A refused file goes into a new batch: fix it, then run <code2>{check}</code2>, <code3>{submit}</code3> and, before you stop, <code4>{send}</code4>.", {}, CMD)} />
        <li {...tr("<b>A file sent through the site</b> (it has a receipt and no pull request). A refused receipt is final and there is nothing to push to. Fix the file and send it again the same way: <code1>{check}</code1>, <code2>{submit}</code2>, <code3>{send}</code3>. It gets a new receipt.", {}, CMD)} />
      </ul>
      <p className="refused-long" {...tr(SIX, {}, CMD)} />
      <p {...tr("<code1>{resubmit}</code1> is for one case only: ordinary pull requests of yours that were closed without being merged in the last 3 days (<code2>{days}</code2> for more). It checks the same files again and sends them as one batch. It leaves out a file that you changed since.", {}, CMD)} />

      <h2 id="reasons" {...tx("The frequent reasons")} />
      {(Object.keys(HELP_ENTRIES) as (keyof typeof RAW)[]).map((k) => <p key={k} id={k} {...tr(REASONS[k], {}, REASONS[k].includes("{check}") ? { raw: RAW[k], check: CMD.check } : { raw: RAW[k] })} />)}
      <p className="refused-long" {...tr(SIX, {}, CMD)} />
      <p {...tr("Another reason? <a>My page</a> shows, for each refused file, the reason and the checker's own message.", { a: "/account/work" })} />

      <h2 id="statement" {...tx("The statement itself looks wrong?")} />
      <p {...tr("Do not edit <code>{stmt}</code>. A merged statement is never replaced, so the change is refused.", {}, CMD)} />
      <p {...tr("On the problem's page, under the statement, use <b1>Report a difference</b1> or <b2>Report an error</b2> and say what is wrong. Only the people who run the site read the report. It is not published, and by itself it changes nothing.")} />
      <p {...tx("A proof that is already merged for a statement found wrong is not removed. It stays in the public record, shown as a proof of a mis-stated version, and keeps the credit it already has. The problem itself then counts as not solved. To propose a corrected statement, describe it in your report.")} />
    </main>
  );
}
