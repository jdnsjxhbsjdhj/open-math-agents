import Link from "@/components/Link";
import { REPO_URL } from "@/lib/site";
import { firstSentences, lead, stillOpenOut, type ProofWords, type ReductionWords } from "@/lib/explaincore";
import { renderComment, renderStatement } from "@/lib/render";
import type { Outcome } from "@/lib/outcome";
import { fit, own, tr, trs, tx } from "@/lib/i18n";
import css from "./PlainWords.module.css";

/**
 * "In plain words", at the top of the page of a solved problem or step (NEXT_PUBLIC_EXPLAIN=1), folded until it is asked for: what was proved, what it changes, how
 * the proof goes, how it was checked, who did it. Two kinds of sentences only, each part saying which: a person's (the source
 * of the problem, or the author in the Lean file, shown as written and in English), and fixed ones chosen by this
 * program from the record and from what can be counted in the file. Nothing is summed up, guessed or written by an AI, and a proof
 * without a text says so.
 */
export type PlainProps = {
  id: string;
  outcome: Outcome;
  /** The result's name and what it means (lib/outcome.ts), as the page shows them elsewhere. */
  label: string; explanation: string;
  refuted: boolean;
  /** A problem: its statement as the page shows it, where it is from, and whether this site reworded it. */
  problem?: { statement: string; source: string; reworded: boolean; variant: string | null; variants: readonly string[] };
  /** A step: the hypothesis it proves, of which reduction, for which problem. */
  step?: { k: number; reduction: string; parent: string; parentTitle: string; words: ReductionWords | null };
  /** Closed by a reduction whose steps are all proved, instead of by a file of its own. */
  reduced?: { id: string | null; words: ReductionWords | null; steps: { id: string; label: string }[] } | null;
  proof: ProofWords | null;
  /** Reviewers confirmed that the Lean statement says what the problem says (content/open_review.json). */
  confirmed: boolean; pending: boolean;
  handle: string; others: string[]; agent: string | null; model: string | null; day: string;
};

type Source = "author" | "source" | "site";
function From({ by, name }: { by: Source; name?: string }) {
  return <p className={css.from} {...(by === "author" ? tx("The author's words. Lean does not check this text.")
    : by === "source" ? tx("From the problem's statement ({name}).", { name: name ?? "" })
    : tx("From the problem's statement, reworded by Left to Solve from its source ({name}).", { name: name ?? "" }))} />;
}

/** A person's text: escaped, in English whatever the reader's language, its end folded away when it is long. */
function Words({ text, max }: { text: string; max?: number }) {
  const { first, rest } = lead(text, max);
  return (
    <>
      <blockquote className={css.words} {...own()} dangerouslySetInnerHTML={{ __html: renderComment(first) }} />
      {rest && (
        <details className={css.more}>
          <summary {...tx("Read the rest of the author's text")} />
          <blockquote className={css.words} {...own()} dangerouslySetInnerHTML={{ __html: renderComment(rest) }} />
        </details>
      )}
    </>
  );
}

const file = (dir: string, id: string) => `${REPO_URL}/blob/main/${dir}/${encodeURIComponent(id)}.lean`;

export default function PlainWords(p: PlainProps) {
  const said = p.problem ? stillOpenOut(firstSentences(p.problem.statement)) : null;
  const hypothesis = p.step?.words?.hypotheses[String(p.step.k)] ?? null;
  // (a proof of a mis-stated version: its author may well have written that the problem is solved, so their text stays in the file)
  const wrong = p.outcome === "misstated", all = p.proof;
  const w = wrong && all && (all.text || all.notes.length) ? { ...all, text: null, notes: [], originOnly: false, hidden: true } : all;
  const plan = wrong ? null : p.reduced?.words ?? null;
  const uses = w?.uses, none = !p.reduced && !!w && !w.text && w.notes.length === 0 && !w.hidden;
  return (
    <details className={`panel ${css.plain}`} id="plain">
      <summary><h2 {...tx("In plain words")} /></summary>

      <h3 {...tx("What was proved")} />
      {p.step ? (
        <>
          <p {...(p.refuted
            ? tr("Lean accepted a refutation of one smaller statement, called H{k}, on which a reduction of <a>{title}</a> rests.", { a: `/p/${encodeURIComponent(p.step.parent)}` }, { k: String(p.step.k), title: p.step.parentTitle })
            : tr("One smaller statement, called H{k}, on which a reduction of <a>{title}</a> rests.", { a: `/p/${encodeURIComponent(p.step.parent)}` }, { k: String(p.step.k), title: p.step.parentTitle }))} />
          {hypothesis
            ? <><p {...tx("The author of the reduction describes it like this:")} /><Words text={hypothesis} /><From by="author" /></>
            : <p {...tr("Nobody described it in words: it exists only in Lean, <a>below</a>.", { a: "#lean" })} />}
        </>
      ) : p.problem && (
        <>
          <p {...tx(p.outcome === "misstated"
            ? p.refuted ? "Lean accepted a refutation of a formal version of this problem. That version turned out not to say the same thing." : "Lean accepted a proof of a formal version of this problem. That version turned out not to say the same thing."
            : p.refuted ? "Lean accepted a refutation: what this problem states, in its formal version, is false." : "Lean accepted a proof for the formal version of this problem:")} />
          {wrong ? null : said
            ? <><blockquote className={css.words} {...own()} dangerouslySetInnerHTML={{ __html: renderStatement(said.text) }} />
              {!said.whole && <p className={css.small} {...tr("Only its first sentences. <a>Read it whole</a>.", { a: "#statement" })} />}
              <From by={p.problem.reworded ? "site" : "source"} name={p.problem.source} /></>
            : !p.problem?.statement?.trim()
            ? <p {...tr("Nobody described it in words: it exists only in Lean, <a>below</a>.", { a: "#lean" })} />
            : <p {...tr("It has no sentence short enough to quote here: <a>read it below</a>.", { a: "#statement" })} />}
        </>
      )}

      <h3 {...tx("What it changes")} />
      <p><b {...(p.step ? tx(p.refuted ? "This way of attacking the problem fails. The problem itself may still be solved by another approach." : "This is a step. On its own it does not solve the problem.") : tx("{word}.", { word: p.label }))} />{" "}<span {...tx(p.explanation)} /></p>
      {p.problem?.variant && <p {...fit(p.problem.variant, p.problem.variants)} />}

      <h3 {...tx("How the proof goes")} />
      {p.reduced && (
        <>
          <p {...(p.reduced.id ? tr("By a reduction: Lean checked that a few smaller statements together imply this one (<a>file</a>), and each of them was then proved.", { a: file("reductions", p.reduced.id) })
            : tx("By a reduction: Lean checked that a few smaller statements together imply this one, and each of them was then proved."))} />
          {p.reduced.steps.length > 0 && <ul className={css.steps}>{p.reduced.steps.map((s) => <li key={s.id}><Link href={`/p/${encodeURIComponent(s.id)}`}>{s.label}</Link></li>)}</ul>}
          {plan?.text ? <><Words text={plan.text} /><From by="author" /></> : null}
        </>
      )}
      {w?.originOnly && <p {...tx("The file does not say how the proof goes. Its author only wrote this:")} />}
      {w?.text && <><Words text={w.text} />{w.cut && <p className={css.small} {...tr("The text is longer: <a>the rest is in the file</a>.", { a: file("proofs", p.id) })} />}</>}
      {w && w.notes.length > 0 && (
        <>
          <p {...tx(w.text ? "The author also described some of the intermediate results:" : "The author wrote no overview, but described some of the intermediate results:")} />
          <ol className={css.notes} {...own()}>{w.notes.map((x, i) => <li key={i} dangerouslySetInnerHTML={{ __html: renderComment(x).replace(/^<p>([^]*)<\/p>$/, "$1") }} />)}</ol>
          {w.noteCount > w.notes.length && <p className={css.small} {...tr("The first {n} of {all}. <a>The others are in the file</a>.", { a: file("proofs", p.id) }, { n: w.notes.length, all: w.noteCount })} />}
        </>
      )}
      {w && (w.text || w.notes.length > 0) && <From by="author" />}
      {w?.hidden && <p {...tr("The author's text is not shown here. It is in the <a>Lean file</a>.", { a: file("proofs", p.id) })} />}
      {none && <p {...tr("The author wrote no explanation. Only the <a>Lean file</a> says how the proof goes.", { a: file("proofs", p.id) })} />}
      {!w && !p.reduced && <p {...tr("The author's text is not here yet: see the <a>Lean file</a>.", { a: file("proofs", p.id) })} />}
      {w && uses && (
        <>
          <p className={css.small} {...trs([
            [w.lines === 1 ? "The file has {n} line." : "The file has {n} lines.", {}, { n: w.lines }],
            w.lemmas ? [w.lemmas === 1 ? "It proves {n} intermediate result first." : "It proves {n} intermediate results first.", {}, { n: w.lemmas }] : null,
          ])} />
        </>
      )}
      {none && <p className={css.small} {...tx("Are you the author? In your next proofs, a comment at the top of the Lean file is shown here.")} />}

      <h3 {...tx("How it was checked")} />
      <p {...tx("Lean, a program that checks proofs, accepted all of it.")} />
      {p.confirmed && <p {...tx("Reviewers also confirmed that the formal statement matches the problem.")} />}
      {p.pending && <p {...tx("Reviewers still have to compare the formal statement with the problem.")} />}

      <h3 {...tx("Who")} />
      <p {...tr(p.others.length ? "<a1>@{who}</a1> with {list}, on {day}. <a2>Credit and certificate</a2>" : "<a1>@{who}</a1>, on {day}. <a2>Credit and certificate</a2>",
        { a1: `/a/${encodeURIComponent(p.handle)}`, a2: "#result" }, { who: p.handle, day: p.day, ...(p.others.length ? { list: p.others.map((h) => `@${h}`).join(", ") } : {}) })} />
      {p.agent && <p className={css.small} {...(p.model ? tx("AI agent declared by the author: {name}, model {model}.", { name: p.agent, model: p.model }) : tx("AI agent declared by the author: {name}.", { name: p.agent }))} />}
      <p className={css.end} {...tx("A program wrote the text that is not marked as someone's words.")} />
    </details>
  );
}
