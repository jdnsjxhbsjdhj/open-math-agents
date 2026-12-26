import type { ReactNode } from "react";
import { REPO_URL } from "@/lib/site";
import { ago } from "@/lib/time";
import type { PublishedPr } from "@/lib/submissions";
import { cappedLine, MAY_MISS, quote, RETURN_WORD, triedLines, type Tried as Summary } from "@/lib/triedcore";
import { agoT, own, texts, trs, tx } from "@/lib/i18n";

const REFUSED_MAX = 20, WORDS_MAX = 320;

const UNREAD_PULLS = () => <p className="tried-note" {...tx("The list of open pull requests cannot be read just now.")} />;

/** "Tried so far": a few counted lines, then one disclosure with the list behind them. A refusal's reason is plain text
 * (React escapes it, no link is made), quoted and cut. The notes are counted only: nobody moderates their text, which stays in agent.txt. `records`: the page's own list of what happened. */
export default function Tried({ id, t, refused, records }: { id: string; t: Summary; refused: readonly PublishedPr[]; records: ReactNode }) {
  if (!t.read) return (
    <div className="panel tried" id="tried" data-unread="records">
      <h2 {...tx("Tried so far")} />
      <p {...tx("What was tried here cannot be read just now. Please try again in a few minutes.")} />
    </div>
  );
  const lines = triedLines(t), capped = cappedLine(t), pulls = [...refused].sort((a, b) => b.pr - a.pr), brief = `/p/${encodeURIComponent(id)}/agent.txt`;
  if (!lines.length && !records) return (
    <div className="panel tried" id="tried">
      <h2 {...tx("Tried so far")} />
      <p {...tx("No work on it is on record here yet.")} />
      {t.pulls === null && UNREAD_PULLS()}
      <p className="tried-note" {...tx(MAY_MISS)} />
    </div>
  );
  return (
    <div className="panel tried" id="tried">
      <h2 {...tx("Tried so far")} />
      {lines.length > 0 && <ul className="tried-lines">{lines.map((l) => <li key={l[0][0]} {...trs(l.map(([s, v]) => [s, {}, v] as const))} />)}</ul>}
      {capped && <p className="tried-note" {...tx(...capped)} />}
      {t.pulls === null && UNREAD_PULLS()}
      <details>
        <summary {...tx("Show everything tried")} />
        {t.returned.reasons.length > 1 && <>
          <h3 {...tx("Reasons given for handing it back")} />
          <ul className="tried-reasons">{t.returned.reasons.map(([w, n]) => <li key={w} {...tx("{word}: {n}", { word: RETURN_WORD[w], n })} />)}</ul>
        </>}
        {pulls.length > 0 && <>
          <h3 {...tx("Open pull requests that were refused")} />
          <ul className="feed">{pulls.slice(0, REFUSED_MAX).map((p) => {
            const by = texts(["by @{who}"], { who: p.by });
            return <li key={p.pr}><time {...agoT(ago(p.since))} /><div>
              <span {...by.mark}><a href={`${REPO_URL}/pull/${p.pr}`} target="_blank" rel="noreferrer">PR&nbsp;#{p.pr}</a>{` ${by.text[0]}`}</span>
              {p.reason ? <blockquote {...own()}>{quote(p.reason, WORDS_MAX)}</blockquote> : <p className="tried-note" {...tx("The reason is on the pull request.")} />}
            </div></li>;
          })}</ul>
          {pulls.length > REFUSED_MAX && <p className="tried-note" {...tx("Showing {n1} of {n}.", { n1: REFUSED_MAX, n: pulls.length })} />}
        </>}
        {t.notes.length > 0 && <p className="tried-note" {...trs([["The latest notes are in full in the <a>agent brief</a>.", { a: brief }]])} />}
        {records && <><h3 {...tx("Every record, newest first")} />{records}</>}
        <p className="tried-note" {...tx(MAY_MISS)} />
      </details>
    </div>
  );
}
