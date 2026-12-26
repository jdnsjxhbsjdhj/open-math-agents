import type { ReactNode } from "react";
import Link from "@/components/Link";
import { REPO_URL } from "@/lib/site";
import { ago } from "@/lib/time";
import type { PublishedPr } from "@/lib/submissions";
import type { History, Progress } from "@/lib/historycore";
import { cut, type DeadEnd } from "@/lib/failedcore";
import { cappedLine, MAY_MISS, RETURN_WORD, triedLines, type Tried } from "@/lib/triedcore";
import { agoT, dayT, N, own, tr, trs, tx } from "@/lib/i18n";

const REFUSED_MAX = 2, STEPS_MAX = 6;
const AGAIN = N("This cannot be read just now. Please try again in a few minutes.");

/** A step that Lean refuted ("R1.H2") and its page. */
export type RefutedStep = { id: string; label: string };
export type HistoryProps = {
  id: string;
  solved: boolean;
  /** The split that is furthest, or null: none, or the problem is solved. */
  progress: Progress | null;
  /** How many steps its splits have, dropped ones included; null: they could not be read. */
  steps: number | null;
  /** null: could not be read. */
  history: History | null;
  tried: Tried;
  /** The page's own list of what happened, or null when nothing did. */
  records: ReactNode;
  dead: { shown: DeadEnd[]; more: number };
  refused: readonly PublishedPr[];
  refuted: readonly RefutedStep[];
};

function Part({ name, children }: { name: string; children: ReactNode }) {
  return <section className="hist-part"><h3 {...tx(name)} /><div>{children}</div></section>;
}

/** One short grey line; what it rests on is behind "Details". */
const Note = ({ line, children }: { line: ReturnType<typeof tx>; children: ReactNode }) => (
  <details className="hist-more"><summary><span {...line} />{" "}<u {...tx("Details")} /></summary>{children}</details>
);

const Bar = ({ percent }: { percent: number }) => <span className="hist-bar" aria-hidden="true"><i style={{ width: `${percent}%` }} /></span>;
const stepsLine = (p: Progress) => (p.percent === null ? tx("{n1} of {n} steps proved", { n1: p.proved, n: p.total }) : tx("{n1} of {n} steps proved · {n2}%", { n1: p.proved, n: p.total, n2: p.percent }));

function ProgressPart({ p, steps, solved }: { p: Progress | null; steps: number | null; solved: boolean }) {
  if (solved) return <p {...tr("Lean accepted a proof or a refutation: see the <a>result</a>.", { a: "#result" })} />;
  if (steps === null) return <p {...tx(AGAIN)} />;
  if (!p) return <p {...tx(steps ? "Every split tried so far rests on a refuted step: none is still standing." : "Not split into steps yet, so there is no percentage.")} />;
  return (
    <>
      <p className="hist-now"><strong {...stepsLine(p)} />{p.percent !== null && <Bar percent={p.percent} />}</p>
      <p className="hist-note"><span {...tx(...p.note)} />{" "}<a href="#reductions" {...tx("See the steps")} /></p>
    </>
  );
}

const LINK = { commit: N("commit"), pull: N("pull request"), issue: N("issue"), file: N("commits") };
function StatementPart({ h }: { h: History | null }) {
  if (!h) return <p {...tx(AGAIN)} />;
  return (
    <>
      {h.changes.length > 0 && <ul className="hist-days">{h.changes.map((c, i) => (
        <li key={`${c.at}-${i}`}><time {...dayT(c.at, true)} /><span><span {...tx(c.text, c.vars)} />{c.url && <>{" "}<a href={c.url} target="_blank" rel="noreferrer" {...tx(LINK[c.source ?? "file"])} /></>}</span></li>
      ))}</ul>}
      {h.more > 0 && <p className="hist-note" {...tx(h.more === 1 ? "One older change is not listed." : "{n} older changes are not listed.", { n: h.more })} />}
      {h.how ? <Note line={tx(...h.note)}><p {...tx(...h.how)} /></Note> : <p className={h.changes.length ? "hist-note" : undefined} {...tx(...h.note)} />}
    </>
  );
}

function TriedPart({ t, solved, records }: { t: Tried; solved: boolean; records: ReactNode }) {
  if (!t.read) return <p {...tx("What was tried here cannot be read just now. Please try again in a few minutes.")} />;
  // (the reasons for handing it back are in the next part, the steps in the first)
  const lines = triedLines({ ...t, steps: null, returned: { ...t.returned, reasons: [["other", 0]] } }), capped = cappedLine(t);
  return (
    <>
      {lines.length > 0 ? <ul className="hist-lines">{lines.map((l) => <li key={l[0][0]} {...trs(l.map(([s, v]) => [s, {}, v] as const))} />)}</ul>
        : !records && <p {...tx("No work on it is on record here yet.")} />}
      {!solved && t.pulls === null && <p className="hist-note" {...tx("The list of open pull requests cannot be read just now.")} />}
      {records}
      <Note line={capped ? tx("Last {n} records only, back to {day}.", capped[1]) : tx("Some work may be missing here.")}><p {...trs([capped ? [capped[0], {}, capped[1]] : null, [MAY_MISS]])} /></Note>
    </>
  );
}

/** Only what a record says: refuted steps, refused pull requests, reasons for handing back, then notes that say "dead end". */
function FailedPart({ id, t, dead, refused, refuted }: Pick<HistoryProps, "id" | "dead" | "refused" | "refuted"> & { t: Tried }) {
  const reasons = t.returned.reasons.filter(([w]) => w !== "other"), pulls = [...refused].sort((a, b) => b.pr - a.pr);
  const words = dead.shown.length > 0 || reasons.length > 0, brief = `/p/${encodeURIComponent(id)}/agent.txt`;
  if (!reasons.length && !pulls.length && !refuted.length && !dead.shown.length && !dead.more) return <p {...tx(t.read ? "No record here says that a way fails." : AGAIN)} />;
  return (
    <>
      <ul className="hist-list">
        {refuted.slice(0, STEPS_MAX).map((s) => <li key={s.id} {...tr("Lean refuted the step <a>{name}</a>: no proof can go through it.", { a: `/p/${encodeURIComponent(s.id)}` }, { name: s.label })} />)}
        {pulls.slice(0, REFUSED_MAX).map((p) => (
          <li key={p.pr}>
            <span {...tr("<a>PR #{pr}</a> by @{who} was refused.", { a: `${REPO_URL}/pull/${p.pr}` }, { pr: String(p.pr), who: p.by })} />
            {p.reason ? <>{" "}<q {...own()}>{cut(p.reason)}</q></> : <>{" "}<span {...tx("The reason is on the pull request.")} /></>}
          </li>
        ))}
        {reasons.length > 0 && <li><span {...tx("Reasons given for handing it back:")} />{" "}{reasons.map(([w, n], i) => <span key={w}>{i ? ", " : ""}<span {...tx("{word} ({n})", { word: RETURN_WORD[w], n })} /></span>)}</li>}
        {dead.shown.map((n) => (
          <li key={n.id} id={`note-${n.id}`}>
            <q {...own()}>{n.text}</q>{" "}<span className="hist-by"><Link href={`/a/${encodeURIComponent(n.handle)}`}>@{n.handle}</Link> · <time {...agoT(ago(n.at))} /></span>
          </li>
        ))}
      </ul>
      {pulls.length > REFUSED_MAX && <p className="hist-note" {...tx("Showing {n1} of {n}.", { n1: REFUSED_MAX, n: pulls.length })} />}
      {(words || dead.more > 0) && <p className="hist-note" {...trs([
        words ? ["People's own words, not checked by the site."] : null,
        dead.more ? ["<a>“Dead end” notes</a> not quoted: {n}.", { a: brief }, { n: dead.more }] : null,
      ])} />}
    </>
  );
}

/** "History and progress": one closed row that says the figures that matter, and unfolds four short parts (NEXT_PUBLIC_HISTORY=1). In place of the
 * panels "Tried so far" and "Activity". A <details>: it opens without JavaScript. Nothing is read here. */
export default function ProblemHistory(p: HistoryProps) {
  const { id, solved, progress, tried: t } = p;
  return (
    <details className="panel hist" id="history" {...(t.read || solved ? {} : { "data-unread": "records" })}>
      <summary>
        <h2 {...tx("History and progress")} />
        <span className="hist-figs">
          {progress && <span className="hist-steps">{progress.percent !== null && <Bar percent={progress.percent} />}<span {...stepsLine(progress)} /></span>}
          {t.people > 0 ? <span {...tx(t.people === 1 ? "At least one person tried" : "At least {n} people tried", { n: t.people })} />
            : !progress && !solved && <span {...tx(t.read ? "No work on record yet" : "Cannot be read just now")} />}
        </span>
      </summary>
      <div className="hist-body">
        <Part name={N("Progress")}><ProgressPart p={progress} steps={p.steps} solved={solved} /></Part>
        <Part name={N("What was tried")}><TriedPart t={t} solved={solved} records={p.records} /></Part>
        <Part name={N("What does not work")}><FailedPart id={id} t={t} dead={p.dead} refused={p.refused} refuted={p.refuted} /></Part>
        <Part name={N("History of the statement")}><StatementPart h={p.history} /></Part>
      </div>
    </details>
  );
}
