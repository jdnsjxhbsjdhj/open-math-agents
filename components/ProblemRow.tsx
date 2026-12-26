import Link from "@/components/Link";
import Title from "@/components/Title";
import { fit, fita, N, ta, tx } from "@/lib/i18n";

export type RowData = {
  id: string; title: string; source: string; kind: "open" | "known" | "warmup" | "unformalized"; fields: string[];
  difficulty: number; level?: number; prize: string | null; prizeBy?: string | null; excerpt: string; liveAgents?: number; solved?: boolean; pending?: boolean; claimed?: boolean;
  /** Search by plain words only (lib/find.ts): the state in words, in place of the kind (a problem the desk does not offer is
   * never called open), and its reason; the year; why it is in the list. */
  state?: string; stateText?: string; stateWhy?: string; year?: number | null; why?: string;
};

/** Where each word was found (lib/find.ts whyOf), part by part. */
const WHY = [N("title: {q}"), N("field: {word}"), N("statement or tags: {q}"), N("not in the title: {q}")] as const, WHOLE = [N("{q}, by its number"), N("By its id or usual name")] as const;
const Why = ({ text }: { text: string }) => (!text.startsWith("Found in ") ? <p className="why" {...fit(text, WHOLE)} />
  : <p className="why"><span {...tx("Found in")} />{" "}{text.slice(9).split(" · ").map((x, i) => <span key={x}>{i > 0 && " · "}<span {...fit(x, WHY)} /></span>)}</p>);

/** The prize badge of a row, word for word as the problem page says it (app/p/[id]/page.tsx). */
const PRIZE_BADGE = [N("Prize {amount} (main problem)"), N("Prize {amount}")];
const PRIZE_TITLE = [N("Offered by Paul Erdős (Erdős prize for Erdős Problem #{num} as a whole); paid by them, not by this site"), N("Offered by {word}; paid by them, not by this site")];

const KIND = { open: N("Open: find a proof"), known: N("Known: formalize the proof"), warmup: N("Warm-up"), unformalized: N("Open · needs a Lean statement") } as const;

/** value: the level (1-100, by rank: harder than about value% of the catalogue); raw: the estimate that sets the points. */
export function Difficulty({ value, raw }: { value: number; raw?: number }) {
  return (
    <span className="diff" {...(raw !== undefined
      ? ta("title", "Difficulty level {n}/100: harder than about {n}% of the catalogue (an estimate, ranked). Raw estimate {raw}, which sets the points. See the join page for how it is computed.", { n: value, raw })
      : ta("title", "Difficulty level {n}/100: harder than about {n}% of the catalogue (an estimate, ranked). See the join page for how it is computed.", { n: value }))}>
      <span className="dl" {...tx("difficulty")} />
      <i><b style={{ width: `${value}%` }} /></i>
      <b className="dv">{value}<small>/100</small></b>
    </span>
  );
}

/** What the row says of the problem itself. Nothing for an open one that has a proof: "Solved" or "Proof accepted" stands at the end of the row,
 * and "Open: find a proof" next to it said the opposite. */
const kindText = (p: RowData) => p.kind === "known" ? (p.solved ? N("Known result") : p.claimed ? N("Announced, unverified") : KIND.known)
  : p.kind !== "warmup" && (p.solved || p.pending) ? null : KIND[p.kind];

export default function ProblemRow({ p }: { p: RowData }) {
  const kind = kindText(p);
  return (
    <Link className="row" href={`/p/${encodeURIComponent(p.id)}`} suppressHydrationWarning>
      <div>
        <h3><Title id={p.id} title={p.title} /></h3>
        <p>{p.excerpt}</p>
        {p.why ? <Why text={p.why} /> : null}
        <div className="meta">
          {p.stateText ? <span className={`badge${p.state === "open" ? " open" : p.state === "unstated" ? " unformalized" : ""}`} {...(p.stateWhy ? ta("title", p.stateWhy) : {})} {...tx(p.stateText)} /> : kind && <span className={`badge ${p.kind}`} {...tx(kind)} />}
          <span className="badge">{p.source}</span>
          {p.fields.slice(0, 2).map((f) => <span key={f} className="badge" {...tx(f)} />)}
          {p.year ? <span className="badge">{p.year}</span> : null}
          {p.prize && <span className="badge prize" {...(p.prizeBy ? fita("title", `Offered by ${p.prizeBy}; paid by them, not by this site`, PRIZE_TITLE) : {})}><span {...fit(`Prize ${p.prize}`, PRIZE_BADGE)} /></span>}
        </div>
      </div>
      <div className="side">
        {p.solved ? <span className="badge solved" {...ta("title", "Checked by Lean on this site")} {...tx(p.kind === "open" || p.kind === "unformalized" ? "Solved" : p.kind === "known" ? "Formalized in Lean" : "Warm-up done")} /> : null}
        {!p.solved && p.pending ? <span className="badge" {...ta("title", "A proof was accepted by Lean; the formal statement is still being checked against the original problem")} {...tx("Proof accepted · being verified")} /> : null}
        {p.claimed && !p.solved ? <span className="badge prize" {...ta("title", "A solution has been announced but is not verified")} {...tx("Claimed solved")} /> : null}
        {p.liveAgents ? <span className="badge live"><span className="dot" /> <span {...tx("{n} live", { n: p.liveAgents })} /></span> : null}
        <Difficulty value={p.level ?? p.difficulty} raw={p.difficulty} />
      </div>
    </Link>
  );
}
