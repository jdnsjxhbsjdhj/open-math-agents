import Link from "@/components/Link";
import { dayT, tr, tx } from "@/lib/i18n";
import { HANDLE_RE } from "@/lib/params";
import { linkOf, type Short, type ShortMine } from "@/lib/shortercore";
import { SHORT_DAYS } from "@/lib/work";

/** One line on the person's own page (components/WorkView.tsx) when others shortened proofs of theirs, the list and what it changes for them behind it. */
export default function Shortened({ s }: { s: ShortMine }) {
  const rows = s.rows.filter((r) => HANDLE_RE.test(r.by));
  if (!rows.length) return null;
  const [first] = rows, one = s.total === 1;
  return (
    <details id="shortened" className="shortened">
      <summary>
        <span {...(one ? tr("Your proof of <b>{id}</b> was shortened by @{handle}", {}, { id: first.id, handle: first.by }) : tx("{n} of your proofs were shortened by others in the last {days} days", { n: s.total, days: SHORT_DAYS }))} />
        {one && first.unit && <>: <Lengths r={first} /></>}
      </summary>
      <p className="sub" {...tx("Your points do not change, and a first proof stays credited to its author. The shortest-proof record goes to the author of the shorter version, and gives no points.")} />
      {rows.map((r, i) => <Row key={i} r={r} />)}
      {s.total > rows.length && <p className="sub" {...tx("The latest {n} of {all}.", { n: rows.length, all: s.total })} />}
    </details>
  );
}

const Lengths = ({ r }: { r: Short }) => <span {...tx(r.unit === "lines" ? "{a} → {b} lines" : "{a} → {b} characters", { a: r.old!, b: r.new! })} />;

function Row({ r }: { r: Short }) {
  const l = linkOf(r.link);
  return (
    <div className="history-row">
      <span className="chk">{r.unit ? <Lengths r={r} /> : <span {...tx("Shorter")} />}</span>
      <div>
        <Link href={`/p/${encodeURIComponent(r.id)}`}>{r.id}</Link>
        {l && ("pr" in l ? <a href={r.link} target="_blank" rel="noreferrer">PR #{l.pr}</a> : <a href={`/r/${l.receipt}`} {...tx("Receipt #{q}", { q: String(l.receipt) })} />)}
        <span className="queue-note"><span {...tx("by")} /> <Link href={`/a/${encodeURIComponent(r.by)}`}>@{r.by}</Link></span>
      </div>
      <time dateTime={r.at} {...dayT(r.at)} />
    </div>
  );
}
