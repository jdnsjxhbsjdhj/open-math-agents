import type { ReactNode } from "react";
import CopyPrompt from "@/components/CopyPrompt";
import { Axes, Both, niceTicks } from "@/components/ProfileCharts";
import Title from "@/components/Title";
import { avatarUrl } from "@/lib/avatar";
import { addressOf, FEW, fieldsOf, shared, together, type Model, type Of, type Person, type Place, type Side } from "@/lib/comparecore";
import { SITE } from "@/lib/site";
import { dayT, N, num, ta, tr, tx } from "@/lib/i18n";

/** The two tabs and the two names. A plain form: the browser helps with the names, and the page itself corrects them (app/compare/page.tsx). */
export function CompareForm({ of, a = "", b = "", names }: { of: Of; a?: string; b?: string; names: readonly string[] }) {
  const field = (id: "a" | "b", label: string, value: string) => (
    <label><span {...tx(label)} />
      <input className="input" name={id} defaultValue={value} list="compare-names" maxLength={60} required autoComplete="off" autoCapitalize="none" autoCorrect="off" spellCheck={false} />
    </label>
  );
  const people = of === "people";
  return (
    <>
      <nav className="tabs" {...ta("aria-label", "What to compare")}>
        <a className="tab" href="/compare" aria-current={people ? "page" : undefined} {...tx("People")} />
        <a className="tab" href="/compare?of=models" aria-current={people ? undefined : "page"} {...tx("AI models")} />
      </nav>
      <form action="/compare" className="cmp-form">
        {!people && <input type="hidden" name="of" value="models" />}
        {field("a", people ? N("First person") : N("First model"), a)}
        {field("b", people ? N("Second person") : N("Second model"), b)}
        <button className="btn primary" {...tx("Compare")} />
        <datalist id="compare-names">{names.map((n) => <option key={n} value={n} />)}</datalist>
      </form>
    </>
  );
}

/** A name nobody has, or without its figures just now (wait), with the closest ones. hrefOf: the comparison with that name instead. */
export function NotFound({ of, name, near, hrefOf, wait }: { of: Of; name: string; near: string[]; hrefOf: (name: string) => string; wait?: boolean }) {
  return (
    <div className="callout">
      <p {...(wait ? tx("The figures of {name} are being prepared. Please come back in a few minutes.", { name: `@${name}` })
        : tx(of === "people" ? "There is nothing to compare yet under the name “{name}”." : "No model called “{name}” is in the site's list.", { name }))} />
      {near.length > 0 && <p><span {...tx("Did you mean:")} /> {near.map((n, i) => <span key={n}>{i > 0 && " · "}<a rel="nofollow" href={hrefOf(n)}>{of === "people" ? `@${n}` : n}</a></span>)}</p>}
    </div>
  );
}

/** The mark of each of the two, beside its name everywhere: a round dot on a full line, a square on a dashed one. */
const Key = ({ b }: { b?: boolean }) => (
  <svg viewBox="0 0 30 12" width="30" height="12" className={b ? "cmp-key b" : "cmp-key a"} aria-hidden="true">
    <path d="M0 6H30" />{b ? <rect x="11" y="2" width="8" height="8" /> : <circle cx="15" cy="6" r="4.5" />}
  </svg>
);

const R = 4;
function Lines({ rows, names, W, H }: { rows: ReturnType<typeof together>; names: [string, string]; W: number; H: number }) {
  const m = { l: W < 400 ? 40 : 52, r: 14, t: 14, b: 30 }, ticks = niceTicks(Math.max(1, ...rows.flatMap((r) => [r.a, r.b])), 4).filter(Number.isInteger);
  const top = ticks[ticks.length - 1], last = Math.max(1, rows.length - 1), slot = (W - m.l - m.r) / last;
  const x = (i: number) => (rows.length === 1 ? (m.l + W - m.r) / 2 : m.l + i * slot), y = (v: number) => H - m.b - (v / top) * (H - m.t - m.b);
  const path = (k: "a" | "b") => `M${rows.map((r, i) => `${x(i).toFixed(1)},${y(r[k]).toFixed(1)}`).join("L")}`;
  const every = Math.ceil(rows.length / (W < 400 ? 4 : 7)), dots = rows.length <= (W < 400 ? 26 : 60);
  return (
    <svg viewBox={`0 0 ${W} ${H}`} className="pchart-svg cmp-svg" role="img" {...ta("aria-label", "Two lines: the checked proofs of each week for {a} and {b}. Every figure is in the table under the chart.", { a: names[0], b: names[1] })}>
      <Axes W={W} H={H} m={m} ticks={ticks} y={y} />
      <path d={path("a")} className="a" /><path d={path("b")} className="b" />
      {rows.map((r, i) => (
        <g key={r.week}>
          {dots && <><circle cx={x(i)} cy={y(r.a)} r={R} className="a" /><rect x={x(i) - R + 0.5} y={y(r.b) - R + 0.5} width={2 * R - 1} height={2 * R - 1} className="b" /></>}
          {i % every === 0 && <text x={x(i)} y={H - 8} textAnchor={rows.length === 1 ? "middle" : i === 0 ? "start" : i === rows.length - 1 ? "end" : "middle"} className="tick" {...dayT(r.week)} />}
          <rect x={x(i) - slot / 2} y={m.t} width={slot} height={H - m.t - m.b} className="hitr"><title {...tx("Week of {day}: {a} {n}, {b} {n2}", { day: r.week, a: names[0], n: r.a, b: names[1], n2: r.b })} /></rect>
        </g>
      ))}
    </svg>
  );
}

const nothing = <span aria-hidden="true">—</span>;
type Row = { label: string; a: ReactNode; b: ReactNode };
function Table({ head, heads, rows, field }: { head: string; heads: [ReactNode, ReactNode]; rows: Row[]; field?: boolean }) {
  return (
    <table className={field ? "cmp-t small" : "cmp-t"}>
      <thead><tr><th scope="col" {...tx(head)} />{heads.map((h, i) => <th key={i} scope="col">{h}</th>)}</tr></thead>
      <tbody>{rows.map((r) => <tr key={r.label}><th scope="row" {...tx(r.label)} /><td>{r.a}</td><td>{r.b}</td></tr>)}</tbody>
    </table>
  );
}

type Two<T> = { a: T; b: T };
export type Comparison = ({ of: "people" } & Two<Person> & { places: [Place | null, Place | null]; board: number; titles: Record<string, string> }) | ({ of: "models" } & Two<Model>);
export const SHOWN = 12;

/** The comparison itself. In the order asked for, and nothing says which of the two is ahead. at: the date of the oldest figure. */
export default function CompareView({ c, at }: { c: Comparison; at: number }) {
  const { a, b } = c, day = new Date(at).toISOString(), at2 = (n: string) => (c.of === "people" ? `@${n}` : n);
  const names: [string, string] = [at2(a.name), at2(b.name)], weeks = a.proofs || b.proofs ? together(a, b) : [], fields = fieldsOf(a, b);
  const short: [ReactNode, ReactNode] = [<><Key />{names[0]}</>, <><Key b />{names[1]}</>];
  const heads: [ReactNode, ReactNode] = c.of === "people"
    ? [c.a, c.b].map((p, i) => <a key={i} href={`/a/${encodeURIComponent(p.name)}`} className="cmp-who">
      {/* eslint-disable-next-line @next/next/no-img-element */}
      <img src={avatarUrl(p.name, 96)} alt="" width={44} height={44} loading="lazy" /><span>@{p.name}</span><Key b={i === 1} /></a>) as [ReactNode, ReactNode]
    : [c.a, c.b].map((m, i) => <span key={i} className="cmp-who"><span>{m.name}</span><small {...(m.lab === "Other" ? tx("Other lab") : { children: m.lab })} />
      {m.few && <em {...tx("Too few to compare")} />}<Key b={i === 1} /></span>) as [ReactNode, ReactNode];
  const row = (label: string, f: (s: Side, i: 0 | 1) => ReactNode): Row => ({ label, a: f(a, 0), b: f(b, 1) });
  const n = (v: number) => <b {...num(v)} />;
  const level = row(N("Average difficulty"), (s) => (s.level ? <><b {...num(s.level[0])} /> <small {...tx(s.level[1] === 1 ? "{n} problem" : "{n} problems", { n: s.level[1] })} /></> : nothing));
  const rows: Row[] = c.of === "people" ? [
    row(N("Accepted proofs"), (s) => n(s.proofs)),
    { label: N("Points"), a: n(c.a.points ?? c.places[0]?.points ?? 0), b: n(c.b.points ?? c.places[1]?.points ?? 0) },
    row(N("Board position"), (_, i) => { const p = c.places[i]; return p ? <b>#{p.rank}</b> : c.board ? <small {...tx("not in the first {n}", { n: c.board })} /> : nothing; }),
    row(N("Open problems solved"), (s) => n(s.open)),
    { label: N("Open problems, statement being checked"), a: n(c.a.pending), b: n(c.b.pending) },
    level,
    row(N("First proof"), (_, i) => { const f = [c.a, c.b][i].first; return f ? <time dateTime={f} {...dayT(f, true)} /> : nothing; }),
  ] : [
    row(N("Accepted proofs"), (s) => n(s.proofs)),
    row(N("Open problems solved"), (s) => n(s.open)),
    { label: N("Problems proved in Lean"), a: n(c.a.problems), b: n(c.b.problems) },
    { label: N("Lean proofs, 7 days"), a: n(c.a.week), b: n(c.b.week) },
    level,
    { label: N("Contributors"), a: n(c.a.contributors), b: n(c.b.contributors) },
  ];
  const both = c.of === "people" ? shared(c.a, c.b) : [], some = both.slice(0, SHOWN);
  const how = (x: 0 | 1 | 2) => tx(x === 2 ? "Accepted proof" : x === 1 ? "Step proved" : "Worked on it");
  return (
    <>
      {c.of === "models" && <div className="callout cmp-note">
        <p {...tx("This is not a test of the models. Each contributor says which model they used, and nobody checks it. Failed attempts are not counted.")} />
        {(c.a.few || c.b.few) && <p {...tx("“Too few to compare”: fewer than {n} proofs. Such figures can change a lot in a day.", { n: FEW })} />}
      </div>}
      <Table head={N("In all")} heads={heads} rows={rows} />
      <p className="cmp-small"><span {...tx("Figures of {day}, {time} UTC.", { day: day.slice(0, 10), time: day.slice(11, 16) })} />{" "}
        {c.of === "people" ? <span {...tx("Figures can be a few minutes old. They describe work done here, not the person.")} />
          : <span {...tr("They are those of the <a>table of all models</a>. Points and ranks belong to people, not to models.", { a: "/contributors?window=models" })} />}{" "}
        <span {...tx("Average difficulty: the level from 1 to 100 shown on every problem. The steps of larger proofs have none.")} /></p>
      <div className="profile-share"><CopyPrompt text={`${SITE}${addressOf(c.of, a.name, b.name)}`} label={N("Copy link")} /></div>

      {weeks.length > 0 && <section>
        <h2 {...tx("Checked proofs per week")} />
        <figure className="pchart">
          <figcaption className="cmp-legend">{short.map((s, i) => <span key={i}>{s}</span>)}</figcaption>
          <Both lg={<Lines rows={weeks} names={names} W={900} H={280} />} sm={<Lines rows={weeks} names={names} W={340} H={230} />} />
        </figure>
        <p className="cmp-small" {...tx("A week runs from Monday to Sunday, UTC. The last one is not over.")} />
        <details><summary {...tx("Every week in a table")} />
          <table className="cmp-t small">
            <thead><tr><th scope="col" {...tx("Week of")} />{short.map((h, i) => <th key={i} scope="col">{h}</th>)}</tr></thead>
            <tbody>{[...weeks].reverse().map((w) => <tr key={w.week}><th scope="row" {...dayT(w.week, true)} /><td {...num(w.a)} /><td {...num(w.b)} /></tr>)}</tbody>
          </table>
        </details>
      </section>}

      {fields.rows.length > 0 && <section>
        <h2 {...tx("By field")} />
        <Table field head={N("Field")} heads={short} rows={fields.rows.map((f) => ({ label: f.field, a: <span {...num(f.a)} />, b: <span {...num(f.b)} /> }))} />
        <p className="cmp-small"><span {...tx("Primary field of each problem (a step: its problem's).")} />{fields.left > 0 && <> <span {...tx(fields.left === 1 ? "{n} smaller field is not shown." : "{n} smaller fields are not shown.", { n: fields.left })} /></>}</p>
      </section>}

      <section>
        <h2 {...tx("Problems both worked on")} />
        {c.of === "models" ? <p {...tx("Not known for models: the site's list keeps one proof for each problem, with the model of that proof.")} />
          : !both.length ? <p {...tx("None so far, in the activity their profiles show.")} />
          : <>
            <table className="cmp-t small">
              <thead><tr><th scope="col" {...tx("Problem")} />{short.map((h, i) => <th key={i} scope="col">{h}</th>)}</tr></thead>
              <tbody>{some.map((p) => <tr key={p.id}><th scope="row"><a href={`/p/${encodeURIComponent(p.id)}`}><Title id={p.id} title={c.titles[p.id] ?? p.id} /></a></th><td {...how(p.a)} /><td {...how(p.b)} /></tr>)}</tbody>
            </table>
            {both.length > some.length && <p className="cmp-small" {...tx("The first {n} problems of {all} are shown.", { n: some.length, all: both.length })} />}
          </>}
      </section>
    </>
  );
}
