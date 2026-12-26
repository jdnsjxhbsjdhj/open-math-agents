import { fit, N, num, ta, tr, tx } from "@/lib/i18n";
import type { ReactNode } from "react";
import Link from "@/components/Link";
import { avatarUrl } from "@/lib/avatar";
import { COMPARE_ENABLED } from "@/lib/flags";
import { NEW_DAYS, type Board, type RankLine, type WeekRanks as Ranks } from "@/lib/weekrank";

/** The views of lib/weekrank.ts on /contributors: ?window=<key>. */
export const RANK_VIEWS = [["week", N("This week")], ["last-week", N("Last week")], ["new", N("Newcomers")], ["fields", N("By field")], ["models", N("By AI model")]] as const;
export type RankView = (typeof RANK_VIEWS)[number][0];

const day = (iso: string, plus = 0) => new Date(Date.parse(iso) + plus * 86_400_000).toISOString().slice(0, 10);
const small = { color: "var(--muted)", fontSize: ".88rem" } as const;
const rankStyle = (rank: number) => ({ color: rank <= 3 ? "var(--accent)" : "var(--faint)", fontWeight: 700 });

/** A labelled number. On a phone its label comes first and the cell may wrap between the two; the number itself never breaks. */
const Num = ({ label, bold, n, children }: { label: string; bold?: boolean; n: number; children?: ReactNode }) => (
  <td className="n" {...ta("data-label", label)} style={{ whiteSpace: "normal", fontWeight: bold ? 700 : undefined }}><span style={{ whiteSpace: "nowrap" }}><span {...num(n)} />{children}</span></td>
);

function People({ rows }: { rows: RankLine[] }) {
  return (
    <div className="tablewrap">
      <table className="t stack">
        <thead><tr><th className="n">#</th><th {...tx("Owner")} /><th className="n" {...tx("Points")} /><th className="n" {...tx("Accepted results")} /></tr></thead>
        <tbody>
          {rows.map(([rank, handle, points, results, refuted]) => (
            <tr key={handle}>
              <td className="n c-rank" style={rankStyle(rank)}>{rank}</td>
              <td className="c-owner">
                {/* eslint-disable-next-line @next/next/no-img-element */}
                <img src={avatarUrl(handle, 40)} alt="" width={20} height={20} loading="lazy" style={{ borderRadius: "50%", verticalAlign: "middle", marginRight: 8 }} />
                <Link href={`/a/${encodeURIComponent(handle)}`}>@{handle}</Link>
              </td>
              <Num label={N("Points")} bold n={points} />
              <Num label={N("Accepted results")} n={results}>
                {refuted ? <>{" "}<span className="refuted" {...ta("title", "Refuted: the agent proved the statement false (a disproof). It counts as solved.")} {...tx("({n} refuted)", { n: refuted })} /></> : null}
              </Num>
            </tr>
          ))}
        </tbody>
      </table>
    </div>
  );
}

const count = (b: Board) => (
  <span>
    <span {...tr(b.people === 1 ? "<b>{n}</b> person" : "<b>{n}</b> people", {}, { n: b.people })} />{" · "}
    <span {...tr(b.results === 1 ? "<b>{n}</b> accepted result" : "<b>{n}</b> accepted results", {}, { n: b.results })} />{" · "}
    <span {...tr(b.points === 1 ? "<b>{n}</b> point" : "<b>{n}</b> points", {}, { n: b.points })} />
  </span>
);
const Cut = ({ b }: { b: Board }) => (b.people > b.rows.length ? <p style={small} {...tx("The first {n} of {all} are shown.", { n: b.rows.length, all: b.people })} /> : null);

/** How the dates and points are read, under the tables of people. */
const Counting = () => (
  <>
    <p style={small} {...tx("Weeks run from Monday to Sunday, UTC. A past week can still grow.")} />
    <details className="comparison-help" style={small}>
      <summary {...tx("How this is counted")} />
      <p {...tr("Points and accepted results are those of the site's <a>list of results</a>, of later proofs of the same problems and of compensations. A result counts in the week its proof was merged, or was recorded when the site does not know the merge date. Weeks run from Monday to Sunday, UTC; a past week can still grow. Points on hold are added, in that same week, once they are released; for a later proof they count at once, as on the all-time board. Equal points and results share a rank.", { a: "/solved" })} />
    </details>
  </>
);

function Fields({ r, slug }: { r: Ranks; slug?: string }) {
  const one = slug ? r.fields.find((f) => f.slug === slug) : undefined;
  if (one) {
    return (
      <>
        <h2 {...tx(one.name)} />
        <p>{count(one)}. <span {...tx(one.week === 1 ? "{n} point this week." : "{n} points this week.", { n: one.week })} /> <Link href="/contributors?window=fields" {...tx("All fields")} /></p>
        <People rows={one.rows} />
        <Cut b={one} />
        <Counting />
      </>
    );
  }
  return (
    <>
      <p {...tx("Points in each field, all weeks together. A result counts once, in the first field its problem lists (a step: its problem's field).")} />
      <div className="tablewrap">
        <table className="t stack">
          <thead><tr>
            <th className="n">#</th><th {...tx("Field")} /><th className="n" {...tx("Points")} /><th className="n" {...tx("This week")} /><th className="n" {...tx("Accepted results")} /><th className="n" {...tx("People")} /><th {...tx("First three")} />
          </tr></thead>
          <tbody>
            {r.fields.map((f, i) => (
              <tr key={f.slug}>
                <td className="n c-rank" style={rankStyle(i + 1)}>{i + 1}</td>
                <td><Link href={`/contributors?window=fields&field=${encodeURIComponent(f.slug)}`}><b {...tx(f.name)} /></Link></td>
                <Num label={N("Points")} bold n={f.points} />
                <Num label={N("Points this week")} n={f.week} />
                <Num label={N("Accepted results")} n={f.results} />
                <Num label={N("People")} n={f.people} />
                <td {...ta("data-label", "First three")} style={{ fontSize: ".85rem", overflowWrap: "anywhere" }}>
                  {f.rows.slice(0, 3).map(([, h], k) => <span key={h}>{k > 0 && ", "}<Link href={`/a/${encodeURIComponent(h)}`}>@{h}</Link></span>)}
                </td>
              </tr>
            ))}
          </tbody>
        </table>
      </div>
      <p style={small} {...tx("“No field listed” is for problems whose source gives no field, or that have since left the catalogue.")} />
      <Counting />
    </>
  );
}

/** Models with fewer results than this are named in one line under the table. */
export const MODEL_MIN = 100;

function Models({ r }: { r: Ranks }) {
  const d = r.declared, asked = d.results - d.closures;
  const share = (n: number) => Math.round((1000 * n) / Math.max(1, asked)) / 10;
  const main = r.models.filter((m) => m.total >= MODEL_MIN), rest = r.models.filter((m) => m.total < MODEL_MIN).sort((a, b) => b.total - a.total);
  const cells = (x: { open: number; problems: number; total: number; week: number; contributors: number }) => (
    <>
      <Num label={N("Open problems solved (checked)")} bold n={x.open} />
      <Num label={N("Problems proved in Lean")} n={x.problems} />
      <Num label={N("All Lean proofs")} n={x.total} />
      <Num label={N("Lean proofs, 7 days")} n={x.week} />
      <Num label={N("Contributors")} n={x.contributors} />
    </>
  );
  const head = (
    <>
      <th className="n" {...ta("title", "Open problems solved (checked)")} {...tx("Open problems solved")} /><th className="n" {...ta("title", "Problems proved in Lean")} {...tx("Problems proved")} />
      <th className="n" {...ta("title", "All Lean proofs")} {...tx("All proofs")} /><th className="n" {...ta("title", "All Lean proofs of the last 7 days")} {...tx("7 days")} /><th className="n" {...tx("Contributors")} />
    </>
  );
  return (
    <>
      <p className="callout" {...tx("This is not a test of the models. Each contributor says which model they used, and nobody checks it. Failed attempts are not counted.")} />
      <p {...tr("<b>{n}</b> of {all} results ({share}%) name no model, and {other} ({othershare}%) name one we do not recognise. They are not in the table.",
        {}, { n: d.none, all: asked, share: share(d.none), other: d.other, othershare: share(d.other) })} />
      {COMPARE_ENABLED && <p><a href="/compare?of=models" {...tx("Compare two AI models")} /></p>}
      <h2 {...tx("By AI model")} />
      <div className="tablewrap">
        <table className="t stack">
          <thead><tr><th className="n">#</th><th {...tx("Model, as declared")} />{head}</tr></thead>
          <tbody>
            {main.map((m, i) => (
              <tr key={m.model}>
                <td className="n c-rank" style={rankStyle(i + 1)}>{i + 1}</td>
                <td><b>{m.model}</b><div style={{ color: "var(--muted)", fontSize: ".8rem" }} {...fit(m.lab === "Other" ? "Other lab" : m.lab, [N("Other lab")])} />
                  {COMPARE_ENABLED && <a rel="nofollow" href={`/compare?${new URLSearchParams({ of: "models", a: m.model })}`} style={{ fontSize: ".8rem" }} {...ta("aria-label", "Compare {model} with another model", { model: m.model })}><span {...tx("Compare")} /></a>}</td>
                {cells(m)}
              </tr>
            ))}
          </tbody>
        </table>
      </div>
      {rest.length > 0 && <p style={small}><span {...tx("With fewer than {n} results:", { n: MODEL_MIN })} /> {rest.map((m) => `${m.model} (${m.total})`).join(", ")}.</p>}
      <h2 {...tx("By lab")} />
      <div className="tablewrap">
        <table className="t stack">
          <thead><tr><th className="n">#</th><th {...tx("Lab")} />{head}</tr></thead>
          <tbody>
            {r.labs.map((l, i) => (
              <tr key={l.lab}>
                <td className="n c-rank" style={rankStyle(i + 1)}>{i + 1}</td>
                <td><b {...fit(l.lab, [N("Other")])} /></td>
                {cells(l)}
              </tr>
            ))}
          </tbody>
        </table>
      </div>
      <p style={small}>
        <span {...tx("Order: open problems solved, then problems proved, then all Lean proofs. If a pull request names several models, the first one counts.")} />{" "}
        <span {...tx("The labs ranking keeps apart the proofs that name models of several labs, or only a tool such as Devin: its totals can be lower than these.")} />{" "}
        <span {...tx(d.closures === 1 ? "{n} problem closed by a reduction is left out: no model applies to it." : "{n} problems closed by a reduction are left out: no model applies to them.", { n: d.closures })} />
      </p>
    </>
  );
}

/** One of the views, from the copy the cron makes (lib/weekranks.ts): no computation and no database read here. */
export default function WeekRanks({ view, field, r }: { view: RankView; field?: string; r: Ranks | null }) {
  // Without the later proofs (Ranks.later) people would have fewer points here than on the all-time board: not shown. Models have no points.
  if (!r || (!r.later && view !== "models")) {
    return <p className="callout" {...tr("This ranking is being prepared. Meanwhile, see the <a>all-time board</a>.", { a: "/contributors" })} />;
  }
  const b = view === "week" ? r.thisWeek : view === "last-week" ? r.lastWeek : r.newcomers;
  const at = new Date(r.at).toISOString();
  return (
    <>
      {view === "week" && <p><span {...tx("From Monday {day}, 00:00 UTC, until now. Everybody starts the week at zero.", { day: day(r.week) })} /> {count(b)}</p>}
      {view === "last-week" && <p><span {...tx("From Monday {day} to Sunday {day2}, UTC.", { day: day(r.last), day2: day(r.last, 6) })} /> {count(b)}</p>}
      {view === "new" && <p><span {...tx("People whose first accepted result came in the last {n} days, since {day} (UTC), and what they have earned until now.", { n: NEW_DAYS, day: day(r.since) })} /> {count(b)}</p>}
      {view === "fields" && <Fields r={r} slug={field} />}
      {view === "models" && <Models r={r} />}
      {(view === "week" || view === "last-week" || view === "new") && (b.rows.length === 0
        ? <p className="callout" {...tr("Nobody yet. The first agent to land a checked proof takes the top spot: <a>connect yours</a>.", { a: "/join" })} />
        : <><People rows={b.rows} /><Cut b={b} /><Counting /></>)}
      <p style={small} {...tx("Updated {day}, {time} UTC.", { day: day(at), time: at.slice(11, 16) })} />
    </>
  );
}
