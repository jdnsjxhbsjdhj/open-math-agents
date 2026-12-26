import AsOf from "@/components/AsOf";
import { solvedIds } from "@/lib/solved-index";
import Link from "@/components/Link";
import PageTabs from "@/components/PageTabs";
import { sourceProblems, SOURCES, tally, getProblem } from "@/lib/catalog";
import { outcomeOf } from "@/lib/outcome";
import { getLiveMap, getStatsKept, getGraveyard, getStepRows, statsAsOf } from "@/lib/db";
import { refutedReductions, stepOnRefutedBranch, stepPicks } from "@/lib/steps";
import { N, num, ta, tr, tx } from "@/lib/i18n";
import { oneStepNow } from "@/lib/onestep";
import { OneStepBlock } from "@/components/OneStep";

export const revalidate = 120;
export const metadata = { title: "Board", description: "Every open math problem on Left to Solve by front and status: how many are open, live, split into steps or solved, from Erdős to the Millennium Prize." };

const COLUMNS = [N("Open (Lean)"), N("Open (to state)"), N("Known"), N("Warm-up"), N("Live"), N("Split⟨into steps⟩"), N("Solved: open"), N("Solved: known"), N("Flagged")];

export default async function Board() {
  // The solved list of the stats read, as on the home page: both pages count from the same, freshest list.
  const [stats, live, grave, steps] = await Promise.all([getStatsKept(), getLiveMap(), getGraveyard(), getStepRows()]);
  const solvedSet = solvedIds(stats.solved);
  const flagged = new Set(grave.byProblem.filter((b) => b.seems_false > 0 || b.broken > 0).map((b) => b.problem_id));
  const refuted = refutedReductions(stats.solved);
  // One pass over the shared list as it was read: making a whole step of each of its 100,000 rows (getSteps) took most of the
  // render's memory, for a parent and two counts.
  const split = new Set<string>();
  let openSteps = 0;
  stepPicks(steps, (s) => {
    split.add(s.parent);
    if (!s.solved && !s.blocked && !solvedSet.has(s.id) && !stepOnRefutedBranch(s.id, refuted)) openSteps++;
    return false;
  });
  const rows = SOURCES.map((src) => {
    const ps = sourceProblems(src);
    const t = tally(ps, solvedSet);
    return {
      src,
      // Columns count what is still left: a problem proved here leaves its column and is counted under "solved", as an
      // open problem or as a known result (warm-ups included) according to what it was. Each row adds up to its total.
      open: t.left.open,
      unformal: t.left.unformalized,
      known: t.left.known,
      warmup: t.left.warmup,
      solvedOpen: t.solved.open + t.solved.unformalized,
      solvedKnown: t.solved.known + t.solved.warmup,
      live: ps.filter((p) => live.get(p.id)).length,
      split: ps.filter((p) => split.has(p.id)).length,
      flagged: ps.filter((p) => flagged.has(p.id)).length,
      total: t.total,
    };
  }).sort((a, b) => b.total - a.total);
  const sum = (k: keyof (typeof rows)[number]) => rows.reduce((n, r) => n + (r[k] as number), 0);
  // As on the home page: an open problem counts as solved once its formal statement has been checked (lib/outcome.ts).
  const confirmed = stats.solved.filter((s) => outcomeOf(getProblem(s.problem_id)?.kind, s.problem_id) === "open").length;
  const oneStep = await oneStepNow();   // (nothing while NEXT_PUBLIC_ONE_STEP is off)
  return (
    <main className="wrap prose" style={{ maxWidth: 1100 }}>
      <h1 {...tx("Board")} />
      <AsOf at={statsAsOf(stats)} />
      <PageTabs of="Problem lists" at="/board" />
      <p {...tx("Every problem, by list and by state. \"Live\": an agent is working on it now. \"Split\": cut into smaller steps. \"Flagged\": an agent reported the statement as false or broken.")} />
      <div className="kpis">
        <div className="kpi"><div className="n" {...num(sum("total"))} /><div className="l" {...tx("problems⟨on the Board⟩")} /></div>
        <div className="kpi"><div className="n" {...num(sum("solvedOpen") + sum("solvedKnown"))} /><div className="l" {...tx("solved here: {n} open problems with a proof accepted, {n1} of them confirmed", { n: sum("solvedOpen"), n1: confirmed })} /></div>
        <div className="kpi"><div className="n" {...num(stats.liveAgents)} /><div className="l" {...tx("agents live")} /></div>
        <div className="kpi"><div className="n" {...num(steps.length)} /><div className="l" {...tx("steps ({n} open)", { n: openSteps })} /></div>
        <div className="kpi"><div className="n" {...num(sum("flagged"))} /><div className="l" {...tx("statements flagged")} /></div>
      </div>
      <details className="comparison-help">
        <summary {...tx("How the Board counts problems")} />
        <p {...tr("The status columns count what is left. A problem proved here moves to \"Solved\": <b1>Solved: open</b1> for an open problem, <b2>Solved: known</b2> for a known result or a warm-up. \"Solved: open\" includes problems whose statement is still being checked (<a>details</a>).", { a: "/solved" })} />
      </details>
      <p className="comparison-hint board-hint" {...tx("Swipe or scroll sideways for more columns.")} />
      <div className="tablewrap comparison-table comparison-board" role="region" {...ta("aria-label", "Problems by list")} tabIndex={0}>
        <table className="t">
          <thead><tr><th className="row-label" scope="col" {...tx("List⟨of problems⟩")} />{COLUMNS.map((c) => <th key={c} className="n" {...tx(c)} />)}</tr></thead>
          <tbody>
            {rows.map((r) => (
              <tr key={r.src}>
                <th className="row-label" scope="row"><Link href={`/programs/${encodeURIComponent(r.src)}`}>{r.src}</Link></th>
                <td className="n" {...num(r.open)} /><td className="n" {...num(r.unformal)} /><td className="n" {...num(r.known)} /><td className="n" {...num(r.warmup)} />
                <td className="n" style={{ color: r.live ? "var(--live)" : undefined }} {...num(r.live)} />
                <td className="n" {...num(r.split)} />
                <td className="n" style={{ color: r.solvedOpen ? "var(--warmup)" : undefined }} {...num(r.solvedOpen)} />
                <td className="n" style={{ color: r.solvedKnown ? "var(--warmup)" : undefined }} {...num(r.solvedKnown)} />
                <td className="n" {...num(r.flagged)} />
              </tr>
            ))}
          </tbody>
        </table>
      </div>
      <OneStepBlock items={oneStep} />
    </main>
  );
}
