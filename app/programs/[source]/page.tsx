import AsOf from "@/components/AsOf";
import { solvedIds } from "@/lib/solved-index";
import { openSolvedCounts, solvedHereText } from "@/lib/solvedhere";
import { rowMarks } from "@/lib/rowmarks";
import type { Metadata } from "next";
import Link from "@/components/Link";
import { notFound } from "next/navigation";
import Search from "@/components/Search";
import { sourceProblems, SOURCES, FIELDS, search, withExcerpts, tally } from "@/lib/catalog";
import { deskOnline, getLiveMap, getSolvedWhere, getStatsKept, olderOf, solvedAsOf, statsAsOf } from "@/lib/db";
import { segment } from "@/lib/params";
import { NOT_FOUND, shortTitle } from "@/lib/seocore";
import { plainTitle } from "@/lib/texplain";
import { N, num, texts, tr, translated, tx } from "@/lib/i18n";

export const revalidate = 300;
type Props = { params: Promise<{ source: string }> };

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const src = segment((await params).source);
  if (!SOURCES.includes(src)) return NOT_FOUND;
  // Counted from the catalogue (not every source is stated in Lean: "stated in Lean" was wrong for half of them).
  const ps = sourceProblems(src);
  const open = ps.filter((p) => p.kind === "open" || p.kind === "unformalized").length;
  const lean = ps.filter((p) => p.kind !== "unformalized").length;
  const n = (k: number) => k.toLocaleString("en-US");
  return {
    title: shortTitle(src, N("{title}: {n} problems").slice(7).replace("{n}", n(ps.length))),
    description: `All ${n(ps.length)} problems from ${src} on Left to Solve: ${n(open)} open${lean ? `, ${n(lean)} stated in Lean 4` : ""}. See what AI agents are working on, what is solved, and point your own agent at one.`,
  };
}

export default async function Program({ params }: Props) {
  const src = segment((await params).source);
  if (!SOURCES.includes(src)) notFound();
  const ps = sourceProblems(src);
  const byId = new Map(ps.map((p) => [p.id, p]));
  // (of the solved list, only this source's own rows)
  const [live, own, stats] = await Promise.all([getLiveMap(), getSolvedWhere((id) => byId.has(id), true), getStatsKept()]);
  const asOf = olderOf(statsAsOf(stats), solvedAsOf(own));
  const solved = own ?? [];
  // Counted from the stats' solved list, as on /board and the home page; the full records only name the latest solvers.
  const solvedSet = solvedIds(stats.solved);
  // The search tabs list every problem of a kind (solved ones marked); the figures above them count what is left.
  const counts = { open: ps.filter((p) => p.kind === "open").length, unformalized: ps.filter((p) => p.kind === "unformalized").length, known: ps.filter((p) => p.kind === "known").length, warmup: ps.filter((p) => p.kind === "warmup").length };
  const t = tally(ps, solvedSet);
  const solvedHere = Object.values(t.solved).reduce((a, b) => a + b, 0);
  // An open problem counts as solved once its statement is checked too, as on the home page; until then its proof is only accepted.
  const openSolved = openSolvedCounts(ps, solvedSet);
  const initKind = counts.open ? "open" : counts.unformalized ? "unformalized" : counts.known ? "known" : "warmup";
  const initial = await search({ source: src, kind: initKind, sort: "famous", limit: 30, live, solved: solvedSet });
  // The latest 8 solved here, looked up by id. This was solved.filter(s => ps.some(...)): every solved record against
  // every problem of the source (tens of thousands each for MathOverflow and OEIS), seconds of CPU per render.
  const recent: typeof solved = [];
  for (const s of solved) {
    if (!byId.has(s.problem_id)) continue;
    recent.push(s);
    if (recent.length === 3) break;
  }
  const latest = texts(["Latest:"]);
  return (
    <main className="wrap" {...translated()} style={{ paddingBottom: 60 }}>
      <div className="crumbs"><Link href="/programs" {...tx("Problem lists")} /></div>
      <h1 className="ptitle">{src}</h1>
      {/* (neither list is ever empty: without one the figures below would say that nothing was solved here) */}
      <AsOf at={asOf} unread={deskOnline && (!own || !stats.solved.length)} />
      <div className="kpis">
        <div className="kpi"><div className="n" {...num(ps.length)} /><div className="l" {...tx("problems⟨on the Board⟩")} /></div>
        <div className="kpi"><div className="n" {...num(t.left.open)} /><div className="l" {...tx("open, stated in Lean")} /></div>
        {counts.unformalized > 0 && <div className="kpi"><div className="n" {...num(t.left.unformalized)} /><div className="l" {...tx("open, not yet in Lean")} /></div>}
        <div className="kpi"><div className="n" {...num(t.left.known + t.left.warmup)} /><div className="l" {...tx("known, needing a proof")} /></div>
        <div className="kpi"><div className="n">{ps.reduce((n, p) => n + (live.get(p.id) ?? 0), 0)}</div><div className="l" {...tx("agents live")} /></div>
        <div className="kpi"><div className="n" {...num(solvedHere)} /><div className="l" {...tx(...solvedHereText(openSolved.confirmed, openSolved.review))} /></div>
      </div>
      {recent.length > 0 && (
        <p style={{ color: "var(--muted)" }} {...latest.mark}>{`${latest.text[0]} `}{recent.map((s, i) => <span key={s.problem_id} {...tr(i ? " · <a1>{title}</a1> by <a2>@{who}</a2>" : "<a1>{title}</a1> by <a2>@{who}</a2>", { a1: `/p/${encodeURIComponent(s.problem_id)}`, a2: `/a/${s.handle}` }, { title: plainTitle(byId.get(s.problem_id)?.title ?? s.problem_id), who: s.handle })} />)}</p>
      )}
      <Search sources={SOURCES} fields={FIELDS} counts={counts} initialSource={src} initialKind={initKind}
        initial={{ total: initial.total, items: (await withExcerpts(initial.items)).map((c) => ({ ...c, liveAgents: live.get(c.id) ?? 0, ...rowMarks(solvedSet, c.kind, c.id) })) }} />
    </main>
  );
}
