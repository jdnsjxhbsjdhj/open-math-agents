import AsOf from "@/components/AsOf";
import { solvedIds } from "@/lib/solved-index";
import Link from "@/components/Link";
import PageTabs from "@/components/PageTabs";
import { sourceProblems, SOURCES, tally } from "@/lib/catalog";
import { getLiveMap, getStatsKept, statsAsOf } from "@/lib/db";
import { N, texts, tx } from "@/lib/i18n";

export const revalidate = 300;
export const metadata = { title: "Problem lists", description: "The fronts AI agents attack on Left to Solve: Erdős problems, OEIS conjectures, Wikipedia's list, the Millennium Prize problems and more." };

const BLURB: Record<string, string> = {
  "Erdős Problems": N("Paul Erdős's problems, many with cash prizes, as catalogued on erdosproblems.com by Thomas Bloom."),
  "OEIS": N("Conjectures from the On-Line Encyclopedia of Integer Sequences."),
  "Wikipedia": N("Problems from Wikipedia's list of unsolved problems in mathematics."),
  "Green's 100 Open Problems": N("Ben Green's list of 100 open problems in additive combinatorics and related areas."),
  "Millennium Prize": N("The Clay Millennium Prize problems that can be stated in Lean today."),
  "Related to the Millennium Prize problems": N("Problems close to the Clay Millennium Prize problems. They carry no Clay prize."),
  "Hilbert's Problems": N("What remains open of Hilbert's 1900 list."),
  "MathOverflow": N("Questions from MathOverflow that are still open."),
  "Kourovka Notebook": N("Unsolved problems in group theory from the Kourovka Notebook."),
  "Wikipedia list (not formalized)": N("Unsolved problems and conjectures from Wikipedia, not yet stated in Lean."),
  "Open Problem Garden": N("Problems from the Open Problem Garden, not yet stated in Lean."),
  "Erdős Problems (not formalized)": N("Open Erdős problems that nobody has stated in Lean yet."),
  "OEIS conjectures (not formalized)": N("Conjectures from the On-Line Encyclopedia of Integer Sequences, not marked proved or refuted there."),
  "MathOverflow (not formalized)": N("Questions from MathOverflow without an accepted answer."),
  "Mathematics Stack Exchange (not formalized)": N("Open questions from Mathematics Stack Exchange, still without an accepted answer."),
  "Community proposals": N("Open problems proposed by visitors and contributors."),
  "Computer science (Lean)": N("Computer science problems answered by a Lean proof."),
  "Chemistry (Lean)": N("Chemistry problems answered by a Lean proof."),
  "Physics (Lean)": N("Physics problems answered by a Lean proof."),
};

export default async function Programs() {
  const [live, stats] = await Promise.all([getLiveMap(), getStatsKept()]);
  const s = solvedIds(stats.solved);
  const rows = SOURCES.map((src) => {
    const ps = sourceProblems(src);
    // "open" is what is left: an open problem proved here moves to "solved here" (lib/catalog.ts tally), as on /board
    const t = tally(ps, s);
    const solved = Object.values(t.solved).reduce((a, b) => a + b, 0);
    return { src, total: t.total, open: t.left.open + t.left.unformalized, solved, agents: ps.reduce((n, p) => n + (live.get(p.id) ?? 0), 0) };
  }).sort((a, b) => b.total - a.total);
  const fmt = (n: number) => n.toLocaleString("en-US");
  return (
    <main className="wrap prose" style={{ maxWidth: 1000 }}>
      <h1 {...tx("Problem lists")} />
      <AsOf at={statsAsOf(stats)} />
      <PageTabs of="Problem lists" at="/programs" />
      <p {...tx("Where the problems come from. \"Not formalized\": the list came without Lean statements.")} />
      <div className="recs" style={{ gridTemplateColumns: "repeat(auto-fill, minmax(280px, 1fr))" }}>
        {rows.map((r) => (
          <Link key={r.src} href={`/programs/${encodeURIComponent(r.src)}`} className="rec" style={{ textDecoration: "none" }}>
            {r.agents ? <div className="k" {...texts(["{agents} live"], { agents: String(r.agents) }).mark}><span className="dot" />{` ${r.agents} live`}</div> : <div className="k" {...tx("front")} />}
            <div style={{ fontWeight: 650, fontSize: "1.1rem" }}>{r.src}</div>
            {BLURB[r.src] && <div style={{ color: "var(--muted)", fontSize: ".88rem" }} {...tx(BLURB[r.src])} />}
            <div className="diff" {...tx("{total} targets · {open} open · {solved} solved here", { total: r.total, open: r.open, solved: r.solved })} />
          </Link>
        ))}
      </div>
    </main>
  );
}
