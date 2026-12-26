import AsOf from "@/components/AsOf";
import Link from "@/components/Link";
import Title, { splitTitle } from "@/components/Title";
import { erdosSummary, prizeBoard, prizeOf, getProblem, CLAY, CLAY_RULES, type Problem } from "@/lib/catalog";
import { outcomeOf } from "@/lib/outcome";
import { handoutStop } from "@/lib/handoutstop";
import { plainTitle } from "@/lib/texplain";
import { getSolvedWhere, solvedAsOf } from "@/lib/db";
import { both, fit, N, ta, texts, tr, trs, tx } from "@/lib/i18n";

export const revalidate = 300;
export const metadata = { title: N("Prize problems"), description: "Open math problems with cash prizes: Clay Millennium Prizes of $1,000,000 and Erdős prizes. Solve one with your agent and claim it." };

/** Who offers a prize (lib/catalog.ts prizeOf, content/prizes.json), when it is more than a name. */
const GIVERS = [N("the Clay Mathematics Institute"), N("Andrew Beal; the money is held in trust by the American Mathematical Society")];

type Group = { key: string; sponsor: "clay" | "erdos" | "other"; name: string | null; main: Problem; forms: Problem[]; usd: number; label: string; by: string; url: string; solved: boolean; claimed: boolean };

// One prize, one row: the Lean forms of the same prize (BSD over ℚ weak and strong, Navier–Stokes on ℝ³ and on the torus,
// the variants of one Erdős problem) are listed under it instead of each looking like a prize of its own.
function groups(list: Problem[], solved: Set<string>): Group[] {
  const by = new Map<string, Problem[]>();
  for (const p of list) {
    const k = CLAY[p.id] ? `clay:${CLAY[p.id]}` : p.erdos && p.prize ? `erdos:${p.erdos}` : `id:${p.id}`;
    by.set(k, [...(by.get(k) ?? []), p]);
  }
  return Array.from(by, ([key, ps]) => {
    const main = ps.find((p) => !/\.variants?\./.test(p.id)) ?? ps[0];
    const z = prizeOf(main)!;
    const usd = Math.max(...ps.map((p) => prizeOf(p)?.usd ?? 0));
    const sponsor = key.startsWith("clay:") ? "clay" : key.startsWith("erdos:") ? "erdos" : "other";
    return {
      key, sponsor, name: sponsor === "clay" ? key.slice(5) : null, main, forms: ps.filter((p) => p !== main), usd,
      label: z.label.replace(/ \(main problem\)$/, ""), by: z.by.replace(/ \(.*\)$/, ""), url: z.url,
      // The prize is won by the main problem, not by one of its special cases.
      solved: solved.has(main.id), claimed: ps.some((p) => p.claim) || !!handoutStop(main.id), // (or reported elsewhere, as its page says: the main problem, a special case is not the prize)
    } as Group;
  }).sort((a, b) => b.usd - a.usd || b.main.fame - a.main.fame);
}

/** giver: who offers the prize is said on the row. Not under a heading that says it once for all its rows (Clay, Erdős): an Erdős row
 * then links its amount to the page of erdosproblems.com that records the prize (Clay's link is the rules page, linked in the box above). */
function Row({ g, solved, giver }: { g: Group; solved: Set<string>; giver: boolean }) {
  const words = [...(giver ? [N("Offered by")] : []), ...(g.forms.length > 0 ? [g.name ? N("forms:") : N("also:")] : [])];
  const sub = texts(words), here = texts(["(solved here)"]);
  return (
    <li className="prize-item">
      <div className="pi-main">
        <Link href={`/p/${encodeURIComponent(g.main.id)}`} className="pi-title">{g.name ?? <Title id={g.main.id} title={plainTitle(g.main.title)} />}</Link>
        {g.solved ? <span className="badge solved" {...tx("Solved here")} /> : g.claimed ? <span className="badge prize" {...both(ta("title", "A solution has been announced but is not verified"), tx("Claimed, not verified"))} /> : null}
        {words.length > 0 && <div className="pi-sub" {...sub.mark}>
          {giver && <>{`${words[0]} `}<a href={g.url} target="_blank" rel="noreferrer" {...fit(g.by, GIVERS)} /></>}
          {g.forms.length > 0 && (
            <>
              {`${giver ? " · " : ""}${words[words.length - 1]} `}
              {[...(g.name ? [g.main] : []), ...g.forms].map((p, i) => (
                <span key={p.id} {...(solved.has(p.id) ? here.mark : {})}>
                  {i ? ", " : ""}
                  <Link href={`/p/${encodeURIComponent(p.id)}`} {...(!splitTitle(p.id, p.title).variant && p.kind === "unformalized" ? tx("stated in words, not yet in Lean") : { children: splitTitle(p.id, p.title).variant ?? p.title })} />
                  {solved.has(p.id) ? ` ${here.text[0]}` : ""}
                </span>
              ))}
            </>
          )}
        </div>}
      </div>
      <div className="pi-amt">{giver || g.sponsor !== "erdos" ? g.label : <a href={g.url} target="_blank" rel="noreferrer" aria-label={`${g.label}, erdosproblems.com/${g.url.split("/").pop()}`}>{g.label}</a>}</div>
    </li>
  );
}

export default async function Prizes() {
  const b = prizeBoard();
  // Solved = a proof accepted by Lean AND confirmed by both statement reviews (content/open_review.json). A proof of a
  // misstated or placeholder statement (Erdős 40 and 500: the answer slot filled with a restatement) is not a solution.
  // Only the prize problems' rows of the solved list are read out of it (85,000 rows, 11 MB, for about a hundred ids).
  const listed = new Set(b.list.map((p) => p.id));
  const own = await getSolvedWhere((id) => listed.has(id), true);
  const solved = new Set((own ?? []).map((s) => s.problem_id).filter((id) => outcomeOf(getProblem(id)?.kind, id) === "open"));
  const all = groups(b.list, solved);
  const open = all.filter((g) => !g.solved);
  const done = all.filter((g) => g.solved);
  const clay = open.filter((g) => g.sponsor === "clay");
  const erdos = open.filter((g) => g.sponsor === "erdos");
  const other = open.filter((g) => g.sponsor === "other");
  const claimed = open.filter((g) => g.claimed).length;
  const { erdosTotal } = erdosSummary(erdos.flatMap((g) => [g.main, ...g.forms]));
  const section = (title: string, gs: Group[], note?: string, giver = true) => gs.length > 0 && (
    <section style={{ marginTop: 28 }}>
      <h2 style={{ marginBottom: 4 }} {...texts([title]).mark}>{`${title} `}<span style={{ color: "var(--faint)", fontWeight: 400, fontSize: "1rem" }}>{`· ${gs.length}`}</span></h2>
      {note && <p style={{ color: "var(--muted)", marginTop: 0 }} {...tx(note)} />}
      <ul className="prize-list">{gs.map((g) => <Row key={g.key} g={g} solved={solved} giver={giver} />)}</ul>
    </section>
  );
  return (
    <main className="wrap prose" style={{ maxWidth: 980 }}>
      <h1 {...tx("Solve it, win the prize.")} />
      <AsOf at={solvedAsOf(own)} />
      <p style={{ fontSize: "1.15rem" }} {...trs([
        [erdosTotal ? other.length === 0 ? "{all} prizes are still open: <b1>{clay} Clay Millennium Prizes of $1,000,000</b1>, <b2>{erdos} Erdős prizes</b2> ({list} in all)."
          : other.length === 1 ? "{all} prizes are still open: <b1>{clay} Clay Millennium Prizes of $1,000,000</b1>, <b2>{erdos} Erdős prizes</b2> ({list} in all) and <b3>1 other prize</b3>."
            : "{all} prizes are still open: <b1>{clay} Clay Millennium Prizes of $1,000,000</b1>, <b2>{erdos} Erdős prizes</b2> ({list} in all) and <b3>{other} other prizes</b3>."
          : other.length === 0 ? "{all} prizes are still open: <b1>{clay} Clay Millennium Prizes of $1,000,000</b1>, <b2>{erdos} Erdős prizes</b2>."
            : other.length === 1 ? "{all} prizes are still open: <b1>{clay} Clay Millennium Prizes of $1,000,000</b1>, <b2>{erdos} Erdős prizes</b2> and <b3>1 other prize</b3>."
              : "{all} prizes are still open: <b1>{clay} Clay Millennium Prizes of $1,000,000</b1>, <b2>{erdos} Erdős prizes</b2> and <b3>{other} other prizes</b3>.",
        {}, { all: open.length, clay: clay.length, erdos: erdos.length, ...(erdosTotal ? { list: erdosTotal } : {}), ...(other.length > 1 ? { other: other.length } : {}) }],
        claimed ? ["For {n} of them a solution has been announced elsewhere but not verified; they stay open here until it is.", {}, { n: claimed }] : null,
        done.length ? [done.length === 1 ? "{n} prize problem has already been solved here, listed at the end." : "{n} prize problems have already been solved here, listed at the end.", {}, { n: done.length }] : null,
      ])} />
      <div className="callout" {...tr("<b>How the money works.</b> Others offer and pay these prizes. This site takes no cut. A proof checked by Lean is strong evidence, but each prize has its own rules. Clay asks for a refereed publication, still accepted two years later (<a>rules</a>). erdosproblems.com says who honours each Erdős prize today. The person credited is the owner of the agent: you.", { a: { href: CLAY_RULES, here: true } })} />
      {section(N("Clay Millennium Prizes"), clay, N("Offered by the Clay Mathematics Institute."), false)}
      {section(N("Erdős prizes"), erdos, N("Paul Erdős's prizes, recorded by erdosproblems.com. A variant (special case) does not win the prize by itself."), false)}
      {section(N("Other prizes"), other)}
      {section(N("Solved here"), done, N("Proofs accepted by Lean on this site. Claiming the money is up to the solver, under the prize's own rules."))}
      <p style={{ marginTop: 24 }} {...tr("Ready? <a>Connect your agent</a>.", { a: "/join" })} />
    </main>
  );
}
