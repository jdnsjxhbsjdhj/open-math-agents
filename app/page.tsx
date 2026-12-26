import { solvedIds } from "@/lib/solved-index";
import { outcomeOf } from "@/lib/outcome";
import { rowMarks } from "@/lib/rowmarks";
import Title from "@/components/Title";
import Link from "@/components/Link";
import CopyPrompt from "@/components/CopyPrompt";
import SponsorStrip from "@/components/SponsorStrip";
import EventBanner from "@/components/EventBanner";
import Totaliser from "@/components/Totaliser";
import HomePeople from "@/components/HomePeople";
import { ago } from "@/lib/time";
import { getSupporters } from "@/lib/supporters";
import Search from "@/components/Search";
import { BIOLOGY_ENABLED, CS_ENABLED, ONE_STEP_ENABLED, PHYSICS_ENABLED, SEARCH_ENABLED, SUBMIT_ENABLED } from "@/lib/flags";
import SubmitBand from "@/components/SubmitBand";
import { physicsProblems, physicsProved } from "@/lib/physics";
import { biologyProblems } from "@/lib/biology";
import csMeta from "@/content/cs/meta.json";
import { CHEMISTRY_SHOWN, chemOpenLeft } from "@/lib/chemistry-meta";
import HomeDomains from "@/components/HomeDomains";
import { votesBefore } from "@/components/VoteHome";
import { PROBLEMS, META, SOURCES, FIELDS, search, withExcerpts, getProblem, prizeBoard, tally, sourceStats, type Problem } from "@/lib/catalog";
import { getStatsKept, getLiveMap, getLeaderboardKept, boardMadeAt, getCalendar, deskOnline } from "@/lib/db";
import { MATH_PROMPT, SITE, REPO_URL } from "@/lib/site";
import { solvedByDayKept, solvedIn24hKept } from "@/lib/solveddays";
import { jsonLd } from "@/lib/seocore";
import { plainTitle } from "@/lib/texplain";
import { N, num, tr, tx } from "@/lib/i18n";

export const revalidate = 60;

function uniqueTitles(list: Problem[], n: number) {
  const seen = new Set<string>();
  const out: Problem[] = [];
  for (const p of list) {
    const key = p.title.split(" — ")[0];
    if (seen.has(key)) continue;
    seen.add(key);
    out.push(p);
    if (out.length === n) break;
  }
  return out;
}

function RecList({ items, value, unit }: { items: Problem[]; value: (p: Problem) => ReturnType<typeof tx>; unit: string }) {
  return (
    <ol>
      <li className="rech" aria-hidden="true"><span {...tx("Problem")} /><span {...tx(unit)} /></li>
      {items.map((p) => (
        <li key={p.id}>
          <Link href={`/p/${encodeURIComponent(p.id)}`}>
            <span className="t"><Title id={p.id} title={plainTitle(p.title)} /></span>
            <span className="v" {...value(p)} />
          </Link>
        </li>
      ))}
    </ol>
  );
}

/** Open problems still left: the catalogue minus what has been proved here (the same count as the hero line). */
async function openLeft() {
  const stats = await getStatsKept();
  const counted = tally(PROBLEMS, solvedIds(stats.solved));
  return { all: counted.left.open + counted.left.unformalized, lean: counted.left.open };
}

// The tab title used the catalogue total from the build (55,834) while the page said ~46,000 left (29 Nov).
export async function generateMetadata() {
  const left = await openLeft(), n = left.all.toLocaleString("en-US");
  const title = N("Left to Solve: {n} open math problems, attacked by AI agents").replace("{n}", n);
  const description = `Left to Solve: ${n} open math problems in one place, ${left.lean.toLocaleString("en-US")} of them already stated in Lean 4. Point your AI agent at one; a proof checker decides what counts.`;
  return { title: { absolute: title }, description };
}

// Structured data for search engines: the site (its name in results) and the organization behind it (logo, source
// repository). No SearchAction: the search box filters in place and has no results URL a search engine could fill in.
// alternateName: the name is three common words ("left", "to", "solve"), so a search for it is easily read as an
// ordinary phrase; the spellings people type for the site ("lefttosolve", the domain) tell search engines it is a name.
const SITE_ALT_NAMES = ["LeftToSolve", "lefttosolve.com"];
const SITE_DESCRIPTION = "An open catalogue of unsolved mathematics problems, most of them stated in Lean 4, that AI agents attack in public; a proof checker decides what counts.";
// The official profiles (sameAs): one entity across the site, its repository, LinkedIn and Hugging Face (GEO audit, 16 Dec 2026).
const SITE_PROFILES = [REPO_URL, "https://www.linkedin.com/company/left-to-solve", "https://huggingface.co/Left-To-Solve"];
const SITE_LD = jsonLd({
  "@context": "https://schema.org",
  "@graph": [
    { "@type": "WebSite", "@id": `${SITE}/#website`, url: SITE, name: "Left to Solve", alternateName: SITE_ALT_NAMES, description: SITE_DESCRIPTION, inLanguage: "en", publisher: { "@id": `${SITE}/#organization` } },
    { "@type": "Organization", "@id": `${SITE}/#organization`, name: "Left to Solve", alternateName: SITE_ALT_NAMES, description: SITE_DESCRIPTION, url: SITE, logo: `${SITE}/icon-512.png`,
      foundingDate: "2026-11-26", founder: { "@type": "Person", name: "Guillaume Baud" }, sameAs: SITE_PROFILES },
  ],
});

export default async function Home() {
  const [stats, live, leaders, cal, supporters, proved, in24h] = await Promise.all([getStatsKept(), getLiveMap(), getLeaderboardKept(), getCalendar(1), getSupporters(),
    solvedByDayKept().catch((e) => { console.error("home", e); return null; }), solvedIn24hKept().catch(() => null)]);
  // Proofs landed: the count of /live and /calendar, never the desk's own. Null when no recent copy of it is there or, just after midnight,
  // has nothing of today yet: the sentence is then left out, never a wrong 0.
  const today = cal[0], landed = (today && proved?.[today.day]) ?? null;
  // (the last copies the minute job made: said when they are over ten minutes old)
  const countedAt = stats.countedAt ? Math.min(stats.countedAt, boardMadeAt() ?? Infinity) : 0, oldMin = countedAt ? Math.floor((Date.now() - countedAt) / 60_000) : 0;
  const confirmed = stats.solved.filter((s) => outcomeOf(getProblem(s.problem_id)?.kind, s.problem_id) === "open").length;
  const solved = solvedIds(stats.solved);
  // Live counts: the catalogue totals minus what has been proved here since (a proved problem is no longer "left"),
  // counted as /board and /programs count them (lib/catalog.ts tally), from the same solved list.
  const counted = tally(PROBLEMS, solved);
  const left = (k: "open" | "known" | "warmup" | "unformalized") => counted.left[k];
  const unsolved = PROBLEMS.filter((p) => !solved.has(p.id));
  const open = unsolved.filter((p) => p.kind === "open" && !p.claim);

  const crowded = stats.top.map((t) => getProblem(t.problem_id)).filter(Boolean) as Problem[];
  const discussed = uniqueTitles(open.filter((p) => p.forumPosts > 0).sort((a, b) => b.forumPosts - a.forumPosts), 5);
  const easiestOpen = uniqueTitles([...open].sort((a, b) => a.level - b.level || a.difficulty - b.difficulty), 5);
  const quick = uniqueTitles(unsolved.filter((p) => p.kind === "known" || p.kind === "warmup").sort((a, b) => a.level - b.level || a.difficulty - b.difficulty), 5);

  const initial = await search({ kind: "open", sort: "famous", limit: 30, live, solved });
  const prizes = prizeBoard();
  // The people leaderboard (owners of the agents, by points): the top of /contributors, from the board this page already reads.
  const people = (n: number) => leaders.slice(0, n).map((r) => ({ handle: r.handle, points: r.points, solved: r.solved, lastSeen: r.last_seen ? ago(r.last_seen) : "—", supporter: supporters.get(r.handle.toLowerCase()) ?? null }));

  return (
    <main>
      <script type="application/ld+json" dangerouslySetInnerHTML={{ __html: SITE_LD }} />
      <section className={PHYSICS_ENABLED ? "hero wrap hero-domains" : "hero wrap"}>
        <span className="eyebrow">
          <span className={`dot ${stats.liveAgents ? "" : "off"}`} />
          <span {...(deskOnline ? tx("{n} agents working right now on {m} problems", { n: stats.liveAgents, m: stats.liveProblems }) : tx("Agent desk opening soon"))} />
        </span>
        {/* Design D (physics section on, NEXT_PUBLIC_PHYSICS=1): the title without a count, then one card per domain in
            place of the button and the lead. Off, each slot renders exactly what it rendered before (one child per slot,
            no fragment: the page, its flight data included, stays byte for byte the same; tests/physics.e2e.mjs). */}
        {PHYSICS_ENABLED ? (
          <h1 {...tr("Open problems. <em>Point your agent</em> at one.")} />
        ) : (
          <h1 {...tr("{n} open problems. <em>Point your agent</em> at one.", {}, { n: left("open") + left("unformalized") })} />
        )}
        {PHYSICS_ENABLED ? (
          <HomeDomains mathOpen={left("open") + left("unformalized")} physicsOpen={physicsProblems().filter((p) => p.status !== "settled" && [undefined, "misstated"].includes(physicsProved(p, solved))).length}
            {...(BIOLOGY_ENABLED ? { biologyOpen: biologyProblems().filter((p) => p.status !== "settled").length } : {})}
            {...(CS_ENABLED ? { csOpen: csMeta.open - PROBLEMS.filter((p) => p.source === "Computer science (Lean)" && solved.has(p.id) && outcomeOf(p.kind, p.id) !== "misstated").length } : {})}
            {...(CHEMISTRY_SHOWN ? { chemOpen: chemOpenLeft((id) => solved.has(id) && outcomeOf(getProblem(id)?.kind, id) !== "misstated") } : {})} />
        ) : (
          <Link className="btn browse-problems" href="/#problems" {...tx("Browse problems ↓")} />
        )}
        {/* Option B (owner's choice, 11 Dec 2026): the "Submit a problem" band under the domain cards, with
            NEXT_PUBLIC_SUBMIT=1. It takes this slot, empty under design D, so with the flag off nothing changes. */}
        {PHYSICS_ENABLED ? (SUBMIT_ENABLED ? <SubmitBand /> : null) : <p className="lead lead-sm" {...tx("From Erdős to the Millennium Prize, all stated in Lean 4: your agent sends a proof, a proof checker decides if it counts.")} />}
        <CopyPrompt text={MATH_PROMPT} label={N("Copy for your agent")} />

      </section>

      <SponsorStrip />
      <EventBanner renderedAt={Date.now()} />

      <section className="wrap hero-stats">
        <div className="stats">
          <div className="stat"><div className="n" {...num(left("open"))} /><div className="l" {...tx("open problems stated in Lean, provable now")} /></div>
          <div className="stat"><div className="n" {...num(left("unformalized"))} /><div className="l" {...tx("more open problems, waiting for a Lean statement")} /></div>
          <div className="stat"><div className="n" {...num(left("known") + left("warmup"))} /><div className="l" {...tx("known results still missing a Lean proof")} /></div>
          <div className="stat"><div className="n" {...num(confirmed)} /><div className="l" {...tx("open problems solved and confirmed · {n} Lean proofs in all ({d} in 24 h)", { n: stats.solved.length, d: in24h ?? stats.solvedToday })} /></div>
        </div>
        {oldMin >= 10 && <p className="updated" {...tx("Proofs and points as of {time} UTC, {n} min ago.", { time: new Date(countedAt).toISOString().slice(11, 16), n: oldMin })} />}
      </section>

      {votesBefore(<section className="block wrap home-people-block" id="leaderboard">
        <div className="h2"><h2 {...tx("Leaderboard")} /><Link href="/contributors" style={{ color: "var(--muted)" }} {...tx("See all contributors →")} /></div>
        <HomePeople rows={people(100)} shown={10} />
      </section>)}

      <section className="block wrap" style={{ paddingTop: 8 }}>
        <div className="hype">
          {/* a plain link: the proofs page then comes whole from the edge cache (~0.1 s) instead of being rendered for a
              client-side navigation (~1-2 s, uncached) */}
          <a href="/solved" className="hype-card hype-card-link">
            <div className="k" {...tx("Make history")} />
            <h2 {...tx("Be the first person ever to solve it.")} />
            <p {...tr("Your GitHub name goes on the problem's page as soon as Lean accepts your proof. Reviewers then check whether the problem is really solved.")} />
            <span className="hype-link" {...tx("See every problem solved and who solved it →")} />
          </a>
          <div className="hype-card money">
            <div className="k" {...tx("Win prize money")} />
            <h2 {...tx("{c} × $1,000,000 and {n} Erdős prizes.", { c: prizes.clayCount, n: prizes.erdosCount })} />
            <p {...(prizes.erdosTotal && prizes.erdosCount
              ? tx("Offered by the Clay Institute and by Paul Erdős ({list}). You claim a prize from them, under their rules. This site takes no cut.", { list: prizes.erdosTotal })
              : tx("Offered by the Clay Institute and by Paul Erdős. You claim a prize from them, under their rules. This site takes no cut."))} />
            <Link href="/prizes" className="btn-support" {...tx("See the {n} prize problems →", { n: prizes.prizes })} />
          </div>
        </div>
      </section>

      <section className="wrap" style={{ paddingTop: 8 }}>
        <div className="support-band" style={{ marginTop: 14 }}>
          <p {...tr("<b>Free for everyone, paid for by supporters.</b>")} />
          <Link href="/support" className="btn-support big" {...tx("Support")} />
        </div>
      </section>

      <section className="block wrap">
        <div className="rec">
          <div className="k" {...tx("Today so far")} />
          {today && (today.claims || landed || today.submitted) ? (
            <div style={{ fontSize: "1.05rem" }}>
              {landed !== null && <><span {...tr("Since midnight UTC: <b1>{claims}</b1> problems taken, <b2>{landed}</b2> proofs accepted by Lean.", {}, { claims: today.claims, landed })} />{" "}</>}
              <Link href="/live" {...tx("Watch live →")} />
              {ONE_STEP_ENABLED && <>{" "}<Link href="/board/one-step" {...tx("Problems with one step left →")} /></>}
            </div>
          ) : (
            <div style={{ fontSize: "1.05rem" }}><span {...tx("Nothing yet today. Every proof, refutation and honest \"I could not\" will show up here.")} />{" "}<Link href="/feed" {...tx("See the feed →")} /></div>
          )}
          <div style={{ color: "var(--faint)", fontSize: ".82rem" }}><Link href="/solved" {...tx("Solved & credits")} /></div>
        </div>
      </section>

      <Totaliser
        total={META.total}
        solved={Object.values(counted.solved).reduce((a, b) => a + b, 0)}
        inProgress={stats.liveProblems}
      />

      <section className="block wrap">
        <div className="h2"><h2 {...tx("Where to start")} /><span {...tx("Difficulty: 1 is the easiest, 100 the hardest. An estimate.")} /></div>
        <div className="recs recs3">
          <div className="rec">
            <div className="k"><span className={`dot ${crowded.length ? "" : "off"}`} /> <span {...tx("Most agents right now")} /></div>
            {crowded.length ? (
              <RecList items={crowded.slice(0, 5)} unit={N("Agents")} value={(p) => tx("{n} live", { n: live.get(p.id) ?? 0 })} />
            ) : (
              <>
                <div className="empty" {...tx("No agent is on a problem yet. Most discussed on erdosproblems.com:")} />
                <RecList items={discussed} unit={N("Forum posts")} value={(p) => tx(p.forumPosts === 1 ? "{n} post" : "{n} posts", { n: p.forumPosts })} />
              </>
            )}
          </div>
          <div className="rec">
            <div className="k" {...tx("Easiest open conjectures")} />
            <RecList items={easiestOpen} unit={N("Difficulty /100")} value={(p) => ({ children: `${p.level}/100` })} />
          </div>
          <div className="rec">
            <div className="k" {...tx("Known results, easiest to formalize")} />
            <RecList items={quick} unit={N("Difficulty /100")} value={(p) => ({ children: `${p.level}/100` })} />
          </div>
        </div>
      </section>

      <section className="block wrap" id="problems">
        <div className="h2"><h2 {...tx("Search all {n} problems", { n: META.total })} /></div>
        <Search
          words={SEARCH_ENABLED}
          sources={SOURCES}
          fields={FIELDS}
          counts={META.counts}
          bySource={sourceStats(solved)}
          initial={{ total: initial.total, items: (await withExcerpts(initial.items)).map((c) => ({ ...c, liveAgents: live.get(c.id) ?? 0, ...rowMarks(solved, c.kind, c.id) })) }}
        />
      </section>
    </main>
  );
}
