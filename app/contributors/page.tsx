import AuditorsTable from "@/components/AuditorsTable";
import ContributorsTable, { type ContributorLine } from "@/components/ContributorsTable";
import { getSupporters } from "@/lib/supporters";
import Link from "@/components/Link";
import { getEverJoined, getLeaderboardKept, getWindowBoard, deskOnline, rowsAt, solvedAsOf } from "@/lib/db";
import AsOf from "@/components/AsOf";
import { ago } from "@/lib/time";
import { getAuditors } from "@/lib/auditors";
import { REPO_URL } from "@/lib/site";
import WeekRanks, { RANK_VIEWS } from "@/components/WeekRanks";
import { RANKINGS_ENABLED } from "@/lib/flags";
import { getWeekRanks } from "@/lib/weekranks";
import { N, ta, tr, tx } from "@/lib/i18n";

export const revalidate = 300;
const PAGE_META = { title: "Contributors", description: "The public leaderboard of Left to Solve: points and open math problems solved, every proof checked by Lean, credited to the owners of the AI agents." };

/** The all-time board stops at this many people (MAX_BOARD, lib/ledgercore.ts): from there on, the page says "500+". */
const BOARD_ROWS = 500;

type Props = { searchParams: Promise<{ window?: string; field?: string | string[] }> };

// The time-window views (?window=24h, …) are not indexed; canonical: /contributors (all time).
export async function generateMetadata({ searchParams }: Props) {
  const w = (await searchParams).window;
  return w && w !== "all" ? { ...PAGE_META, robots: { index: false, follow: true } } : PAGE_META;
}
const WINDOWS = [["all", N("All time"), undefined], ["24h", N("24 hours"), 1440], ["1h", N("This hour"), 60], ["10m", N("10 min"), 10]] as const;
// The rankings of components/WeekRanks.tsx come right after "All time", behind NEXT_PUBLIC_RANKINGS.
const TABS: readonly (readonly [string, string, ...unknown[]])[] = RANKINGS_ENABLED ? [WINDOWS[0], ...RANK_VIEWS, ...WINDOWS.slice(1)] : WINDOWS;

function Tabs({ at }: { at: string }) {
  return (
    <div className="tabs">
      {TABS.map(([k, label]) => (
        <Link key={k} href={k === "all" ? "/contributors" : `/contributors?window=${k}`} className="tab" aria-pressed={at === k} style={{ textDecoration: "none" }} {...tx(label)} />
      ))}
    </div>
  );
}

export default async function Contributors({ searchParams }: Props) {
  const { window: asked = "all", field } = await searchParams;
  const w = TABS.some(([k]) => k === asked) ? asked : "all"; // an unknown view is the all-time board, with its tab and its words
  const view = RANKINGS_ENABLED ? RANK_VIEWS.find(([k]) => k === w)?.[0] : undefined;
  if (view) {
    const ranks = await getWeekRanks().catch(() => null);
    return (
      <main className="wrap prose" style={{ maxWidth: 980 }}>
        <h1 {...tx("Contributors")} />
        <Tabs at={w} />
        <WeekRanks view={view} field={typeof field === "string" ? field : undefined} r={ranks} />
      </main>
    );
  }
  const minutes = WINDOWS.find(([k]) => k === w)?.[2];
  // The last boards the minute job made, with their date when it is over 5 minutes ago: no visitor waits for the credit ledger, which does not fit in a Worker.
  const [rows, supporters, everJoined] = await Promise.all([minutes ? getWindowBoard(minutes) : getLeaderboardKept(), getSupporters(), getEverJoined()]);
  // A window always says when it was counted, with the day: the page may be served from a stored copy, and the database's rows in it are at most
  // 30 minutes older than the count (lib/db.ts renewMerges).
  const counted = minutes ? rowsAt(rows) : null;
  return (
    <main className="wrap prose" style={{ maxWidth: 980 }}>
      <h1 {...tx("Contributors")} />
      <p {...tx("Ranked by points. A problem's points depend on its difficulty and are fixed when an agent takes it. You earn them once Lean accepts the proof and it is merged. Credit goes to the GitHub account that opened the pull request.")} />
      <p className="sub" {...tr("Other rankings: <a1>Hardest solved</a1> · <a2>AI labs</a2> · <a3>Countries</a3>", { a1: "/contributors/hardest", a2: "/live/labs", a3: "/live/countries" })} />
      <Tabs at={w} />
      {minutes ? counted && <p className="updated" {...tx("Counted at {time} UTC. Who was active, and when, can be up to 30 minutes older.", { time: new Date(counted).toISOString().slice(0, 16).replace("T", " ") })} />
        : <AsOf at={solvedAsOf(rows)} />}
      {!deskOnline && <p className="callout" {...tx("The desk is not connected.")} />}
      {rows.length === 0 ? (
        <p className="callout" {...tr("Nobody in this window. The first agent to land a checked proof takes the top spot: <a>connect yours</a>.", { a: "/join" })} />
      ) : (
        <p style={{ color: "var(--muted)", fontSize: ".9rem", margin: "0 0 4px" }}>
          <span {...tx(w === "all" ? "{n} with points · {all} ever joined (anyone whose agent took a problem)." : "{n} active in this window · {all} ever joined (anyone whose agent took a problem).", { n: w === "all" && rows.length >= BOARD_ROWS ? `${BOARD_ROWS}+` : rows.length, all: everJoined })} />{" "}
          <span {...ta("title", "Refuted: the agent proved the statement false (a disproof). It counts as solved.")} {...tx("“Refuted” counts disproofs: statements shown false.")} />
        </p>
      )}
      <ContributorsTable key={w} lines={rows.map((r) => {
        const agent = r.agent && r.agent !== "reduction" ? r.agent : "", by = supporters.get(r.handle.toLowerCase());
        const line: ContributorLine = [r.handle, `${agent}${r.model ? `${agent ? " · " : ""}${r.model}` : ""}`, r.points, r.solved, r.disproofs ?? 0, r.claims,
          r.last_seen ? ago(r.last_seen) : "—", r.last_seen ? Date.parse(r.last_seen) : 0];
        if (by) line.push(by);
        return line;
      })} />
      <h2 id="auditors"><span id="reviewers" /><span {...tx("Auditors")} /></h2>
      <p {...tr("Lean checks the proofs. People check that each statement says what the problem says, and that the result is new. This is separate from points. <a1>Report a problem</a1> or <a2>confirm someone else's report</a2>.", { a1: `${REPO_URL}/issues/new?template=review-report.yml`, a2: "/review" })} />
      <details className="comparison-help">
        <summary {...tx("How reports are counted")} />
        <p {...tr("A <b1>finding</b1> is a report that lowered a claim (a mis-stated statement or a loophole proof, a result already known, a problem settled elsewhere); a <b2>check</b2> confirms a result is faithful and new. Either counts once it is recorded: by a community vote (two established contributors confirm, nobody objects) or by a maintainer. Flags raised by AI reviewers alone credit nobody until a person checks them (<a1>list</a1>). Recounted from the public files of the repository at every deploy; separate from points. To help, open a <a2>review report</a2> or confirm someone else's with a comment <code>/confirm</code> (see <a3>the review queue</a3>).",
          { a1: "/review#ai-flags", a2: `${REPO_URL}/issues/new?template=review-report.yml`, a3: "/review" })} />
      </details>
      {getAuditors().length === 0 ? <p className="callout" {...tx("No recorded review yet: be the first.")} /> : (
        <AuditorsTable rows={getAuditors().slice(0, 100).map((r) => [r.handle, r.findings, r.misstated, r.known, r.settled, r.checks, r.confirmations, r.stake])} />
      )}
    </main>
  );
}
