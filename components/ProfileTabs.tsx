import type { ReactNode } from "react";
import CopyPrompt from "@/components/CopyPrompt";
import FollowButton from "@/components/FollowButton";
import Link from "@/components/Link";
import ProfileBadges from "@/components/ProfileBadges";
import { Both, CumulativeSvg, HBars } from "@/components/ProfileCharts";
import ShareX from "@/components/ShareX";
import { avatarUrl } from "@/lib/avatar";
import type { Badge } from "@/lib/badges";
import type { Profile } from "@/lib/db";
import { COMPARE_ENABLED } from "@/lib/flags";
import { agoT, dayT, N, num, ta, tr, tx } from "@/lib/i18n";
import { ID_RE } from "@/lib/params";
import type { ProfileStats } from "@/lib/profilestats";
import { anchorScript, PARTS, TABS, type Part, type Tab } from "@/lib/profileTabs";
import { ago } from "@/lib/time";

/** The profile in tabs (lib/profileTabs.ts): the person on the left, always there; one tab at a time on the right. The data and the lists
 * are those of components/ProfileView.tsx, which gives them; only the open part is written into the page. */
export type TabsProps = {
  h: string; part: Part; url: string;
  /** Beside the name, and the accounts of the person. */
  mark: ReactNode; accounts: ReactNode;
  /** The day of the first proof, when it is known. */
  first: string | null;
  place: number; shown: number; points: ReactNode; proofs: ReactNode; open: ReactNode;
  /** null: not known just now. */
  badges: Badge[] | null;
  /** The post to share, and its preview: none while there is nothing to say. */
  post: string | null; preview: ReactNode;
  compare: boolean; follow?: boolean;
  notices: ReactNode;
  /** The line of work that is waiting (components/WaitingLine.tsx): under the figures, apart from them. */
  waiting?: ReactNode;
  /** What can be opened, with its count when it is known and sure. */
  parts: Partial<Record<Part, number | null>>;
  body: ReactNode;
};

const TAB: Record<Tab, string> = { overview: N("Overview"), proofs: N("Proofs"), activity: N("Activity"), advanced: N("Advanced") };
const LIST: Partial<Record<Part, string>> = { proofs: N("Checked proofs"), submissions: N("Submissions"), notes: N("Proposals and notes"), contributed: N("Contributed to"), compensation: N("Compensation") };

export default function ProfileTabs({ h, part, url, mark, accounts, first, place, shown, points, proofs, open, badges, post, preview, compare, follow, notices, waiting, parts, body }: TabsProps) {
  const base = `/a/${encodeURIComponent(h)}`, tab = PARTS[part].tab;
  const has = (k: Part) => parts[k] !== undefined;
  const lists = (Object.keys(LIST) as Part[]).filter(has);
  // The first list of "Proofs" that this person has: the submissions while nothing is proved, or while the proofs are being prepared.
  const home: Record<Tab, Part | undefined> = { overview: "overview", proofs: lists[0], activity: has("activity") ? "activity" : undefined, advanced: has("advanced") ? "advanced" : undefined };
  return (
    <main className="wrap profile pt" data-tp="">
      <script dangerouslySetInnerHTML={{ __html: anchorScript(part) }} />
      <aside>
        <div className="pt-who">
          {/* eslint-disable-next-line @next/next/no-img-element */}
          <img src={avatarUrl(h, 192)} alt="" width={96} height={96} className="pt-face" />
          <div>
            <h1>@{h} {mark}</h1>
            <p className="pt-line">{accounts}</p>
            {first && <p className="pt-line"><span {...tx("First proof")} /> <time dateTime={first} {...dayT(first, true)} /></p>}
          </div>
        </div>
        <div className="pt-actions">
          {follow && <FollowButton kind="person" id={h} name={`@${h}`} />}
          {compare && COMPARE_ENABLED && <a className="btn" rel="nofollow" href={`/compare?a=${encodeURIComponent(h)}`} {...tx("Compare")} />}
          <details suppressHydrationWarning>
            <summary className="btn" {...ta("aria-label", "Share and more")}><span aria-hidden="true">•••</span></summary>
            <div className="profile-share">
              {post && <ShareX text={post} url={url} small />}
              <CopyPrompt text={url} label={N("Copy link")} />
              {preview}
              {/* "Work together" (feature 34): its link goes here, and only here. Until it exists nothing is shown. */}
            </div>
          </details>
        </div>
        <dl className="pt-figs">
          <div><dt><span {...tx("Board position")} />{shown > 0 && <small {...tx(place ? "of {n} shown" : "outside this view", { n: shown })} />}</dt><dd>{place ? `#${place}` : "—"}</dd></div>
          <div><dt {...tx("Points")} /><dd>{points}</dd></div>
          <div><dt {...tx("Lean proofs")} /><dd>{proofs}</dd></div>
          <div><dt><span className="vw-lg" {...tx("Open problems solved")} /><span className="vw-sm" {...tx("Open solved")} /></dt><dd>{open}</dd></div>
        </dl>
        {waiting}
        {badges && <ProfileBadges badges={badges} handle={h} />}
      </aside>
      <div className="pt-main">
        <nav className="pt-tabs" id="tabs" {...ta("aria-label", "Profile")}>
          {TABS.map((t) => home[t] && <Link key={t} scroll={false} rel="nofollow" aria-current={t === tab ? "page" : undefined}
            href={t === "overview" ? base : `${base}?tab=${home[t]}#tabs`}><span {...tx(TAB[t])} />{t === "proofs" && !!parts.proofs && <b {...num(parts.proofs)} />}</Link>)}
        </nav>
        {notices}
        <h2 className="sr-only" {...tx(TAB[tab])} />
        {tab === "proofs" && lists.length > 1 && <nav className="profile-filters" {...ta("aria-label", "Lists")}>
          {lists.map((k) => <Link key={k} scroll={false} rel="nofollow" aria-current={k === part ? "true" : undefined} href={`${base}?tab=${k}#tabs`}><span {...tx(LIST[k]!)} />{!!parts[k] && <> <b {...num(parts[k])} /></>}</Link>)}
        </nav>}
        {body}
      </div>
    </main>
  );
}

type Best = { id: string; title: string; points: number; at: string; badge: string; open: boolean };

/** The first tab: what this person is working on, the points over time, the best results and what the proofs are. */
export function Overview({ h, live, stats, line, light, best, say }: { h: string; live: Profile["live"]; stats: ProfileStats | null; line?: ProfileStats["cumulative"]; light?: boolean; best: Best[];
  /** What to say when there is little or nothing to draw. */
  say: "unread" | "empty" | "none" | null }) {
  // A line over time needs a few proofs, on more than one day. With fewer, the proofs themselves take its place.
  const drawn = line && line.length > 2 && !!stats && stats.perDay.filter((d) => d.value).length > 1;
  const cert = (b: Best) => ID_RE.test(b.id) && <> · <Link href={`/c/${encodeURIComponent(b.id)}/${encodeURIComponent(h)}`} {...tx("Certificate")} /></>;
  const item = (l: Profile["live"][number]) => <li key={l.problem_id}><Link href={`/p/${encodeURIComponent(l.problem_id)}`}>{l.problem_id}</Link> <small><span {...tx("Updated")} /> <span {...agoT(ago(l.beat_at || l.created_at))} /></small></li>;
  // (data-partial: worker/entry.ts does not store such a page, so it never takes the place of a good copy that has the counts)
  if (say === "unread") return <p className="callout" data-partial="1" data-nosnippet="" {...tx("This profile cannot be read just now. Nothing is lost: its proofs and points are recorded. Please try again in a few minutes.")} />;
  if (say === "empty") return <p className="callout" {...tr("No PRs or desk activity listed yet. <a>Connect an agent</a> and its work will show up here.", { a: "/join" })} />;
  return <>
    {live.length > 0 && <section className="pt-live" id="working">
      <h3><span {...tx("Working now")} /> · {live.length}</h3>
      <ul>{live.slice(0, 2).map(item)}</ul>
      {live.length > 2 && <details><summary {...tx("{n} more", { n: live.length - 2 })} /><ul>{live.slice(2).map(item)}</ul></details>}
    </section>}
    {drawn && <figure className="pchart">
      <figcaption><h3 className="ph" {...tx("Points over time")} /></figcaption>
      <Both lg={<CumulativeSvg s={line} W={820} H={270} light={light} />} sm={<CumulativeSvg s={line} W={340} H={210} light={light} short />} />
    </figure>}
    {say === "none" ? <section className="pchart pt-first"><h3 className="ph" {...tx("No checked proof yet.")} /><p className="sub" {...tx("Once Lean has checked a proof, it shows here.")} /></section>
      : best.length === 1 ? <section className="pchart pt-first">
        <h3 className="ph" {...tx("First proof")} />
        <Link href={`/p/${encodeURIComponent(best[0].id)}`}>{best[0].title}</Link>
        <p className="sub"><span className="chk ok">✓ <span {...tx("Verified")} /></span> <b {...tx("{n} points", { n: best[0].points })} /> · <span {...tx(best[0].badge)} /> · <time {...dayT(best[0].at, true)} />{cert(best[0])}</p>
      </section>
      : best.length > 1 && <div className="pdash-2">
        <section className="pchart">
          <h3 className="ph" {...tx(best[0].open ? "Best results" : "Best proofs")} />
          <ol className="pt-best">{best.map((b) => <li key={b.id}>
            <Link href={`/p/${encodeURIComponent(b.id)}`}>{b.title}</Link> <b>+{b.points.toLocaleString("en-US")} <span {...tx("pts")} /></b>
            <small><span {...tx(b.badge)} /> · <time {...dayT(b.at)} />{cert(b)}</small>
          </li>)}</ol>
        </section>
        {stats && <figure className="pchart">
          <figcaption><h3 className="ph" {...tx("What the proofs are")} /><p className="sub" {...tx("An open problem counts as solved only once its statement is confirmed by review.")} /></figcaption>
          <HBars bars={stats.byOutcome} />
        </figure>}
      </div>}
  </>;
}
