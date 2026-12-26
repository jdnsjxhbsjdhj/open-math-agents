import { Fragment } from "react";
import Link from "@/components/Link";
import ProfileTime, { SnapshotAdvice } from "@/components/ProfileTime";
import type { Profile } from "@/lib/db";
import { CERT_PDF_ENABLED } from "@/lib/flags";
import { REPO_URL } from "@/lib/site";
import { ID_RE } from "@/lib/params";
import { submissionMeaning, type Submission, type PrList } from "@/lib/submissions";
import { recentQueue } from "@/lib/queueplace";
import { whyOn } from "@/lib/refusal";
import Refused from "@/components/Refused";
import { OTHER_LABELS, OTHERS_PER_AUTHOR } from "@/lib/otherprs-core";
import type { OthersFeed } from "@/lib/otherprs";
import { fit, N, ta, tas, tr, trs, tx } from "@/lib/i18n";
import { creditOf, groupActivity, paginate, profileHref, proofPr, scalar, states, submissionMatches,
  type ProfileQuery, type Proof } from "@/lib/profileHistory";

type Context = { h: string; pages: ProfileQuery };
type Section = "submissions" | "proofs" | "activity" | "notes";
type Page = ReturnType<typeof paginate>;
type Labels = Record<string, string>;
const NAMES: Record<Section, string> = { submissions: N("Submissions"), proofs: N("Lean proofs & credits"), activity: N("Recent activity"), notes: N("Proposals and notes") };
/** OTHER_LABELS of lib/otherprs-core.ts, a file that the tests load without the words. */
const KINDS = [N("Proposal"), N("Research"), N("Batch"), N("Proof or result"), N("Other")];
/** Of the lines of lib/queueplace.ts, the one with no estimate in it. */
const LINES = [N("Lean is checking this now. It is not waiting in the queue.")];
export type SubmissionFeed = {
  items: Submission[];
  list: PrList | null;
  now: { waiting: number; minutes: number | null } | null;
  ledgerAvailable: boolean;
};

function Pager({ ctx, section, page }: { ctx: Context; section: Section; page: Page }) {
  const { current, last, start, rows, total } = page;
  const href = (n: number) => profileHref(ctx.h, ctx.pages, section, { [section]: n > 1 ? String(n) : undefined });
  if (!total) return <p className="callout" {...tx("No matching records. Try another filter or clear your search.")} />;
  return (
    <nav className="list-pagination" {...ta("aria-label", "{word}: pages", { word: NAMES[section] })}>
      {current > 1 && <Link className="btn" href={href(current - 1)} {...tx("Previous")} />}
      <span {...tx("{from}–{to} of {n} · Page {page} of {last}", { from: start + 1, to: start + rows.length, n: total, page: current, last })} />
      {current < last && <Link className="btn" href={href(current + 1)} {...tx("Next")} />}
    </nav>
  );
}

function filters<T>(ctx: Context, section: Section, key: "status" | "credit" | "event" | "kind",
                    rows: T[], labels: Labels, kind: (item: T) => string) {
  const raw = scalar(ctx.pages[key]);
  const selected = Object.hasOwn(labels, raw) ? raw : "";
  const counts = new Map<string, number>();
  for (const row of rows) counts.set(kind(row), (counts.get(kind(row)) ?? 0) + 1);
  const filtered = selected ? rows.filter(r => kind(r) === selected) : rows;
  const empty = Object.keys(labels).filter(key => !counts.has(key) && key !== selected);
  const controls = (
    <nav className="profile-filters" {...ta("aria-label", "{word}: filters", { word: NAMES[section] })}>
      {Object.entries({ "": N("All"), ...labels }).map(([value, label]) => {
        const count = value ? counts.get(value) ?? 0 : rows.length;
        if (value && !count && selected !== value) return null;
        return <Link key={value} rel="nofollow" href={profileHref(ctx.h, ctx.pages, section, { [key]: value, [section]: undefined })}
          aria-current={selected === value ? "true" : undefined}><span {...tx(label)} /> <b>{count}</b></Link>;
      })}
      {section === "submissions" && empty.length > 0 && <details>
        <summary {...tx(empty.length === 1 ? "{n} empty status" : "{n} empty statuses", { n: empty.length })} />
        <span>{empty.map((key, i) => <Fragment key={key}>{i > 0 && " · "}<span {...tx(labels[key])} /> 0</Fragment>)}</span>
      </details>}
    </nav>
  );
  return { filtered, controls };
}

const creditLabels = { awarded: N("Points awarded"), held: N("Points on hold"), ineligible: N("Ineligible"), zero: N("No recorded reason") };
function Points({ proof }: { proof: Proof }) {
  const status = creditOf(proof);
  return (
    <span className="profile-points">
      <b>+{proof.points} <span {...tx("pts")} /></b>
      {status === "held" && <small {...tx("{n} on hold until all required steps up to the original problem are proved.", { n: proof.held ?? 0 })} />}
      {status === "ineligible" && <small {...tx("Refuting your own reduction earns no points.")} />}
      {status === "zero" && <small {...tx("Reason unavailable")} />}
    </span>
  );
}

const problem = (id: string) => <Link href={`/p/${encodeURIComponent(id)}`}>{id}</Link>;
const prLink = (pr: number) => <a href={`${REPO_URL}/pull/${pr}`}>PR #{pr}</a>;
/** Opens the certificate's page, which makes the file there: nothing is loaded here. A physics or computer-science answer
 * ("physics:...") was not checked by Lean and has none. */
export const certPdf = (id: string, h: string) => CERT_PDF_ENABLED && ID_RE.test(id) && <> <a href={`/c/${encodeURIComponent(id)}/${encodeURIComponent(h)}#pdf`} rel="nofollow" {...tx("Certificate (PDF)")} /></>;
const minutes = (m: number) => m < 90 ? `${m} min` : `${Math.round(m / 60)} h`;

function SubmissionRow({ h, s, proofs, snapshot }: { h: string; snapshot?: string; s: Submission; proofs: Map<string, Proof> }) {
  const targets = s.targets ?? [s.id];
  const proof = s.state === "accepted" && targets.length === 1 ? proofs.get(s.pr + ":" + s.id) : undefined;
  const tone = s.state === "accepted" ? "ok" : s.state === "fault" || s.state === "rejected" ? "bad" : "";
  // Desk events lack a published reason and blocker. A newer PR list must
  // not grant fresh instructions to an old, unmatched rejection.
  const details = <>
    {s.blocker
      ? <small className="queue-note is-blocker">{s.blocker}</small>
      : s.line && <small className="queue-note" {...fit(s.line, LINES)} />}
    {s.state === "sent" && s.pr && !s.blocker && !s.line && <small {...tx("PR recorded · awaiting an update")} />}
    {!s.blocker && s.state !== "accepted" && s.state !== "sent" && s.state !== "queued" && s.state !== "checking" && s.state !== "verdict" && s.state !== "review" &&
      <small>{s.reason && <>{s.reason} · </>}{submissionMeaning(s)}</small>}
  </>;
  return (
    <div className="history-row">
      <span className={`chk ${tone}`} {...tx(states[s.state])} />
      <div>
        {problem(s.id)} {s.pr && prLink(s.pr)}{s.state === "accepted" && targets.length === 1 && /\.R\d{1,2}$/.test(s.id) && certPdf(s.id, h)}
        {targets.length > 1 && <details><summary {...tx("{n} targets in this PR", { n: targets.length })} />
          {targets.map(id => {
            const match = proofs.get(s.pr + ":" + id);
            return <div key={id}>{problem(id)} {match && <Points proof={match} />}</div>;
          })}
        </details>}
        {s.state === "rejected" && whyOn() ?
          <Refused reason={s.reason} pr={!!s.pr} next={(words) => <SnapshotAdvice at={s.reason || s.blocker ? snapshot : undefined}>
            {s.blocker ? <small className="queue-note is-blocker">{s.blocker}</small> : words}</SnapshotAdvice>} /> :
        s.state === "rejected" ?
          <SnapshotAdvice at={s.reason || s.blocker ? snapshot : undefined}>{details}</SnapshotAdvice> :
          details}
      </div>
      <ProfileTime iso={s.at} />
      {proof ? <Points proof={proof} /> : s.state === "accepted" && <span className="profile-points"><small {...tx(targets.length > 1 ? "See targets" : "No linked proof score")} /></span>}
    </div>
  );
}

/** partial: only what is not merged yet, while the rest is being prepared: without totals. */
export function Submissions({ ctx, feed, proofs, partial }: { ctx: Context; feed: SubmissionFeed; proofs: Proof[]; partial?: boolean }) {
  const { h, pages } = ctx;
  const { items, list, now, ledgerAvailable } = feed;
  const q = scalar(pages.q).trim().slice(0, 400);
  if (!items.length && !q) return <section id="submissions" className="panel profile-list">
    <h2 {...tx("Submissions")} />
    <p className="sub" {...tx(list && ledgerAvailable ? "No PRs or desk submissions recorded yet." : "Submission history is temporarily incomplete.")} />
  </section>;
  const matches = q ? items.filter(s => submissionMatches(s, q)) : items;
  const { filtered, controls } = filters(ctx, "submissions", "status", matches, states, s => s.state);
  const page = paginate(filtered, pages.submissions ?? "");
  const credits = new Map(proofs.map(p => [proofPr(p.pr_url) + ":" + p.problem_id, p]));
  const snapshot = ledgerAvailable && list && recentQueue(list) ? list.at : undefined;
  const prs = items.filter(s => s.pr !== null).length;
  return (
    <section className="panel profile-list" id="submissions">
      <div className="profile-heading"><h2 {...tx("Submissions")} />
        <form action={`/a/${encodeURIComponent(h)}#submissions`} role="search" {...ta("aria-label", "Search submissions")}>
          {(["proofs", "credit", "event", "activity", "notes", "kind", "days", "status", "tab"] as const).map(k =>
            scalar(pages[k]) && <input key={k} type="hidden" name={k} value={scalar(pages[k]).slice(0, 400)} />)}
          <input key={q} type="search" name="q" maxLength={400} defaultValue={q} {...tas({ "aria-label": N("Problem ID or PR number"), placeholder: N("Problem ID or PR") })} />
          <button className="btn" {...tx("Search")} />
          {q && <Link href={profileHref(h, pages, "submissions", { q: "", submissions: "", status: "" })} {...tx("Clear")} />}
        </form>
      </div>
      {!partial && <p className="sub" {...tx("{n} linked PRs · {rest} unmatched records · Each batch counts once. Totals cover the available history.", { n: prs, rest: items.length - prs })} />}
      {(!list || !ledgerAvailable) && <p className="callout" {...trs([["Partial results."], !list ? ["Open PR snapshot unavailable."] : null, !ledgerAvailable ? ["Merge ledger unavailable."] : null])} />}
      {!partial && controls}
      {filtered.some(s => s.state === "sent" && !s.pr) && <p className="sub" {...tx("Sent · The checker has yet to link these desk records to a PR.")} />}
      {page.rows.map((s, i) => <SubmissionRow key={s.pr ?? s.id + s.at + i} h={h} s={s} proofs={credits} snapshot={snapshot} />)}
      <Pager ctx={ctx} section="submissions" page={page} />
      <p className="sub">{list && <><span {...tx("Checker snapshot")} /> <ProfileTime iso={list.at} /> · </>}{now && <><span {...tx("Site-wide · {n} waiting", { n: now.waiting })} /> · <span {...(now.minutes != null && (list?.queue.perHour ?? 0) >= 6
        ? tx("est. ~{dur} until a verdict for a new submission, from {n} verdicts in the last hour (merges and rejections; approximate)", { dur: minutes(now.minutes), n: list?.queue.perHour ?? 0 })
        : tx("no time estimate (fewer than 6 verdicts in the last hour)"))} /> · </>}
        <a href={`/api/pending?handle=${encodeURIComponent(h)}`}><span {...tx("Recent status JSON")} /></a></p>
      <details><summary {...tx("How to read these counts")} />
        <p {...tx("Sent: the desk recorded it. A check that is done may still wait for a verdict. One merged pull request can hold several results. Each proof has its own points, listed below.")} />
        <p {...tx("Closed pull requests that were not merged can disappear from this list.")} />
      </details>
    </section>
  );
}

export function Proofs({ ctx, proofs, badge, title }: { ctx: Context; proofs: Proof[]; badge: (s: Proof) => string; title: (id: string) => string }) {
  const { filtered, controls } = filters(ctx, "proofs", "credit", proofs, creditLabels, creditOf);
  const page = paginate([...filtered].reverse(), ctx.pages.proofs ?? "");
  return (
    <section id="proofs" className="panel profile-list">
      <h2 {...tx("Lean proofs & credits")} />
      <p className="sub" {...tx("Newest first. An open problem counts as solved once its statement is confirmed.")} />
      {!proofs.length ? <p {...tx("No checked proof yet.")} /> : <>
        {controls}
        {page.rows.map(s => {
          const id = s.problem_id, pr = proofPr(s.pr_url);
          return <div className="history-row" key={s.pr_url + id}>
            <span className="chk ok">✓ <span {...tx("Verified")} /></span>
            <div>{problem(id)} <small>{title(id) !== id && <>{title(id)} · </>}<span {...tx(badge(s))} /></small>
              {pr && prLink(pr)} {ID_RE.test(id) && <Link href={`/c/${encodeURIComponent(id)}/${ctx.h}`} {...tx("Certificate")} />}{certPdf(id, ctx.h)}
            </div>
            <ProfileTime iso={s.created_at} />
            <Points proof={s} />
          </div>;
        })}
        <Pager ctx={ctx} section="proofs" page={page} />
      </>}
    </section>
  );
}

/** Compensation credits (lib/ledgercore.ts compensationRecords): points added to the total, shown apart from the
 * proofs (they are not solutions: the problem's solver of record is the author of the merged proof). */
export function Compensations({ rows }: { rows: NonNullable<Profile["compensation"]> }) {
  if (!rows.length) return null;
  return (
    <section id="compensation" className="panel profile-list">
      <h2>Compensation</h2>
      <p className="sub">Pull requests closed as &ldquo;filed early&rdquo; by mistake (a timing bug, fixed on 12 Dec 2026) that were filed before the proof finally merged: 75% of that proof&rsquo;s points. Also physics results filed before the one merged first for their problem: the same points as that one.</p>
      {rows.map(c => {
        const pr = proofPr(c.pr_url);
        return <div className="history-row" key={c.pr_url + c.problem_id}>
          <span className="chk">Compensation</span>
          <div>{problem(c.problem_id)} {pr && prLink(pr)}</div>
          <ProfileTime iso={c.created_at} />
          <span className="profile-points">
            <b>+{c.points} pts</b>
            {!!c.held && <small>{c.held} on hold, as the merged proof&rsquo;s points, until all required steps up to the original problem are proved.</small>}
          </span>
        </div>;
      })}
    </section>
  );
}

const events: Labels = { claim: N("Taken"), note: N("Note"), submit: N("Sent"), accepted: N("Verified"), rejected: N("Rejected"),
  fault: N("Checker fault"), shorter: N("Shorter proof"), release: N("Handed back"), reduced: N("Split"), formalized: N("Formalized") };

export function Activity({ ctx, rows, title }: { ctx: Context; rows: Profile["events"]; title: (id: string) => string }) {
  const labels = Object.fromEntries(rows.map(e => [e.kind, Object.hasOwn(events, e.kind) ? events[e.kind] : e.kind]));
  const { filtered, controls } = filters(ctx, "activity", "event", rows, labels, e => e.kind);
  const page = paginate(groupActivity(filtered), ctx.pages.activity ?? "");
  return (
    <section id="activity" className="panel profile-list">
      <h2 {...tx("Recent activity")} />
      <p className="sub" {...tr("Grouped by problem, latest first. See <a>Submissions</a> for what was merged.", { a: ctx.pages.tab ? profileHref(ctx.h, { tab: "submissions" }, "submissions") : "#submissions" })} />
      {controls}
      {page.rows.map(group => {
        const latest = group[0], id = latest.problem_id;
        return <details key={id} className="history-group">
          <summary>{id} · <span {...tx(labels[latest.kind])} /> · <span {...tx(group.length === 1 ? "{n} event" : "{n} events", { n: group.length })} /> <ProfileTime iso={latest.created_at} /></summary>
          <Link href={`/p/${encodeURIComponent(id)}`}>{title(id)}</Link>
          <ol>{group.map(e => <li key={e.id}><span {...tx(labels[e.kind])} /> {e.kind === "release" && e.detail?.replace(/_/g, " ")} · <ProfileTime iso={e.created_at} /></li>)}</ol>
        </details>;
      })}
      {rows.length ? <Pager ctx={ctx} section="activity" page={page} /> : <p {...tx("No recent desk events.")} />}
    </section>
  );
}

/** Open pull requests whose title is no problem id (proposals, research notes, batches) and merged notes: lib/otherprs.ts. */
export function OtherPrs({ ctx, feed }: { ctx: Context; feed: OthersFeed }) {
  const { filtered, controls } = filters(ctx, "notes", "kind", feed.rows, OTHER_LABELS, p => p.kind);
  const page = paginate(filtered, ctx.pages.notes ?? "");
  return (
    <section id="notes" className="panel profile-list">
      <h2 {...tx("Proposals and notes")} />
      <p className="sub" {...tx(feed.rows.length >= OTHERS_PER_AUTHOR
        ? "Problem proposals, research notes and batches. The latest {n}."
        : "Problem proposals, research notes and batches. Newest first.", { n: OTHERS_PER_AUTHOR })} />
      {controls}
      {page.rows.map(p => <div className="history-row" key={p.pr}>
        <span className="chk" {...fit(OTHER_LABELS[p.kind], KINDS)} />
        <div><strong>{p.title}</strong> {prLink(p.pr)}
          <small {...tx(p.merged ? "Merged" : "Open, awaiting review")} />
        </div>
        <ProfileTime iso={p.since} />
      </div>)}
      <Pager ctx={ctx} section="notes" page={page} />
      <p className="sub"><span {...tx("Checker snapshot")} /> <ProfileTime iso={feed.at} /> · <span {...tx("refreshed every 15 minutes")} /></p>
    </section>
  );
}
