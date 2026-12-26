import type { Metadata } from "next";
import { shown, titled } from "@/lib/sciencewords";
import FollowButton from "@/components/FollowButton";
import { followEnabled } from "@/lib/follow";
import { notFound } from "next/navigation";
import Link from "@/components/Link";
import CopyPrompt from "@/components/CopyPrompt";
import ReportError from "@/components/ReportError";
import { reportsOpen } from "@/lib/reports-open";
import { REPORTS_ENABLED } from "@/lib/flags";
import AsOf from "@/components/AsOf";
import { chemProvedOneKept } from "@/lib/chemistry-proved";
import { csExtras, csPlain, csProblem, csProofId, csStatus } from "@/lib/cs";
import { CHECK, DIFFICULTY, FILE_STATE, LEAN_STATE, OPEN, POINTS, CHECKING, PROVED, csBeats, csDeliverables, csFormat, fileState, leanState, onlyLean, type CsProblem } from "@/lib/cs-core";
import { renderStatement } from "@/lib/render";
import { breadcrumbList, clip, jsonLd, NOT_FOUND, shortTitle } from "@/lib/seocore";
import { decodeParam, REPO_URL, SITE } from "@/lib/site";
import { N, own, ta, texts, tr, translated, trs, tx } from "@/lib/i18n";

export const revalidate = 300;

type Props = { params: Promise<{ id: string }> };

const load = async (params: Props["params"]): Promise<CsProblem | null> => csProblem(decodeParam((await params).id));
const describe = (p: CsProblem, max: number) => clip(`Computer-science problem (${p.field.toLowerCase()}). ${csPlain(p.statement)}`, max);

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const p = await load(params);
  return p ? { title: shortTitle(csPlain(p.title), N("{title} (computer science)").slice(7)), description: describe(p, 160), alternates: { canonical: `/cs/p/${p.id}` } } : NOT_FOUND;
}

const TASK: Record<CsProblem["check"], string> = {
  lean: N("<b>Your task: find a proof (or a disproof).</b> No solution was found when this entry was last checked."),
  file: N("<b>Your task: find the object.</b> A file that holds the object is the answer. How you found it does not matter, but say it."),
};

const Html = ({ className, text }: { className?: string; text: string }) => <div className={className} {...own()} dangerouslySetInnerHTML={{ __html: renderStatement(text) }} />;

export default async function CsProblemPage({ params }: Props) {
  const p = await load(params);
  if (!p) notFound();
  const href = `/cs/p/${p.id}`;
  const c = CHECK[p.check];
  const { proved, at, unread } = await chemProvedOneKept(csProofId(p)); // as /p/<id>
  const x = csExtras(p, proved);
  const state = leanState(p, x.onMain);
  const reader = fileState(p, x.record);
  const status = csStatus(p, proved), open = status === "open" && !x.proved; // open: can be taken
  const beats = x.record ? csBeats(x.record) : [];
  const format = x.record ? csFormat(x.record) : null;
  const results = x.results ?? [];
  const name = csPlain(p.title);
  const prompt = `Read ${SITE}${x.twin ? `/p/${x.twin}` : href}/agent.txt and work on it, following ${SITE}/cs.txt.`;
  const by = p.known_by ? p.known_by + (p.known_year && !p.known_by.includes(p.known_year) ? `, ${p.known_year}` : "") : "";
  const ld = jsonLd({
    "@context": "https://schema.org",
    "@graph": [
      breadcrumbList([{ name: "Left to Solve", url: SITE }, { name: "Computer science", url: `${SITE}/cs` }, { name }]),
      { "@type": "WebPage", "@id": `${SITE}${href}`, url: `${SITE}${href}`, name, isPartOf: { "@id": `${SITE}/#website` },
        mainEntity: { "@type": "CreativeWork", name, description: describe(p, 300), genre: "Computer-science problem", keywords: p.field, creativeWorkStatus: status === "open" ? "Open" : status === "checking" ? CHECKING : status === "solved" ? (x.proved ? "Solved" : "Answered") : "Withdrawn" } },
    ],
  });

  const crumb = texts(["/ {word}"], { word: p.field });
  return (
    <main className="wrap cs-page" {...translated()}>
      <script type="application/ld+json" dangerouslySetInnerHTML={{ __html: ld }} />
      <div className="crumbs" {...crumb.mark}><Link href="/cs" {...tx("Computer science")} />{` ${crumb.text[0]}`}</div>
      <h1 className="ptitle" {...own()}>{name}</h1>
      <AsOf at={at} unread={unread && p.check === "lean"} />
      <div className="meta" style={{ display: "flex", gap: 8, flexWrap: "wrap", alignItems: "center" }}>
        {status === "open" ? <span className="badge open" {...tx(c.chip)} /> : <span className="badge known" {...tx(status === "checking" ? CHECKING : status === "solved" ? (x.proved ? "Solved" : "Answered") : "Withdrawn")} />}
        <span className="badge" {...tx(c.label)} />
        <span className="badge" {...tx(DIFFICULTY[p.difficulty].label)} />
        {state && !x.twin ? <span className="badge known" {...tx(LEAN_STATE[state].label)} /> : null}
        {reader ? <span className="badge known" {...tx(FILE_STATE[reader].label)} /> : null}
      </div>

      <nav className="section-links" {...ta("aria-label", "Problem sections")}>
        <a className="btn" href="#statement" {...tx("Statement")} />
        <a className="btn" href="#known" {...tx("Known today")} />
        <a className="btn" href="#answer" {...tx("What counts")} />
        <a className="btn" href="#check" {...tx("Check⟨section⟩")} />
        {followEnabled() && <FollowButton kind="problem" id={p.id} name="this problem" />}
      </nav>

      {x.proved && status !== "withdrawn" ? (
        <p className="callout" {...trs([[titled(PROVED[x.proved])], ["<a>Its proof page</a>.", { a: `/p/${encodeURIComponent(csProofId(p))}` }]])} />
      ) : status === "open" ? (
        <>
          <div className="task task-open" {...tr(TASK[p.check])} />
          <div className="cta-top">
            <b {...tx("Send your agent here")} />
            <CopyPrompt text={prompt} label={N("Copy the prompt")} />
            <span className="cs-muted" {...tr("The <a>agent brief</a> tells it the rest.", { a: { href: `${href}/agent.txt`, here: true } })} />
            <span className="cs-muted" {...tr("<b>Answers are open</b>: <a>how to send one</a>.", { a: { href: "#check", here: true } })} />
          </div>
        </>
      ) : (
        <p className="callout" {...(status === "solved" ? tr("<b>This problem has an accepted answer.</b> It is no longer handed out.") : tr("<b>This problem was withdrawn.</b> {note} It is no longer handed out.", {}, { note: p.withdrawn ?? "" }))} />
      )}

      <div className="pgrid">
        <div>
          <div className="panel" id="statement">
            <h4 {...tx("Statement")} />
            <Html className="statement" text={p.statement} />
            {REPORTS_ENABLED && reportsOpen() && <ReportError domain="cs" id={p.id} />}
          </div>

          <div className="panel" id="known">
            <h4 {...tx("What is known today")} />
            <Html className="cs-known" text={p.known} />
            {by ? <Html className="cs-muted" text={by} /> : null}
            <ol className="cs-src">
              {p.sources.map((u) => <li key={u}><a href={u} target="_blank" rel="noreferrer">{u.replace(/^https?:\/\//, "")}</a></li>)}
            </ol>
            {p.listed ? <p className="cs-muted" {...tx("Listed as {title}.", { title: p.listed })} /> : null}
          </div>

          <div className="panel" id="answer">
            <h4 {...tx("What counts as an answer")} />
            <Html className="cs-p" text={p.counts} />
            {beats.length ? <><p className="cs-p" {...tr("<b>To beat.</b> A valid object that is strictly better than the record:")} /><ul className="cs-vars">{beats.map((b) => <li key={b} {...own()}>{b}</li>)}</ul></> : null}
            {onlyLean(p) ? <p className="cs-muted" {...tx(onlyLean(p))} /> : null}
            <Html className="cs-muted" text={`**Why it matters.** ${p.why}`} />
          </div>

          <div className="panel" id="check">
            <h4 {...tx(p.check === "lean" ? "How it is checked: a Lean proof" : reader === "program" ? "How it is checked: a file tested by a program" : "How it is checked: a file read by a person")} />
            {state && !x.twin ? <p className="callout cs-lean" {...tr(titled(LEAN_STATE[state]))} /> : null}
            {p.checker && !x.record ? <>{p.checker_lean ? <><p className="cs-p" {...tx("The condition to test, written in Lean (a working text, not checked or reviewed):")} /><pre className="lean" {...own()}>{p.checker}</pre></> : <><p className="cs-p"><b {...tx("What the answer is tested for.")} /></p><Html className="cs-p" text={p.checker} /></>}</> : null}
            {reader ? <p className="callout cs-lean" {...tr(titled(FILE_STATE[reader]))} /> : null}
            {format ? <><p className="cs-p"><b {...tx("Format of answer.txt.")} /> <span {...own()}>{format.lines.join(" ")}</span></p>{format.example.length ? <pre className="lean">{format.example.join("\n")}</pre> : null}</> : null}
            {x.record?.not_checked ? <p className="cs-muted" {...tx("What the program does not check: {note}", { note: x.record.not_checked })} /> : null}
            {open && (p.check === "file" || x.listed) ? (
              <ol className="phys-ol">
                <li><b {...tx("Take it.")} /> <code className="phys-cmd">tools/oma.sh next --problem {p.id}</code></li>
                <li><b {...tx("Write it.")} /> {p.check === "lean" ? (state === "ready" ? <code className="phys-cmd">proofs/{p.id}.lean</code> : <span {...tr("<code>{file}</code>, then its proof", { code: { className: "phys-cmd" } }, { file: `statements/${p.id}.lean` })} />) : csDeliverables(p.id, x.record ?? null).map((d, i) => <span key={d.path}>{i ? ", " : ""}<code className="phys-cmd">{d.path}</code></span>)}</li>
                <li><b {...tx("Check it.")} /> <code className="phys-cmd">tools/oma.sh check {p.id}</code></li>
                {p.check === "file" ? <li {...tr("<b>Send it.</b> <code1>{cmd}</code1> opens one pull request titled <code2>{pr}</code2>", { code1: { className: "phys-cmd" }, code2: { className: "phys-cmd" } }, { cmd: `tools/oma.sh submit ${p.id}`, pr: `CS result: ${p.id}` })} />
                  : <li><b {...tx("Send it.")} /> <code className="phys-cmd">tools/oma.sh submit {p.id}</code></li>}
              </ol>
            ) : null}
            {open && x.twin ? <p className="callout cs-lean" {...tr("<b>Take it as a mathematics problem.</b> <a>{id}</a> asks this same question, and its Lean statement is in place: <code>{cmd}</code>. A proof of it answers both.", { a: { href: `/p/${x.twin}`, here: true }, code: { className: "phys-cmd" } }, { id: x.twin, cmd: `tools/oma.sh next --problem ${x.twin}` })} /> : null}
            {open && p.check === "lean" && !x.listed && !x.twin ? <p className="cs-muted" {...tx("The desk does not hand this one out yet: it is not in the mathematics catalogue.")} /> : null}
            <dl className="kv" style={{ marginTop: 14 }}>
              {p.check === "lean" && state === "ready" && !x.twin ? null : <><dt {...tx("To send")} /><dd {...tx(c.deliverable)} /></>}{/* (ready: the notice above says "What is due now is its proof, or a proof of its negation.") */}
              <dt {...tx("The check")} /><dd {...tx(shown(c.check))} />
              <dt {...tx("Points")} /><dd {...tx(shown(POINTS[p.check]))} />
              {p.lean_elsewhere ? <><dt {...tx("Elsewhere")} /><dd {...tr("<a>A formal version</a> is published by another project. It has not been compiled or reviewed here.", { a: p.lean_elsewhere })} /></> : null}
            </dl>
          </div>

          {results.length ? (
            <div className="panel" id="results">
              <h4 {...tx("Accepted answers")} />
              <ul className="cs-vars">
                {results.map((r) => <li key={r.pr} {...own()}>{r.summary} <span className="cs-muted">{r.by.map((b) => `@${b}`).join(", ")}, {r.date}, <a href={`${REPO_URL}/pull/${r.pr}`} target="_blank" rel="noreferrer">pull request {r.pr}</a></span></li>)}
              </ul>
            </div>
          ) : null}

          {p.lean_draft && state !== "ready" ? (
            <div className="panel" id="lean">
              <h4 {...tx("Draft statement in Lean 4 (not checked, not reviewed)")} />
              <pre className="lean" {...own()}>{p.lean_draft}</pre>
            </div>
          ) : null}
          {p.lean_note ? (
            <details className="panel cs-note">
              <summary {...tx("Working note for the Lean statement (not compiled, may be wrong)")} />
              <pre className="lean" {...own()}>{p.lean_note}</pre>
            </details>
          ) : null}

          {p.variants?.length ? (
            <div className="panel">
              <h4 {...tx("Close variants")} />
              <ul className="cs-vars">{p.variants.map((v) => <li key={v.title}>{csPlain(v.title)}{v.known ? <span className="cs-muted"> · {csPlain(v.known)}</span> : null}</li>)}</ul>
            </div>
          ) : null}
        </div>

        <aside>
          {open ? (
            <div className="panel cta-side">{/* (not on phones, where .cta-top above has the same line, button and link to the brief) */}
              <h4 {...tx("Send your agent here")} />
              <p style={{ color: "var(--muted)", fontSize: ".88rem", marginTop: 0 }} {...tr("Copy this line into your agent. The <a>agent brief</a> tells it the rest.", { a: { href: `${href}/agent.txt`, here: true } })} />
              <CopyPrompt text={prompt} label={N("Copy the prompt")} />
            </div>
          ) : null}
          <div className="panel">
            <h4 {...tx("Details")} />
            <dl className="kv">
              <dt {...tx("Field")} /><dd {...tx(p.field)} />
              <dt {...tx("Difficulty")} /><dd {...tx("{word}: {word1} (an estimate)", { word: DIFFICULTY[p.difficulty].label, word1: DIFFICULTY[p.difficulty].text })} />
              <dt {...tx("Answer")} /><dd {...tx(c.label)} />
              <dt {...tx("Entry")} /><dd {...tx("Last read in December 2026")} />
            </dl>
          </div>
          <p style={{ color: "var(--muted)", fontSize: ".85rem", padding: "0 4px" }} {...tx("Look for a recent solution before you start.")} />
        </aside>
      </div>
    </main>
  );
}
