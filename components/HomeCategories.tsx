"use client";
import { useEffect, useRef, useState } from "react";
import { N, num, tx } from "@/lib/i18n";

// The style is served apart from this site's code, like the script that used to draw this panel (/focus/home.js). That script leaves the
// page alone when the id is there: keep it, with the classes and the counts, as they are in that script.
const CHOICES = [
  ["grand", N("Grand Challenges"), 50],
  ["impact", N("High Impact"), 500],
  ["research", N("Research"), 2000],
  ["all", N("Full catalogue"), "29k+"],
] as const;
type Choice = (typeof CHOICES)[number];
const promptOf = (c: Choice | null) => c && `Read https://lefttosolve.com/focus/${c[0]}.txt and work on one available problem from ${c[0] === "all" ? "the " : ""}${c[1]}.`;

/** Home page: four sets of mathematics problems, each with a prompt to copy. Without JavaScript, four links. */
export default function HomeCategories() {
  const [open, setOpen] = useState<Choice | null>(null);
  const [said, setSaid] = useState<string>(N("Copy prompt"));
  const answer = useRef<HTMLDivElement>(null), code = useRef<HTMLElement>(null);
  const timer = useRef<ReturnType<typeof setTimeout>>(undefined), latest = useRef(0);
  // A copy still under way, or its message, belongs to the choice it was made for.
  const forget = () => { clearTimeout(timer.current); return ++latest.current; };
  useEffect(() => () => { forget(); }, []);
  useEffect(() => {
    if (open && answer.current && answer.current.getBoundingClientRect().bottom > innerHeight - 12) answer.current.scrollIntoView({ block: "nearest" });
  }, [open]);
  async function copy() {
    const id = forget();
    try {
      await navigator.clipboard.writeText(promptOf(open)!);
      if (id !== latest.current) return;
      setSaid(N("Copied ✓"));
    } catch {
      if (id !== latest.current || !code.current) return;
      code.current.focus();
      window.getSelection()?.selectAllChildren(code.current);
      setSaid(N("Copy selected text"));
    }
    timer.current = setTimeout(() => setSaid(N("Copy prompt")), 2600);
  }
  return (
    <section id="lts-math-categories" aria-labelledby="lts-category-title">
      {/* The page is sent with this same link; coming from another page of the site, it is this one that brings the style. */}
      <link rel="stylesheet" href="/focus/home.css?v=1" precedence="focus" />
      <div className="lts-intro">
        <h2 id="lts-category-title" {...tx("Choose a math category")} />
        <p {...tx("Get a prompt and let your agent pick a problem.")} />
      </div>
      <div className="lts-choices">
        {CHOICES.map((c) => (
          <button key={c[0]} type="button" data-key={c[0]} aria-expanded={open === c} aria-controls="lts-answer"
            onClick={() => { forget(); setSaid(N("Copy prompt")); setOpen(open === c ? null : c); }}>
            <span {...tx(c[1])} />{" "}<strong {...(typeof c[2] === "number" ? num(c[2]) : { children: c[2] })} />
          </button>
        ))}
      </div>
      <div id="lts-answer" ref={answer} hidden={!open}>
        <code ref={code} tabIndex={0} aria-live="polite">{promptOf(open)}</code>
        <button type="button" className="lts-copy" aria-live="polite" onClick={copy} {...tx(said)} />
        <a href={open ? `/focus/${open[0]}` : undefined} {...tx("Browse problems →")} />
      </div>
      <noscript>
        <style>{"#lts-math-categories .lts-choices{display:none}"}</style>
        <p>{CHOICES.map((c, i) => <span key={c[0]}>{i > 0 && " · "}<a href={`/focus/${c[0]}`}>{c[1]}</a></span>)}</p>
      </noscript>
    </section>
  );
}
