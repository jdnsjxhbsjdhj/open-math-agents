// The phone layout (last block of app/globals.css) and the long formulas of the statements (lib/render.ts markLong).
// Run: node --experimental-strip-types --no-warnings --test tests/mobile.test.mjs   (Node 22.6+)
import { test } from "node:test";
import assert from "node:assert/strict";
import { readdirSync, readFileSync } from "node:fs";
import { stripTypeScriptTypes } from "node:module";
import katex from "katex";

const read = (p) => readFileSync(new URL(`../${p}`, import.meta.url), "utf8");
const css = read("app/globals.css");
const START = "/* Phones, second pass";

test("the phone block changes nothing on a wider screen: one media query holds all of it", () => {
  assert.equal(css.split(START).length, 2);
  const block = css.slice(css.indexOf(START)).replace(/\/\*[\s\S]*?\*\//g, "").trim();
  assert.ok(block.startsWith("@media (max-width: 640px) {"));
  let depth = 0;
  const closed = [];
  [...block].forEach((c, i) => { if (c === "{") depth++; else if (c === "}" && --depth === 0) closed.push(i); });
  assert.deepEqual(closed, [block.length - 1]);
});

test("zoom is never blocked", () => {
  assert.doesNotMatch(read("app/layout.tsx"), /maximumScale|userScalable|maximum-scale|user-scalable/);
  assert.doesNotMatch(css, /touch-action:\s*none/);
});

test("a tap beside an open menu closes it and nothing else: a layer of the summary's own covers the page under the header", () => {
  const at = css.indexOf(".nav .drop[open] > summary::before {"), rule = css.slice(at, css.indexOf("}", at));
  assert.ok(at > 0);
  for (const part of ['content: ""', "position: fixed", "left: 0; right: 0; top: 60px", "height: calc(100dvh - 60px)", "z-index: 30"]) assert.ok(rule.includes(part), part);
  assert.ok(css.slice(css.lastIndexOf("@media", at), at).startsWith("@media (max-width: 760px) {")); // where the lists are fixed to the screen
  assert.match(css, /\.top \.wrap \{[^}]*height: 60px/); // the header it starts under
  assert.match(css, /\.drop \.menu \{[^}]*z-index: 40/); // the list stays above the layer
});

const src = read("lib/render.ts");
const markLong = await import("data:text/javascript," + encodeURIComponent(stripTypeScriptTypes(src.slice(src.indexOf("const LONG"), src.indexOf(": html;", src.indexOf("const LONG")) + 7)))).then((m) => m.markLong);
const tex = (s) => katex.renderToString(s, { output: "html", throwOnError: false });

test("a formula with a part too long for a phone may scroll, the others are left as they were", () => {
  const long = tex("p_{12}/p_4,p_{13}/p_4,p_{14}/p_4,p_{15}/p_4,p_{16}/p_4,p_{17}/p_4");
  assert.equal(markLong(long), long.replace('<span class="katex">', '<span class="katex long">'));
  for (const s of ["x", "a(x) = 8", "x \\ge 2", "\\sum_{i=1}^n x_i", "a + b + c + d + e + f + g + h + i + j + k + l + m + n + o + p + q"]) assert.equal(markLong(tex(s)), tex(s), s);
});

test("the full protocol of /join can be scrolled with the keyboard", () => {
  assert.match(read("app/join/page.tsx"), /<pre className="protocol" tabIndex=\{0\} role="region" \{\.\.\.ta\("aria-label", "[^"]+"\)\} lang="en">/);
});

test("what is written for agents is folded, whole, and closed at first", () => {
  for (const [file, summary, last] of [
    ["app/join/page.tsx", 'tx("Read the full protocol")', "{joinText()}"],
    ["app/p/[id]/page.tsx", 'tx("For agents: disprove it or split it")', "Once checked, each hypothesis becomes a step anyone can take."],
    ["app/physics/page.tsx", 'tx("How your agent works on one")', "Open questions are never marked solved by a computation."],
    ["app/biology/page.tsx", 'tx("How agents collaborate")', "who names the teammates and notes used."],
    ...["physics", "biology"].flatMap((k) => [
      [`app/${k}/p/[id]/page.tsx`, 'tx("The file your agent fills in: {file}"', "The result is credited to "],
      [`app/${k}/verify/page.tsx`, "For agents: files, commands and limits", "You can re-run any of them yourself."],
    ]),
  ]) {
    const page = read(file), at = page.lastIndexOf("<details", page.indexOf(summary)), part = page.slice(at, page.indexOf("</details>", at));
    assert.ok(at > 0 && part.includes("<summary") && part.includes(summary) && part.includes(last), file);
    assert.doesNotMatch(part.slice(0, part.indexOf(">")), /open/, file);
  }
  assert.match(read("app/biology/page.tsx"), /<\/summary>[^]*id="teams"/); // inside, so that /biology#teams opens it
});

// The menus (components/Nav.tsx) and the rows of tabs (components/PageTabs.tsx): with fewer entries, no page may lose its way in.
const nav = read("components/Nav.tsx"), tabs = read("components/PageTabs.tsx");
const inMenu = [...nav.matchAll(/\["(\/[^"]*)", N/g)].map((m) => m[1]), inTabs = [...tabs.matchAll(/\["(\/[^"]*)", N/g)].map((m) => m[1]);
const pages = (dir = "app", at = "") => readdirSync(new URL(`../${dir}`, import.meta.url), { withFileTypes: true }).flatMap((e) =>
  e.isDirectory() ? (/^(api|\[)/.test(e.name) ? [] : pages(`${dir}/${e.name}`, `${at}/${e.name}`)) : e.name === "page.tsx" ? [at || "/"] : []);
/** The pages that are neither in a menu nor in a row of tabs, and a file with their link. A new page: put it in one of the three. */
const ELSEWHERE = {
  "/": "app/layout.tsx", "/about": "app/layout.tsx", "/faq": "app/layout.tsx", "/privacy": "app/layout.tsx", "/terms": "app/layout.tsx",
  "/track": "app/live/queue/page.tsx", "/live/tokens": "components/ProblemTokens.tsx", "/contributors/hardest": "app/contributors/page.tsx", "/review": "app/contributors/page.tsx", "/compare": "components/WeekRanks.tsx", "/verify": "components/Credit.tsx",
  "/vote": "components/VoteHome.tsx", "/submit": "components/SubmitBand.tsx", "/proposed": "components/SubmitBand.tsx", "/propose": "app/papers/how/page.tsx",
  "/biology/challenges": "app/biology/page.tsx", "/biology/verify": "app/biology/page.tsx", "/physics/verify": "app/physics/page.tsx",
  "/refused": "lib/refusal.ts", "/login": "components/Nav.tsx", "/login/forgot": "app/login/page.tsx", "/account/work": "components/Nav.tsx", "/account": "components/Nav.tsx", "/account/following": "app/account/work/page.tsx",
};
const UNLINKED = ["/account/settings", "/account/email", "/login/reset", "/owner/proposals", "/owner/reports", "/owner/attempts", "/labs"]; // from a message, a redirect, or for the owner alone

test("every page is in a menu, in a row of tabs, or linked from the page named here", () => {
  const all = pages();
  for (const p of all) {
    if (inMenu.includes(p) || inTabs.includes(p) || UNLINKED.includes(p)) continue;
    assert.ok(ELSEWHERE[p], `${p}: no way in`);
    assert.ok(read(ELSEWHERE[p]).includes(`"${p}`), `${p}: its link is no longer in ${ELSEWHERE[p]}`);
  }
  for (const p of [...inMenu, ...inTabs]) assert.ok(p === "/#problems" || all.includes(p), `${p}: no such page`);
  // the first tab of each row is itself in a menu; the row is on each of its pages
  for (const row of tabs.matchAll(/"([^"]+)": \[(\[.*\])\],?\n/g)) {
    const hrefs = [...row[2].matchAll(/\["(\/[^"]*)"/g)].map((m) => m[1]);
    assert.ok(inMenu.includes(hrefs[0]) || row[1] === "Rankings", row[1]);
    for (const h of hrefs) assert.match(read(`app${h}/page.tsx`), new RegExp(`<(PageTabs of="${row[1]}"|LiveTabs) at="${h}"`), h);
  }
});

test("the header says where the page is", async () => {
  const { navPlace } = await import("../lib/navplace.ts");
  const lit = (path) => inMenu.map((h) => [h, navPlace(h, path)]).filter(([, v]) => v).map(([h, v]) => `${h} ${v}`).join();
  for (const [path, want] of [["/", ""], ["/prizes", "/prizes page"], ["/board", "/programs true"], ["/programs/OEIS", "/programs true"], ["/p/collatz", "/#problems true"], ["/live/queue", "/live true"], ["/feed", "/live true"],
    ["/papers/how", "/papers true"], ["/graveyard", "/research true"], ["/status", "/solved true"], ["/sponsors", "/support true"], ["/a/someone", "/contributors true"], ["/physics/p/x", "/physics true"], ["/faq", ""], ["/constructor", ""]]) assert.equal(lit(path), want, path);
  assert.deepEqual(["/account/work", "/account/following", "/login"].map((p) => navPlace("/account/work", p)), ["page", "true", null]);
  for (const p of inTabs) assert.notEqual(lit(p), "", `${p}: no menu is lit`);
});
