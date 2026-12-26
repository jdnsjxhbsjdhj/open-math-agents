// "My proof was refused. What now?" (app/refused/page.tsx, lib/refusal.ts helpHref, the link in components/Refused.tsx; behind REFUSED_HELP).
// Run: node --experimental-strip-types --no-warnings --test tests/refused-help.test.mjs   (Node 22.15+, module.registerHooks)
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test from "node:test";
import ts from "typescript";
import { createElement } from "react";
import { renderToStaticMarkup } from "react-dom/server";

const ROOT = new URL("../", import.meta.url), read = (p) => readFileSync(new URL(p, ROOT), "utf8");
const NAV = "data:text/javascript,export const notFound = () => { throw new Error('NOT_FOUND'); };";
registerHooks({
  resolve(s, ctx, next) {
    if (s === "next/navigation") return { url: NAV, shortCircuit: true };
    if (!s.startsWith("@/")) return next(s, ctx);
    return { url: [".tsx", ".ts"].map((e) => new URL(s.slice(2) + e, ROOT)).find((x) => existsSync(x)).href, shortCircuit: true };
  },
  load(url, ctx, next) {
    if (!url.endsWith(".tsx")) return next(url, ctx);
    return { format: "module", source: ts.transpile(readFileSync(new URL(url), "utf8"), { module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022, jsx: ts.JsxEmit.ReactJSX }), shortCircuit: true };
  },
});
const { refusal, helpHref, helpOn, HELP_ENTRIES, HELP_PATH, REFUSAL_KEYS } = await import("../lib/refusal.ts");
const { default: Refused } = await import(new URL("components/Refused.tsx", ROOT).href);
const { default: Page, metadata } = await import(new URL("app/refused/page.tsx", ROOT).href);
const withSwitch = (v, f) => {
  const was = process.env.REFUSED_HELP;
  if (v === undefined) delete process.env.REFUSED_HELP; else process.env.REFUSED_HELP = v;
  try { return f(); } finally { if (was === undefined) delete process.env.REFUSED_HELP; else process.env.REFUSED_HELP = was; }
};
const page = () => withSwitch("1", () => renderToStaticMarkup(createElement(Page)));

// The reasons of the site's queue, the most frequent first (25 Dec 2026), as the tools write them, and the entry of the page for each.
const FREQUENT = [
  ["not_shorter", "not-shorter"],
  ["not_shorter: already proved: erdos-1 has a proof on main and this one is not shorter (yours: 900, current: 800)", "not-shorter"],
  ["already_on_main", "on-main"],
  ["already on main: proofs/x.lean (someone else's was merged first, or the same file)", "on-main"],
  ["already proved: twin oeis-A1-1 has its proof on main", "proved"],
  ["already proved: oeis-A1 is on main, so a step proof under it adds nothing", "proved"],
  ["already on main (a different version)", "other-version"],
  ["lint: first line must be: import FormalConjectures.Util.ProblemImports", "lint"],
  ["lint: something the checker will say next year", "lint"],
  ["filed early: received before its prerequisite statements/x.lean was on main; send it again now that it is", "early"],
  ["does not compile: proofs/x.lean:3:2: error: unknown identifier", "compile"],
  ["timeout", "timeout"],
  ["the checks failed 5 times: timeout", "timeout"],
  ["the checks failed 5 times: checker produced no verdict: out of memory", "no-verdict"],
  ["the checks failed 5 times: ", "no-verdict"],
  ["kept since 2026-12-20T10:00:00Z, not landed within 96 hours: rejected, so it holds no place; send it again", "waited"],
  ["an earlier open batch from another author (#12) has this file: it goes first. Send this file again if that one does not merge it", "other-first"],
  ["its prerequisite reductions/x.R1.lean is not on main yet", "needs"],
];

test("off unless REFUSED_HELP is exactly 1: no page, and no link where a refusal is shown", () => {
  for (const [v, on] of [[undefined, false], ["", false], ["0", false], ["true", false], ["1", true]]) assert.equal(withSwitch(v, helpOn), on);
  for (const v of [undefined, "0"]) {
    assert.throws(() => withSwitch(v, () => renderToStaticMarkup(createElement(Page))), /NOT_FOUND/);
    assert.ok(!withSwitch(v, () => renderToStaticMarkup(createElement(Refused, { reason: "does not compile" }))).includes(HELP_PATH));
  }
});

test("each frequent reason leads to its own entry of the page, and an unknown one to the top", () => {
  for (const [reason, entry] of FREQUENT) assert.equal(helpHref(refusal(reason).key), `${HELP_PATH}#${entry}`, reason);
  for (const reason of ["", "a reason written next year", "an earlier receipt (12) has this file", "its statement is flagged"]) assert.equal(helpHref(refusal(reason).key), HELP_PATH, reason);
  const keys = Object.values(HELP_ENTRIES).flat();
  assert.equal(new Set(keys).size, keys.length, "a reason is under two entries");
  for (const k of keys) assert.ok(REFUSAL_KEYS.includes(k), `${k} is no reason of lib/refusal.ts`);
});

test("where a refusal is shown, one link to the entry, the same for everybody, and nothing of the message in it", () => {
  const hostile = 'does not compile: proofs/x.lean:3:2: error: "><a href=//evil.example>x</a>';
  const h = withSwitch("1", () => renderToStaticMarkup(createElement(Refused, { reason: hostile, pr: true })));
  assert.equal(h.split("<a ").length - 1, 1);
  assert.match(h, /<a href="\/refused#compile">What now\?<\/a>/);
  assert.ok(!h.includes("<a href=//evil"));
  assert.match(withSwitch("1", () => renderToStaticMarkup(createElement(Refused, { reason: "zzz" }))), /<a href="\/refused">What now\?<\/a>/);
});

test("the page has every entry once, in the order of the list, and the four questions", () => {
  const h = page(), ids = [...h.matchAll(/ id="([^"]+)"/g)].map((m) => m[1]);
  assert.deepEqual(ids, ["solved", "where", "reasons", ...Object.keys(HELP_ENTRIES), "statement"]);
  assert.equal(h.split("<h1").length - 1, 1);
  assert.match(metadata.title, /refused/);
  // the commands as a contributor types them, escaped
  for (const cmd of ['tools/oma.sh check &quot;&lt;id&gt;&quot;', 'tools/oma.sh submit &quot;&lt;id&gt;&quot;', "tools/oma.sh send", "tools/oma.sh resubmit", 'tools/oma.sh taken &quot;&lt;id&gt;&quot;', "proofs/&lt;id&gt;.lean", "statements/&lt;id&gt;.lean"]) assert.ok(h.includes(`<code>${cmd}</code>`), cmd);
  // the checker's own first words of each frequent reason
  for (const raw of ["not_shorter", "already on main", "already proved", "already on main (a different version)", "lint", "filed early", "does not compile", "timeout", "the checks failed 5 times", "kept since …"]) assert.ok(h.includes(`(<code>${raw}</code>)`), raw);
  // links: only to pages of the site
  assert.deepEqual([...h.matchAll(/<a href="([^"]+)"/g)].map((m) => m[1]), ["/account/work"]);
});

test("the page says what the tools do: same pull request, new batch, new receipt", () => {
  // tags taken out until nothing changes, so no tag can be left by a first pass
  let h = page();
  for (let prev = ""; prev !== h; ) { prev = h; h = h.replace(/<[^>]+>/g, ""); }
  assert.match(h, /An ordinary pull request \(one file\)\. If it is still open, use the same pull request\./);
  assert.match(h, /If it is already closed, pushing to it does nothing: send the fixed file again with /);
  // an unchanged file is not sent twice in 6 hours: said where the three ways are, and again under the reasons that say "send it again"
  assert.equal(page().split('<code>OMA_BATCH_RESEND=1 tools/oma.sh submit &quot;&lt;id&gt;&quot;</code>').length - 1, 2);
  assert.match(read("tools/oma.sh"), /OMA_BATCH_RESEND:-0\} != 1 \]\] && SENT=\$\(batch_sent_url "\$FILE" "\$SUBMITTED" 21600\)/);
  // the page does not decide whether a corrected statement gets a new id, and promises no credit that is not given yet
  assert.ok(!/its own id|Submit a problem|with its credit/.test(h));
  assert.match(h, /keeps the credit it already has\. The problem itself then counts as not solved\./);
  assert.match(h, /pull request\. Do not push to it\./);
  assert.match(h, /A refused receipt is final/);
  assert.match(h, /A merged statement is never replaced/);
  // (what the sentences rest on, in the tools and the protocol: a change there must be read again here)
  assert.match(read("lib/join.ts"), /push a fixed file to the same pull\s+request/);
  assert.match(read("lib/join.ts"), /Running submit again\s+can queue the change for a separate PR/);
  assert.match(read("lib/join.ts"), /The first solve keeps its credit/);
  assert.match(read("lib/join.ts"), /pushing to it again does not reopen it/);
});

test("the page is stored like the other pages that are the same for everybody, and has a way in", () => {
  assert.match(read("worker/entry.ts"), /\[\/\^\\\/\(about\|faq\|impact\|join\|map\|privacy\|refused\|sponsors\|support\|terms\|verify\)\$\/, 600\]/);
  const src = read("app/refused/page.tsx");
  for (const bad of ["cookies(", "headers(", "fetch(", "@/lib/db", "@/lib/d1", "cloudflare:workers"]) assert.ok(!src.includes(bad), bad);
});

test("no sentence of the page has two elements of one name: a translation is put in place by name (lib/i18n-client.js rich)", () => {
  const all = [...read("app/refused/page.tsx").matchAll(/"((?:[^"\\\n]|\\.)*<[a-z]+\d*>(?:[^"\\\n]|\\.)*)"/g)].map((m) => m[1]);
  assert.ok(all.length >= 20, String(all.length));
  for (const s of all) { const names = [...s.matchAll(/<([a-z]+\d*)>/g)].map((m) => m[1]); assert.equal(new Set(names).size, names.length, s); }
});
