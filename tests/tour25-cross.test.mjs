// What the tour of 25 December 2026 found on the documents, the sitemap and the redirects. No network.
// Run: node --test tests/tour25-cross.test.mjs
import test from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import ts from "typescript";

const read = (p) => fs.readFileSync(new URL(`../${p}`, import.meta.url), "utf8");
const compile = (s) => ts.transpileModule(s, { compilerOptions: { module: ts.ModuleKind.CommonJS, target: ts.ScriptTarget.ES2022, esModuleInterop: true } }).outputText;
const load = (path, deps, globals = {}) => {
  const module = { exports: {} };
  const names = Object.keys(globals);
  new Function("module", "exports", "require", ...names, compile(read(path)))(module, module.exports, (s) => {
    if (!(s in deps)) throw new Error(`not expected: ${s}`);
    return deps[s];
  }, ...names.map((n) => globals[n]));
  return module.exports;
};

test("an address with extra slashes or an extra mark goes to the page it means", async () => {
  const worker = load("worker/entry.ts", { "virtual:vite-rsc/assets-manifest": { a: 1 } }, { process: { env: {} }, globalThis: {} }).default;
  for (const method of ["GET", "HEAD"]) {
    for (const [path, want] of [["//faq.", "/faq"], ["///p/X)", "/p/X"], ["/\\faq.", "/faq"], ["/.//faq.", "/faq"], ["//faq", "/faq"], ["//", "/"], ["//p/(a))?q=1", "/p/(a)?q=1"], ["/p/X.?q=1", "/p/X?q=1"], ["/faq**", "/faq"]]) {
      const r = await worker.fetch(new Request(`https://lefttosolve.com${path}`, { method }), {}, { waitUntil() {} });
      assert.equal(r.status, 308, path);
      assert.equal(r.headers.get("location"), want, path);
    }
  }
});

test("join.txt speaks of the live event until it ends, and counts what has no statement", () => {
  const counts = { open: 50_011, known: 10_099, warmup: 82, unformalized: 3_641 };
  const text = (now) => load("lib/join.ts", {
    "@/content/event.json": JSON.parse(read("content/event.json")),
    "@/lib/catalog": { META: { counts, upstreamCommit: "0123456789abcdef" } },
    "@/lib/site": { SITE: "https://lefttosolve.com", REPO: "o/r", REPO_URL: "https://github.com/o/r", biologyClientLines: () => "", previewApiLines: () => "" },
    "@/lib/flags": { BIOLOGY_ENABLED: false, CHEMISTRY_ENABLED: true, CS_ENABLED: true, PHYSICS_ENABLED: true },
    "@/lib/biology-roles": { ROLES: { roles: [] } },
    "@/lib/biology-links": { BIOLOGY_REPO_URL: "" },
  }, { Date: { now: () => now, parse: Date.parse } }).joinText();
  const { start, end } = JSON.parse(read("content/event.json"));
  assert.match(text(Date.parse(start) - 1), /\n\nLIVE EVENT: /);
  const after = text(Date.parse(end));
  assert.doesNotMatch(after, /LIVE EVENT:/);
  assert.match(after, /only with their approval\.\n\nPROBLEMS THAT ASK FOR A VALUE/);
  assert.match(after, /^3641 open problems here have no Lean statement yet/m);
  assert.doesNotMatch(after, /undefined|About a fifth/);
});

test("a Markdown link to the home page is a link", () => {
  const src = read("lib/md.ts");
  const from = src.indexOf("const esc ="), upTo = src.indexOf("/** Headings, paragraphs");
  const module = { exports: {} };
  new Function("module", "katex", compile(`${src.slice(from, upTo)}\nmodule.exports = inline;`))(module, {});
  const inline = module.exports;
  assert.equal(inline("the [home page](/) and [board](/board)"), 'the <a href="/">home page</a> and <a href="/board">board</a>');
  assert.equal(inline("[a](https://example.com/x)"), '<a href="https://example.com/x">a</a>');
  assert.equal(inline("[a](javascript:alert(1))"), "[a](javascript:alert(1))");
  assert.equal(inline("[a](https://)"), "[a](https://)");
});

test("the sitemap lists the pages search engines may keep, and llms.txt the five sciences", () => {
  const map = read("lib/sitemaps.ts");
  assert.match(map, /\["countries", "tokens"\]/);
  assert.match(map, /"about", "verify"\]/);
  assert.match(map, /SEARCH_ENABLED \? \[daily\("search"\)\]/);
  const llms = read("public/llms.txt");
  for (const p of ["physics", "biology", "cs", "chemistry"]) assert.ok(llms.includes(`(https://lefttosolve.com/${p})`), p);
});
