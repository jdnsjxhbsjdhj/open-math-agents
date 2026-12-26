// The other languages of the site (lib/i18n.ts, docs/languages.md): every sentence is in every language file, with the same
// values and elements, and the browser part puts it in place. Run: node --experimental-strip-types --no-warnings --test tests/i18n.test.mjs
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import vm from "node:vm";
process.env.NEXT_PUBLIC_LANGS = "1";
const { both, fit, fita, fitr, isLang, langCookie, langHead, LANGS, sentenceId, ta, tas, texts, tr, tx, num } = await import("../lib/i18n.ts");
const { CODES, langFile, readLang, sentences, tagsOf, varsOf } = await import("../scripts/build_i18n.mjs");
const source = (p) => readFileSync(new URL(`../${p}`, import.meta.url), "utf8");
const used = await sentences(), all = [...used.keys()];
const tables = Object.fromEntries(CODES.map((c) => [c, readLang(c)]));
const forms = (v) => (v === null ? [] : typeof v === "string" ? [v] : Object.values(v));
const sorted = (s) => s.split(" ").sort().join(" ");

test("every sentence of the site is in every language file, and nothing else is", () => {
  assert.ok(all.length > 600, `only ${all.length} sentences found`);
  for (const c of CODES) {
    const missing = all.filter((s) => !Object.hasOwn(tables[c], s)), extra = Object.keys(tables[c]).filter((s) => !used.has(s));
    assert.deepEqual(missing, [], `${c}: run node scripts/build_i18n.mjs --todo`);
    assert.deepEqual(extra, [], `${c}: no longer used, run node scripts/build_i18n.mjs --todo`);
  }
});

test("a translation has the values and the elements of the English sentence, and is not empty", () => {
  for (const c of CODES) for (const [s, v] of Object.entries(tables[c])) {
    if (v !== null && typeof v !== "string") assert.ok(varsOf(s).split(" ").includes("n") && typeof v.other === "string", `${c}: forms need {n} and "other": ${s}`);
    for (const t of forms(v)) {
      assert.ok(t.trim(), `${c}: empty: ${s}`);
      assert.equal(varsOf(t), varsOf(s), `${c}: other {values}: ${s}`);
      assert.equal(sorted(tagsOf(t)), sorted(tagsOf(s)), `${c}: other elements: ${s}`);
      const open = [];
      for (const [, end, name] of t.matchAll(/<(\/?)([a-z]+\d*)>/g)) if (!end) { if (!name.startsWith("br")) open.push(name); } else assert.equal(open.pop(), name, `${c}: elements crossed: ${s}`);
      assert.deepEqual(open, [], `${c}: an element is not closed: ${s}`);
      assert.ok(!/<(?!\/?(?:a|b|i|em|code|span|br)\d*>)/.test(t), `${c}: another element: ${s}`);
    }
  }
});

test("the words of the glossary are used", () => {
  const RE = { proof: /\bproofs?\b/i, reduction: /\breductions?\b/i, statement: /\bstatements?\b/i, points: /\bpoints\b(?! to look at)/i, credit: /\bcredit(?:s|ed)?\b/i, queue: /\bqueue\b/i };
  for (const c of CODES) {
    const g = JSON.parse(source(`content/i18n/glossary/${c}.json`));
    assert.deepEqual(Object.keys(g.check), Object.keys(RE));
    for (const [term, re] of Object.entries(RE)) {
      assert.ok(g.terms[term], `${c}: no word for ${term}`);
      for (const [s, v] of Object.entries(tables[c])) if (s.split(/<[^>]*>|\{\w+\}/).some((part) => re.test(part))) for (const t of forms(v))
        assert.ok(g.check[term].some((w) => t.toLowerCase().includes(w.toLowerCase())), `${c}: "${term}" is not said as in the glossary: ${s}`);
    }
  }
});

test("no two sentences share a mark", () => {
  assert.equal(new Set(all.map(sentenceId)).size, all.length);
});

test("what a page is given: the English text, marked, escaped", () => {
  assert.deepEqual(tx("{n} results", { n: 1234 }), { "data-t": sentenceId("{n} results"), "data-v": '{"n":1234}', suppressHydrationWarning: true, children: "1,234 results" });
  assert.equal(num(12345).children, "12,345");
  const r = tr("See <a>{who}</a> & more", { a: '/x?"<' }, { who: "<img src=x onerror=1>" });
  assert.equal(r.dangerouslySetInnerHTML.__html, 'See <a href="/x?&quot;&lt;">&lt;img src=x onerror=1&gt;</a> &amp; more');
  for (const bad of ["javascript:alert(1)", "//evil.example", "http://a.example"]) assert.throws(() => tr("<a>x</a>", { a: bad }));
  assert.match(tr("<a>x</a>", { a: "https://example.org" }).dangerouslySetInnerHTML.__html, /target="_blank" rel="noreferrer"/);
  assert.equal(ta("title", "Menu").title, "Menu");
  assert.equal(tas({ title: "Menu", "aria-label": "Search" })["data-ta"], `title:${sentenceId("Menu")};aria-label:${sentenceId("Search")}`);
});

test("a value says how it is read: a day, a duration, another sentence of the file", () => {
  assert.equal(tx("Since {day}", { day: "2026-12-21" }).children, "Since 21 December");
  assert.equal(tx("“{q}”", { q: "2026-12-21" }).children, "“2026-12-21”"); // (what a person typed is never read)
  assert.equal(tx("{dur} old", { dur: "3 h 20 min" }).children, "3 h 20 min old");
  const js = source("lib/i18n-client.js"), text = js.slice(js.indexOf("  function text(k, x)"), js.indexOf("  function put("));
  const say = (tag, k, x) => vm.runInNewContext(`${text}; text(k, x)`, { TAG: tag, k, x, D: { a: "Géométrie" }, id: (s) => (s === "Geometry" ? "a" : "z"), has: Object.hasOwn, Intl }).replace(/[\u00a0\u202f]/g, " ");
  assert.equal(say("fr", "day", "2026-12-21"), "21 décembre");
  assert.equal(say("fr", "dur", "45 minutes"), "45 minutes");
  assert.equal(say("es", "dur", "2 days"), "2 días");
  assert.equal(say("pt-BR", "dur", "1 hour"), "1 hora");
  assert.equal(say("fr", "dur", "3 h 20 min"), "3 h 20 min");
  assert.equal(say("fr", "word", "Geometry"), "Géométrie");
  assert.equal(say("fr", "word", "Knots"), "Knots");
  assert.equal(say("fr", "list", "GitHub, Google and X"), "GitHub, Google et X");
  assert.equal(say("zh-Hans", "list", "GitHub, Google and X"), "GitHub、Google 和 X");
  assert.equal(say("fr", "q", "Geometry"), "Geometry");
});

test("a text put together elsewhere is found again with its values, or stays as it is", () => {
  const list = ["Last merge {time}. {n} files are waiting.", "{q}, by its number"];
  assert.deepEqual(fit("Last merge 12:04 UTC. 1,234 files are waiting.", list), tx(list[0], { time: "12:04 UTC", n: 1234 }));
  assert.equal(fit("Erdős 535 (a.b), by its number", list).children, "Erdős 535 (a.b), by its number");
  assert.deepEqual(fit("Something else <b>", list), { children: "Something else <b>" });
});

test("the header's script asks for a file only with the cookie, signed in or not, and only for a language of the site", () => {
  const files = Object.fromEntries(CODES.map((c) => [c, `/x/${c}.js`]));
  const run = (cookie) => { let out = ""; vm.runInNewContext(langHead(files).dangerouslySetInnerHTML.__html, { document: { cookie, write: (s) => { out += s; } } }); return out; };
  assert.equal(run("lts_in=1; lts_lang=fr"), '<script charset="utf-8" src="/x/fr.js"></script>');
  assert.equal(run("lts_lang=hi"), '<script charset="utf-8" src="/x/hi.js"></script>');
  for (const c of ["", "lts_in=1", "lts_in=1; lts_lang=xx", "lts_in=1; lts_lang=en", 'lts_in=1; lts_lang="><b', "lts_in=1; xlts_lang=fr"]) assert.equal(run(c), "", c);
  assert.doesNotMatch(langHead(files).dangerouslySetInnerHTML.__html, /[<>]/);
  // from 1,024 characters on, React writes a text apart with its length, where worker/entry.ts must not cut
  assert.ok(langHead(Object.fromEntries(CODES.map((c) => [c, `/_next/static/media/${c}.12345678.js`]))).dangerouslySetInnerHTML.__html.length < 900);
});

test("the cookie says the language and nothing else; English removes it", () => {
  assert.match(langCookie("hi"), /^lts_lang=hi; Path=\/; Max-Age=31536000; Secure; SameSite=Lax$/);
  assert.match(langCookie("en"), /^lts_lang=; .*Max-Age=0;/);
  assert.ok(isLang("zh") && !isLang("de") && !isLang(null) && !isLang(["fr"]));
  assert.deepEqual(LANGS.map((l) => l.code), ["en", ...CODES]);
});

test("a language file is one script; a sentence that waits is left out of it", () => {
  const js = langFile("fr", { "Menu": "Menu", "New here": null });
  new vm.Script(js);
  assert.ok(js.includes(sentenceId("Menu")) && !js.includes(sentenceId("New here")));
  for (const c of CODES) new vm.Script(langFile(c, tables[c]));
});

test("off by default, and a page stored with the other setting is not served", () => {
  assert.match(source("lib/flags.ts"), /LANGS_ENABLED = process\.env\.NEXT_PUBLIC_LANGS === "1"/);
  assert.match(source("vite.config.ts"), /"process\.env\.LANGS_BUILD": JSON\.stringify\(LANGS_BUILD\)/);
  assert.match(source("worker/entry.ts"), /NEXT_PUBLIC_LANGS === "1" \? `\|langs=1\$\{process\.env\.LANGS_BUILD\}`/);
});

test("the texts of an element that holds other elements change where they stand", () => {
  const t = texts(["Verifiable at", "Disagree?"]);
  assert.deepEqual(t.text, ["Verifiable at", "Disagree?"]);
  assert.equal(t.mark["data-tl"], `${sentenceId("Verifiable at")} ${sentenceId("Disagree?")}`);
  const js = source("lib/i18n-client.js"), own = js.slice(js.indexOf("  function own("), js.indexOf("\n  }\n", js.indexOf("  function own(")) + 5);
  const nodes = [" · Verifiable at ", null, " · ", null, "Disagree?", null].map((v) => (v === null ? { nodeType: 1 } : { nodeType: 3, nodeValue: v }));
  nodes.forEach((n, i) => { n.nextSibling = nodes[i + 1] ?? null; });
  const D = { [sentenceId("Verifiable at")]: "Vérifiable sur" };
  vm.runInNewContext(`${own}; own(el, ids, {})`, { el: { firstChild: nodes[0] }, ids: t.mark["data-tl"].split(" "), D, has: Object.hasOwn, fill: (s) => s, pick: (x) => x });
  assert.deepEqual(nodes.map((n) => n.nodeValue), [" · Vérifiable sur ", undefined, " · ", undefined, "Disagree?", undefined]);
});

test("one word with two meanings, a sentence found again for an attribute or with a link, two marks on one element", () => {
  assert.equal(tx("Source⟨of a problem⟩").children, "Source");
  assert.notEqual(tx("Source⟨of a problem⟩")["data-t"], tx("Source")["data-t"]);
  assert.deepEqual(fita("title", "Follow ann", ["Follow {name}"]), ta("title", "Follow {name}", { name: "ann" }));
  assert.deepEqual(fita("title", "Other", ["Follow {name}"]), { title: "Other" });
  assert.deepEqual(fitr("See <a>PR 12</a>", ["See <a>PR {n}</a>"], { a: "/x" }), tr("See <a>PR {n}</a>", { a: "/x" }, { n: 12 }));
  assert.equal(fitr("Other", ["See {name}"]), null);
  const b = both(ta("title", "By {who}", { who: "a" }), tx("{n} points", { n: 3 }));
  assert.deepEqual(JSON.parse(b["data-v"]), { who: "a", n: 3 });
  assert.equal(b.children, "3 points"); assert.equal(b.title, "By a");
  assert.doesNotMatch(tr("<a>x</a>", { a: { href: "https://example.org", here: true } }).dangerouslySetInnerHTML.__html, /target/);
});

/** The browser part of one language, run on a page with a title and nothing else: `add` gives it elements, as they arrive. */
function browser(code, title = "", add = []) {
  const { document: doc, seen } = { document: { documentElement: { setAttribute() {} }, readyState: "complete", title, getElementById: () => null, addEventListener: (_, f) => { doc.ready = f; } }, seen: [] };
  class Observer { constructor(f) { this.f = f; seen.push(this); } observe() {} }
  vm.runInNewContext(langFile(code, tables[code]), { document: doc, MutationObserver: Observer, requestAnimationFrame: () => 0, Intl });
  doc.ready();
  seen[0].f([{ type: "childList", target: { nodeType: 9 }, addedNodes: add }]);
  return doc;
}
/** An element with these marks, inside (or not) something that is left in English. */
const element = (marks, text, inside) => ({ nodeType: 1, tagName: "SPAN", textContent: text, lang: "", matches: () => true, querySelectorAll: () => [],
  getAttribute: (k) => marks[k] ?? null, hasAttribute: (k) => k in marks, parentElement: { closest: (q) => (inside && q.split(",").includes(inside) ? {} : null) } });

test("the tab of the home page and of a search are in the reader's language, a problem's stays as it is", () => {
  const n = LANGS.length - 1, home = new Set(), found = new Set();
  for (const c of CODES) {
    const a = browser(c, "Left to Solve: 24,833 open math problems, attacked by AI agents").title, b = browser(c, "x · graphe · search · Left to Solve").title;
    assert.ok(!a.includes("open math problems") && /24.833/.test(a), `${c}: ${a}`);
    assert.ok(b.startsWith("x · graphe · ") && b.endsWith(" · Left to Solve") && !b.includes("· search"), `${c}: ${b}`);
    home.add(a); found.add(b);
    assert.equal(browser(c, "P versus NP · Left to Solve").title, "P versus NP · Left to Solve");
  }
  assert.equal(home.size, n); assert.equal(found.size, n);
  assert.match(source("app/page.tsx"), /title = N\("Left to Solve: \{n\} open math problems, attacked by AI agents"\)/);
  assert.match(source("app/search/page.tsx"), /N\("\{title\} · search"\)/);
});

test("what a page adds to a name in its tab is in the reader's language, the name stays", () => {
  for (const c of CODES) {
    const t = (s) => browser(c, `${s} · Left to Solve`).title;
    for (const end of ["(physics)", "(biology)", "(chemistry)", "(computer science)"]) {
      const x = t(`Ising model ${end}`);
      assert.ok(x.startsWith("Ising model") && x.endsWith(" · Left to Solve") && !x.includes(end), `${c}: ${x}`);
    }
    const n = t("OEIS conjectures: 1,234 problems"), list = t("Formalizations (full list)");
    assert.ok(n.startsWith("OEIS conjectures") && /1.?234/.test(n) && !/problems/.test(n), `${c}: ${n}`);
    assert.ok(list.startsWith(tables[c].Formalizations) && !list.includes("full list"), `${c}: ${list}`);
    for (const same of ["Ising model (2D)", "Ising model (second case)", "Two problems: 2 cases"]) assert.equal(t(same), `${same} · Left to Solve`, `${c}: a title with its own brackets`);
  }
});

test("the queue page translates what is said of the merger", () => {
  assert.match(source("app/live/queue/page.tsx"), /className="q-text" \{\.\.\.fit\(text, SAID\)\}/);
  const said = "Last merge {time}. {n} pull requests that passed are waiting to merge.";
  assert.ok(source("app/live/queue/page.tsx").includes(`N("${said}")`));
  assert.equal(fit("Last merge 02:33 UTC. 510 pull requests that passed are waiting to merge.", [said])["data-t"], sentenceId(said));
});

test("the address of a page that does not exist has the title of that page, not the home page's", () => {
  const F = ["p/[id]", "physics/p/[id]", "chemistry/p/[id]", "cs/p/[id]", "biology/p/[id]", "biology/challenges/[id]", "solved/[kind]", "programs/[source]", "news/[slug]", "letters/[slug]", "papers/[slug]", "proposed/[ref]"];
  assert.match(source("lib/seocore.ts"), /NOT_FOUND = \{ title: "Page not found" \}/);
  assert.match(source("app/not-found.tsx"), /"Page not found"/);
  for (const f of F) {
    const s = source(`app/${f}/page.tsx`), meta = s.slice(s.indexOf("export async function generateMetadata"));
    assert.match(meta, /NOT_FOUND/, f);
    assert.doesNotMatch(meta.slice(0, 2500), /return \{\};|: \{\};/, f);
  }
});

test("our words inside a link to a problem or a statement are read in the reader's language, the rest of it in English", () => {
  for (const inside of ["[data-e]", "a[href^='/p/']", null]) {
    const word = element({ "data-t": sentenceId("Merged") }, "Merged", inside), time = element({ "data-ago": "" }, "5 min ago", inside);
    browser("fr", "", [word, time]);
    assert.equal(word.textContent, "Fusionné"); assert.equal(word.lang, inside ? "fr" : "");
    assert.match(time.textContent, /^il y a 5/); assert.equal(time.lang, inside ? "fr" : "");
  }
});

test("a percentage and a list of amounts are written as the language does", () => {
  const e = element({ "data-t": sentenceId("{share} faster than usual."), "data-v": '{"share":"83%"}' }, "", null);
  browser("fr", "", [e]);
  assert.match(e.textContent, /^83\s%\s/u);
  const none = element({ "data-t": sentenceId("{n} open problems solved"), "data-v": '{"n":0}' }, "", null);
  browser("fr", "", [none]);
  assert.equal(none.textContent, "0 problème ouvert résolu");
  const prizes = Object.keys(tables.fr).find((s) => s.startsWith("Offered by the Clay Institute") && s.includes("{list}"));
  for (const [c, and] of [["fr", "$26,720 et £25"], ["es", "$26,720 y £25"], ["pt", "$26,720 e £25"]]) {
    const p = element({ "data-t": sentenceId(prizes), "data-v": '{"list":"$26,720 and £25"}' }, "", null);
    browser(c, "", [p]);
    assert.ok(p.textContent.includes(and), `${c}: ${p.textContent}`);
  }
});

test("the header's names for screen readers and the medals of a profile are translated", async () => {
  assert.doesNotMatch(source("app/layout.tsx") + source("components/ThemeToggle.tsx") + source("components/ProfileHistory.tsx"), /aria-label="[A-Z]|aria-label=\{section/);
  const { computeBadges } = await import("../lib/badges.ts");
  const { OTHER_LABELS } = await import("../lib/otherprs-core.ts");
  const list = (name) => [...source("components/ProfileBadges.tsx").split(`const ${name} = [`)[1].split("\n];")[0].split("];")[0].matchAll(/N\(("(?:[^"\\]|\\.)*")\)/g)].map((m) => JSON.parse(m[1]));
  for (const s of Object.values(OTHER_LABELS)) assert.ok(s in tables.fr, s);
  const day = (i) => `2026-12-${String(i).padStart(2, "0")}T10:00:00Z`, ids = Array.from({ length: 12 }, (_, i) => `p${i}`);
  const info = (id) => ({ outcome: "open", fields: [`F${id}`] });
  for (const k of [1, 12]) for (const ahead of [0, 1]) {
    const mine = ids.slice(0, k).map((id, i) => ({ problem_id: id, handle: "ann", polarity: "disproof", created_at: day(i + 2) }));
    const theirs = ahead ? Array.from({ length: 20 }, (_, i) => ({ problem_id: `q${i}`, handle: "bob", polarity: "proof", created_at: day(i + 1) })) : [];
    const board = [{ handle: "ann", points: 1200, solved: 12, disproofs: k }, ...(ahead ? [{ handle: "bob", points: 9000, solved: 20, disproofs: 20 }] : [])];
    const badges = computeBadges({ handle: "ann", board, records: [...mine, ...theirs], solutions: mine, events: [], info });
    assert.ok(badges.length >= 5);
    for (const b of badges) {
      assert.ok(fit(b.title, list("TITLES"))["data-t"], b.title);
      if (!b.sub.startsWith("×")) assert.ok(fit(b.sub, list("SUBS"))["data-t"], b.sub);
      const why = fit(b.why, list("WHYS"));
      assert.ok(why["data-t"], b.why); assert.equal(why.children, b.why); assert.equal(fit(b.title, list("TITLES")).children, b.title);
      const word = JSON.parse(fit(b.title, list("TITLES"))["data-v"] ?? "{}").word;
      if (word) assert.ok(word in tables.fr, word);
    }
  }
});
