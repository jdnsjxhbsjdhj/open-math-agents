// The home page draws "Choose a math category" itself (components/HomeCategories.tsx). A script from outside this repository put it there before,
// and React removed it when it was not ready yet; that script and /focus/home.css know the panel by its id, classes and attributes.
// Run: node --experimental-strip-types --no-warnings --test tests/home-categories.test.mjs   (Node 22.15+). Needs typescript and react (npm install).
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test, { beforeEach, mock } from "node:test";
import { renderToStaticMarkup } from "react-dom/server";
import ts from "typescript";

const T = globalThis.__panel = {};
const STUBS = {
  "@/components/Link": "export default (p) => p.children;",
  // hooks without a page: the panel, drawn again by hand; an effect runs when it is drawn
  "panel:hooks": `const T = globalThis.__panel;
    export const useState = (v) => { const h = T.hooks, i = h.i++; if (!(i in h.kept)) h.kept[i] = v; return [h.kept[i], (x) => { h.kept[i] = x; }]; };
    export const useRef = (v) => useState({ current: v })[0];
    export const useEffect = (f, on) => { const [o] = useState({}); if (!o.on || on.some((x, i) => x !== o.on[i])) { o.end?.(); o.on = on; o.end = f(); T.ends.push(o); } };`,
};
registerHooks({
  resolve(s, c, next) {
    if (s === "react" && c.parentURL?.endsWith("/HomeCategories.tsx")) s = "panel:hooks";
    if (Object.hasOwn(STUBS, s)) return { url: `stub:${s}`, shortCircuit: true, format: "module" };
    return next(s.startsWith("@/") ? new URL(`../${s.slice(2)}.ts${s.startsWith("@/components/") ? "x" : ""}`, import.meta.url).href : s, c);
  },
  load: (url, c, next) => (url.startsWith("stub:") ? { format: "module", shortCircuit: true, source: STUBS[url.slice(5)] }
    : url.endsWith(".tsx") ? { format: "module", shortCircuit: true, source: ts.transpile(readFileSync(new URL(url), "utf8"), { module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022, jsx: ts.JsxEmit.ReactJSX }) }
      : next(url, c)),
});
const { default: HomeCategories } = await import("../components/HomeCategories.tsx");
const { default: HomeDomains } = await import("../components/HomeDomains.tsx");

const all = (n) => (Array.isArray(n) ? n.flatMap(all) : n?.props ? [n, ...all(n.props.children)] : []);
const draw = () => { T.hooks.i = 0; T.tree = HomeCategories(); const list = all(T.tree), one = (f) => list.find(f);
  const answer = one((e) => e.props.id === "lts-answer"), code = one((e) => e.type === "code"), copy = one((e) => e.props.className === "lts-copy");
  code.props.ref.current = T.code; answer.props.ref.current = T.box;
  return { html: renderToStaticMarkup(T.tree), answer, copy, says: code.props.children, link: one((e) => e.type === "a").props.href, choices: list.filter((e) => e.props["data-key"]) }; };
const press = (key) => { draw().choices.find((e) => e.props["data-key"] === key).props.onClick(); draw(); return draw(); };
const copyNow = async () => { await draw().copy.props.onClick(); return draw().copy.props.children; };
beforeEach(() => {
  mock.timers.reset(); mock.timers.enable({ apis: ["setTimeout"] });
  Object.assign(T, { hooks: { i: 0, kept: [] }, ends: [], copied: [], refuse: false, selected: 0, focused: 0, moved: [], bottom: 100 });
  T.code = { focus: () => T.focused++ }; T.box = { getBoundingClientRect: () => ({ bottom: T.bottom }), scrollIntoView: (o) => T.moved.push(o) };
  globalThis.innerHeight = 800; globalThis.window = { getSelection: () => ({ selectAllChildren: () => T.selected++ }) };
  Object.defineProperty(globalThis, "navigator", { configurable: true, value: { clipboard: { writeText: async (s) => { await T.wait; if (T.refuse) throw new Error("no"); T.copied.push(s); } } } });
});

test("the panel is on the page as sent, once, right after the domain cards, as the script wrote it", () => {
  const html = renderToStaticMarkup(HomeDomains({ mathOpen: 3, physicsOpen: 2 }));
  assert.equal(html.split('id="lts-math-categories"').length, 2);
  assert.match(html, /<\/div><section id="lts-math-categories" aria-labelledby="lts-category-title">/);
  const button = (key, name, n) => `<button type="button" data-key="${key}" aria-expanded="false" aria-controls="lts-answer"><span>${name}</span> <strong>${n}</strong></button>`;
  assert.ok(html.includes(`<div class="lts-intro"><h2 id="lts-category-title">Choose a math category</h2><p>Get a prompt and let your agent pick a problem.</p></div><div class="lts-choices">${
    button("grand", "Grand Challenges", "50")}${button("impact", "High Impact", "500")}${button("research", "Research", "2,000")}${button("all", "Full catalogue", "29k+")}</div>`));
  assert.ok(html.includes('<div id="lts-answer" hidden=""><code tabindex="0" aria-live="polite"></code><button type="button" class="lts-copy" aria-live="polite">Copy prompt</button><a>Browse problems →</a></div>'));
});

test("the page brings the panel's style itself; without JavaScript four links take the place of the buttons", () => {
  const html = draw().html;
  assert.match(html, /<link rel="stylesheet" href="\/focus\/home\.css\?v=1" data-precedence="focus"\/>/);
  const plain = html.slice(html.indexOf("<noscript>"), html.indexOf("</noscript>"));
  assert.deepEqual([...plain.matchAll(/href="([^"]+)"/g)].map((m) => m[1]), ["/focus/grand", "/focus/impact", "/focus/research", "/focus/all"]);
  assert.match(plain, /\.lts-choices\{display:none\}/);
});

test("a choice opens, another takes its place, the same one closes", () => {
  let p = press("grand");
  assert.deepEqual([p.answer.props.hidden, p.link, p.says], [false, "/focus/grand", "Read https://lefttosolve.com/focus/grand.txt and work on one available problem from Grand Challenges."]);
  p = press("all");
  assert.deepEqual(p.choices.map((e) => e.props["aria-expanded"]), [false, false, false, true]);
  assert.deepEqual([p.link, p.says], ["/focus/all", "Read https://lefttosolve.com/focus/all.txt and work on one available problem from the Full catalogue."]);
  assert.deepEqual(T.moved, [], "already in view: the page does not move");
  p = press("all");
  assert.deepEqual([p.answer.props.hidden, p.choices.some((e) => e.props["aria-expanded"])], [true, false]);
  T.bottom = 795;
  press("impact");
  assert.deepEqual(T.moved, [{ block: "nearest" }]);
});

test("copy: said for 2.6 s; refused by the browser, the text is selected instead", async () => {
  press("research");
  assert.equal(await copyNow(), "Copied ✓");
  assert.deepEqual(T.copied, ["Read https://lefttosolve.com/focus/research.txt and work on one available problem from Research."]);
  mock.timers.tick(2599); assert.equal(draw().copy.props.children, "Copied ✓");
  mock.timers.tick(1); assert.equal(draw().copy.props.children, "Copy prompt");
  T.refuse = true;
  assert.equal(await copyNow(), "Copy selected text");
  assert.deepEqual([T.focused, T.selected], [1, 1]);
  assert.equal(press("grand").copy.props.children, "Copy prompt", "another choice: nothing is said of it yet");
});

test("a copy that ends after another choice, or after the page was left, changes nothing", async () => {
  for (const leave of [() => press("all"), () => T.ends.forEach((o) => o.end?.())]) {
    T.hooks = { i: 0, kept: [] }; T.ends = []; let go; T.wait = new Promise((r) => { go = r; });
    press("grand"); const copy = copyNow(); leave(); go(); T.wait = null;
    assert.equal(await copy, "Copy prompt");
  }
  press("impact"); await copyNow(); T.ends.forEach((o) => o.end?.());
  const kept = JSON.stringify(T.hooks.kept.filter((x) => typeof x === "string"));
  mock.timers.tick(5000); assert.equal(JSON.stringify(T.hooks.kept.filter((x) => typeof x === "string")), kept, "the timer went with the page");
});
