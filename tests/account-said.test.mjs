// What a person is told on the way through an account: every refusal of "Follow" and of "Submit a problem" has its translated
// sentence, a stop link cut short in an email is not called a confirmation, and the lists of a phone show whole letters. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/account-said.test.mjs   (Node 22.15+)
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test from "node:test";
import { renderToStaticMarkup } from "react-dom/server";
import ts from "typescript";

const read = (p) => readFileSync(new URL(`../${p}`, import.meta.url), "utf8");
const STUBS = {
  "next/navigation": "export const notFound = () => { throw new Error('404'); };",
  "@/lib/accountmail": "export const mailLinksOpen = () => true, mailSettings = () => ({ waiting: true });",
  "@/lib/auth": "export const authSettings = () => ({ passwords: false });",
  "@/components/Link": 'import { createElement } from "react"; export default (p) => createElement("a", p);',
  "@/components/LinkToken": 'export default (p) => p.none;',
};
registerHooks({
  resolve(s, ctx, next) {
    if (s in STUBS) return { url: `stub:${s}`, shortCircuit: true };
    if (s.startsWith("@/")) {
      const f = ["", ".ts", ".tsx", ".js"].map((e) => new URL(`../${s.slice(2)}${e}`, import.meta.url)).find((u) => /\.\w+$/.test(u.pathname) && existsSync(u));
      if (f) return { url: f.href, shortCircuit: true };
    }
    return next(s.startsWith(".") && ctx.parentURL?.startsWith("file:") && !/\.\w+$/.test(s) ? `${s}.ts` : s, ctx.parentURL?.startsWith("stub:") ? { ...ctx, parentURL: import.meta.url } : ctx);
  },
  load(url, ctx, next) {
    if (url.startsWith("stub:")) return { format: "module", source: STUBS[url.slice(5)], shortCircuit: true };
    if (url.endsWith(".tsx")) return { format: "module", shortCircuit: true, source: ts.transpileModule(readFileSync(new URL(url), "utf8"), { compilerOptions: { module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022, jsx: ts.JsxEmit.ReactJSX } }).outputText };
    return next(url, ctx);
  },
});
const { fitr } = await import("../lib/i18n.ts");
const LANG_FILES = ["fr", "es", "pt", "zh", "hi"].map((l) => [l, JSON.parse(read(`content/i18n/${l}.json`))]);

test("each refusal of Follow has its sentence, on the button and on the Following page", async () => {
  const { FOLLOW_ERRORS, notSaved } = await import("../lib/followcore.ts");
  const { NOT_SAVED } = await import("../lib/followwords.ts");
  for (const e of Object.keys(FOLLOW_ERRORS)) assert.ok(fitr(notSaved(e), NOT_SAVED), notSaved(e));
  for (const s of NOT_SAVED) for (const [l, words] of LANG_FILES) assert.ok(words[s], `${l}: ${s}`);
  assert.match(read("components/FollowingView.tsx"), /fit\(message, NOT_SAVED\)/);
  assert.match(read("components/FollowButton.tsx"), /const SAY = \[UNREAD, \.\.\.NOT_SAVED\];/);
});

test("each thing asked again by the form Submit a problem has its sentence", async () => {
  const { validateProposal } = await import("../lib/proposals-core.ts");
  const list = read("components/SubmitForm.tsx").match(/const SAID = \[([\s\S]*?)\n\];/)[1], said = [...list.matchAll(/N\("((?:[^"\\]|\\.)*)"\)/g)].map((m) => JSON.parse(`"${m[1]}"`));
  const bad = [{}, { title: "abc", statement: "x", why_open: "y", references: "foo", email: "x@" }, { references: Array.from({ length: 60 }, (_, i) => `https://example.org/${i}`).join("\n") }].flatMap((b) => validateProposal(b).errors);
  assert.ok(bad.length > 12);
  for (const e of bad) assert.ok(fitr(e.message, said), e.message);
  for (const s of said) for (const [l, words] of LANG_FILES) assert.ok(words[s], `${l}: ${s}`);
});

test("a stop link cut short says so, and is not a confirmation", async () => {
  const { default: Email } = await import("../app/account/email/page.tsx");
  const page = async (q) => renderToStaticMarkup(await Email({ searchParams: Promise.resolve(q) }));
  for (const q of [{ stop: "short" }, { stop: "" }, { stop: ["a", "b"] }]) {
    const html = await page(q);
    assert.match(html, /This link does not work/);
    assert.match(html, /untick the box in <a href="\/account\/work\?settings=open#email">your account settings<\/a>\./);
    assert.ok(!/onfirm|<form/.test(html), JSON.stringify(q));
  }
  assert.match(await page({}), /Confirm your email address[\s\S]*ask for another in/);
  assert.match(await page({ stop: "A".repeat(43) }), /Stop these emails\?[\s\S]*<form action="\/api\/mail\/unsubscribe" method="post">/);
  const done = await page({ done: "stopped", stop: "short" });
  assert.match(done, /These emails are off[\s\S]*Account settings/);
  assert.ok(!/untick/.test(done));
});

test("on a phone a list leaves its letters their whole height", () => {
  const [, height, pad] = read("app/globals.css").match(/main \.select \{ height: (\d+)px; padding-block: (\d+)px; \}/).map(Number);
  assert.ok(height - 2 * pad - 2 >= 24, "16px letters, g and y included");
});

test("my page: no zero for what could not be read", () => {
  const w = read("components/WorkView.tsx");
  assert.match(w, /<Kpi v=\{helped\.length \|\| \(w\.profile\.ok && w\.profile\.value\.complete\) \? n\(helped\.length\) : "—"\} l="problems others solved using your steps" \/>/);
  assert.match(w, /const helped = p\?\.contributed \?\? \[\];/);
});

test("the 14-day box alone: said beside it, and in the answer; what is stored is as before", () => {
  const box = read("components/AccountMail.tsx"), route = read("app/api/account/mail/route.ts"), late = box.slice(box.indexOf("function AlsoLate"));
  const beside = "It works only when the first box is ticked too.", said = [...box.match(/const NOTES[^=]*= \{([\s\S]*?)\n\};/)[1].matchAll(/N\("([^"]+)"\)/g)].map((m) => m[1]);
  assert.ok(late.includes(`tx("${beside}")`));
  assert.ok(said.some((s) => s.includes("stays off: it works only when the first box is ticked too.")));
  for (const s of [beside, ...said]) for (const [l, words] of LANG_FILES) assert.ok(words[s], `${l}: ${s}`);
  // (every combination and its answer: tests/bugs25.test.mjs)
  assert.match(route, /setAccepted\(me\.account\.account, ticked\)[\s\S]*setWaiting\(me\.account\.account, ticked && form\.get\("waiting"\) === "1"\)/);
});
