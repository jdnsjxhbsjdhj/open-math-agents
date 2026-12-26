// Where /account leads (lib/accounthome.ts, app/account/page.tsx): the work, or the settings with what there is to say. No network, no
// database; over HTTP: tests/signout.e2e.mjs.
// Run: node --experimental-strip-types --no-warnings --test tests/account-home.test.mjs
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { accountHome, settingsOpen } from "../lib/accounthome.ts";
import { ERRORS } from "../lib/authcore.ts";
const read = (f) => readFileSync(f, "utf8");

test("one page: /account leads to it, /account/settings to its settings, open; only known words of the query are kept", () => {
  assert.equal(accountHome({}), "/account/work");
  assert.equal(accountHome({}, true), "/account/work?settings=open");
  assert.equal(accountHome({ mail: "off" }, true), "/account/work?mail=off");
  for (const q of [{ utm_source: "x" }, { settings: "open" }, { error: ["a", "b"] }, { error: "" }, { done: "//evil.example" }, { mail: "https://evil.example" }]) assert.equal(accountHome(q), "/account/work");
  for (const [q, open] of [[{}, false], [{ show: "merged" }, false], [{ settings: "x" }, false], [{ settings: "open" }, true], [{ error: "forbidden" }, true], [{ linked: "github" }, true], [{ done: "add" }, true], [{ mail: "off" }, true]]) assert.equal(settingsOpen(q), open, JSON.stringify(q));
});

test("every message a route sends to /account is said at the top of the page, with the settings open", () => {
  for (const code of Object.keys(ERRORS)) assert.equal(accountHome({ error: code }), `/account/work?error=${code}`);
  assert.equal(accountHome({ linked: "github" }), "/account/work?linked=github");
  for (const said of ["saved", "unavailable"]) assert.equal(accountHome({ language: said }), `/account/work?language=${said}`);
  const settings = read("components/AccountSettings.tsx"), mail = read("components/AccountMail.tsx"), page = read("app/account/work/page.tsx");
  for (const code of ["signup", "add", "change", "reset", "unlink"]) { assert.equal(accountHome({ done: code }), `/account/work?done=${code}`); assert.match(settings, new RegExp(`^  ${code}: (?:N\\()?"`, "m")); }
  for (const [, code] of /const NOTES[^{]*\{([\s\S]*?)\n\};/.exec(mail)[1].matchAll(/^  (\w+):/gm)) assert.equal(accountHome({ mail: code }), `/account/work?mail=${code}`);
  assert.match(settings, /mail = mailNote\(q\.mail\)/);
  assert.ok(page.indexOf("<AccountSaid ") > 0 && page.indexOf("<AccountSaid ") < page.indexOf("<Soon "));
  assert.match(page, /open = settingsOpen\(q\)/);
});

test("no way round: the page never leads back to /account, and the two old addresses read nothing before leading on", () => {
  for (const f of ["app/account/page.tsx", "app/account/settings/page.tsx"]) {
    const home = read(f);
    assert.doesNotMatch(home, /cookies\(|accountFromCookie|deskCall|<main/, f);
    assert.match(home, /if \(!authEnabled\(\)\) notFound\(\);\s+redirect\(accountHome\(await searchParams/, f);
    assert.match(home, /export const dynamic = "force-dynamic"/, f);
  }
  for (const f of ["app/account/work/page.tsx", "components/AccountSettings.tsx", "components/WorkView.tsx"]) {
    assert.doesNotMatch(read(f), /(?:redirect\(|href=)\{?"\/account(?:\/settings)?"/, f);
    for (const [, to] of read(f).matchAll(/redirect\("([^"]+)"\)/g)) assert.equal(to, "/login", f);
  }
});

test("the settings wait for none of the work, and are there when it fails", () => {
  const page = read("app/account/work/page.tsx"), i = (x) => { const n = page.indexOf(x); assert.ok(n > 0, x); return n; };
  // the reads of the work are behind Suspense, what fails there is caught, and the settings are beside it, not inside
  assert.match(page, /<Otherwise instead=\{<Unread \/>\}><Suspense fallback=\{<WorkLoading \/>\}><Soon [^>]*\/><\/Suspense><\/Otherwise>/);
  assert.match(page, /now = open \|\| !work \|\| !handle, reading = readSettings\(me, cfg\), s = now \? await reading : null;/);
  const shell = page.slice(i("export default async function WorkPage"), i("/** Whose page this is"));
  assert.doesNotMatch(shell, /confirmName|readWork|await load\(/);
  assert.ok(i('redirect(unread ? "/login?error=unread" : "/login")') < i("readSettings(me, cfg)"));
  // only for the session just checked, never a name from the address
  assert.match(read("components/AccountSettings.tsx"), /pwAccount\(me\.idHash\)[\s\S]*linkState\(me\.idHash\)[\s\S]*<AccountMail session=\{me\.idHash\}/);
});

test("the work page, drawn as a profile: the figures of the column, the tabs, then one part for each; every chart in the first, then the lists", () => {
  const w = read("components/WorkView.tsx"), page = read("app/account/work/page.tsx"), css = read("app/globals.css"), rise = (xs) => xs.every((x, i) => x > (xs[i - 1] ?? 0));
  const at = ['<dl className="pt-figs">', '<nav className="pt-tabs"', '<div className="pt-parts">', '<section id="done"', '<section id="waiting"', '<section id="site-files"', '<section id="queue"', '<section id="proofs"', '<section id="desk"', '<section id="data"', "<WorkAnchor />"].map((x) => w.indexOf(x));
  assert.ok(rise(at), String(at));
  for (const c of ["<ProfileCharts ", "<RankSvg ", "<BoardSvg ", "<EventsSvg ", "<Footprint "]) assert.ok(w.indexOf(c, at[3]) > 0 && w.indexOf(c, at[3]) < at[4], c);
  // the six figures that were the page's first cards, none dropped
  assert.equal(w.slice(at[0], at[1]).split("<Fig ").length - 1, 6);
  // four tabs, each a plain link to a part that is in the page, in the order of the parts; the queue is a list of "Waiting"
  const tabs = [...w.match(/const TABS = \[(.*)\] as const;/)[1].matchAll(/\["(\w+)", N\("([^"]+)"\)\]/g)].map((m) => m.slice(1));
  assert.deepEqual(tabs, [["done", "Overview"], ["waiting", "Waiting"], ["proofs", "Proofs"], ["desk", "Desk"]]);
  assert.ok(rise(tabs.map(([k]) => w.indexOf(`<section id="${k}"`))));
  assert.match(w, /<a key=\{k\} href=\{`#\$\{k\}`\} aria-current=\{k === first \? "page" : undefined\}>/);
  assert.ok(rise(['<div className={on("waiting")}>', '<a href="#waiting"', '<a href="#site-files"', '<a href="#queue"', '<section id="waiting"'].map((x) => w.indexOf(x))));
  // what is not a tab is under "•••" beside the name, with the settings and the way out: the page has them before the work is read
  const head = page.slice(page.indexOf('<div className="pt-actions">'), page.indexOf("const Unread"));
  assert.ok(rise(['href="#settings"', "<SignOut />", '<summary className="btn"', 'href="#data"', 'href="#email"', "href={`/a/${encodeURIComponent(handle)}`}", 'href="/track"', 'href="/account/following"'].map((x) => head.indexOf(x))));
  assert.match(page, /<main className="wrap profile pt pt-own">/);
  assert.match(page, /<div className="eyebrow2" \{\.\.\.tx\("Only you can see this page"\)\} \/>/);
  // one part at a time without a script, and every part when scripts are off
  assert.ok(css.includes(".pt-parts > :not(.on) { display: none; }") && css.includes(".pt-parts:not(.js) > :is(:target, :has(:target)) { display: block; }"));
  assert.ok(page.includes("<noscript><style>{'.work-loading{display:none}.pt-parts>*{display:block!important}"));
});

test("nobody with points is told they have none; one notice for the late queue list; a new account is welcomed; the header knows at once", () => {
  const w = read("components/WorkView.tsx");
  assert.match(w, /at\.place === 0 \? points > 0 \|\| part \|\| !\(read \|\| onBoard\) \? late \? "by points, still being read" : "place not known just now" : "no place yet: no points"/);
  // read in part: never fewer points than the board gives, no place from part of the board, and no "0" for what was not read
  assert.match(w, /const points = part \? Math\.max\(own \?\? 0, onBoard\?\.points \?\? 0, sum === undefined \? 0 : sum \+ extraPoints\) : own \?\? onBoard\?\.points \?\? 0;/);
  assert.match(w, /part = read && !\(w\.profile\.ok && w\.profile\.value\.complete\);/);
  assert.match(w, /placeOf\(h, full \? board : null,/);
  assert.match(w, /const known = \(read && !part\) \|\| \(full && !!onBoard\);/);
  assert.match(w, /<ProfileCharts [^>]*\blight \/>/); // (9,000 proofs: 3 MB of marks without it)
  assert.match(w, /\{\(count\(k\) > 0 \|\| !unread\.length\) && <> · <span \{\.\.\.num\(count\(k\)\)\} \/><\/>\}/);
  assert.match(w, /niceTicks\(Math\.max\(10, worst\), 4\)/); // (always first: the axis still counts whole places)
  assert.equal(w.match(/<Stopped \/>/g).length, 1);
  assert.match(w, /const begin = w\.profile\.ok && w\.profile\.value\.complete && !proofs\.length && !points/);
  assert.match(w, /\{begin \? <div className="panel">\s*<h2 \{\.\.\.tx\("Welcome"\)\} \/>/);
  assert.match(read("components/SignedIn.tsx"), /on \? <script dangerouslySetInnerHTML=\{\{ __html: 'document\.documentElement\.setAttribute\("data-in",""\)' \}\} \/> : null/);
});

test("nothing of the settings is lost: one folded part at the end of the page, that opens without a script", () => {
  const s = read("components/AccountSettings.tsx"), w = read("components/WorkView.tsx"), page = read("app/account/work/page.tsx"), u = read("components/WorkUnlinked.tsx");
  for (const part of ["Linked logins", "/api/auth/unlink", "Link another account", "<AccountPassword", "<AccountMail", "<AccountLang", "<SignOut everywhere />", "your profile", 'action="/api/auth/logout"']) assert.ok(s.includes(part), part);
  // the ids are inside the folded part: a browser sent to one of them opens it by itself
  assert.match(s, /<details className="panel account-settings" open=\{open\}>\s*<summary[^]*?<div id="settings" className="prose">/);
  assert.match(read("components/AccountMail.tsx"), /<h2 id="email"[ >]/);
  assert.match(page, /<a className="btn" href="#settings" \{\.\.\.tx\("Settings"\)\} \/>\{out && <SignOut \/>\}/);
  assert.match(page, /\{mailReady\(\) && <a className="btn" href="#email" \{\.\.\.tx\("Email"\)\} \/>\}/);
  assert.match(u, /proof === "now" \|\| proof === "password" \? \(\s*<form method="post" action="\/api\/auth\/github\/start">\s*<input type="hidden" name="mode" value="link" \/>/);
  assert.match(u, /<details><summary \{\.\.\.tx\("What linking brings here[^]*Files sent with the desk[^]*Proposals sent with the form/);
});
