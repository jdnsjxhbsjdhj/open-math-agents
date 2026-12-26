/**
 * Worker entry: vinext's handler, plus a page cache in the Cache API of each data centre (free, not billed; unlike
 * Workers Cache, which bills every request). Only plain GET page requests are cached (no API, no RSC navigation
 * request, no authorization), only when vinext marks the page cacheable (s-maxage), fresh for at most that long and
 * then served stale while it is re-rendered in the background (see staleFor).
 * A cached page costs about a millisecond of CPU instead of a full render.
 */
import clientAssets from "virtual:vite-rsc/assets-manifest";

type ExecutionContext = { waitUntil(p: Promise<unknown>): void; passThroughOnException?(): void };
type Handler = { fetch(req: Request, env: unknown, ctx: ExecutionContext): Promise<Response> };
// The application (vinext, the pages' shared code, the catalogues it reads: about 1 MB of script) is loaded by the first request that
// has to be rendered, not when the isolate starts: a stored page, a redirect or a watcher's /api/live is answered without it.
// Nothing here may import it, or a file of lib/, at the top (tests/entry-start.test.mjs). Asked for by each request until it is
// there, so none waits on another one's promise. If one of its files throws while it loads, the runtime keeps that error as long as the
// isolate lives (as for every page's file): what must be rendered answers 503 (unavailable, below), stored pages and redirects still answer.
// Such an error no longer stops the upload of a deploy, as it did when this was loaded at the start: the deploy's smoke test sees it.
let app: Handler | undefined;
const inner: Handler = {
  async fetch(req, env, ctx) {
    app ??= (await import("vinext/server/fetch-handler")).default as unknown as Handler;
    return app.fetch(req, env, ctx);
  },
};
// /login and /account are per visitor (session cookie: app/login, app/account): never stored. Nor /submit (the
// proposer's status links, app/submit/[ref]) and /owner (the owner's review page, app/owner/proposals). Nor /proposed
// (app/proposed): an approval publishes there at once, and "Back to waiting" takes it down at once.
// /mcp is the Streamable HTTP endpoint (POST), not a page.
const SKIP = /^\/(api|mcp|c|_next|__|cdn-cgi|login|account|submit|owner|proposed)(\/|$)/;
const ORIGIN = "https://lefttosolve.com";
// Fingerprint of the client build: every script and stylesheet a page links to (hashed file names). It is part of the
// cache key, because a deploy that changes those files removes the old ones (404): a page stored before it would load
// no script and possibly no styles. A deploy that leaves them as they were (catalogue, proofs) keeps the stored pages.
// The section flags are part of it too: switching NEXT_PUBLIC_BIOLOGY or NEXT_PUBLIC_PHYSICS changes no client file, so
// without them a rollback to "0" kept serving the stored /biology pages (a 404 is never stored over a page) for up to a
// day in every data centre that had one. (Inlined at build when set, like every NEXT_PUBLIC_* value.)
const SECTION_FLAGS = (() => {
  try {
    return `|physics=${process.env.NEXT_PUBLIC_PHYSICS ?? ""}|biology=${process.env.NEXT_PUBLIC_BIOLOGY ?? ""}|submit=${process.env.NEXT_PUBLIC_SUBMIT ?? ""}|cs=${process.env.NEXT_PUBLIC_CS ?? ""}|chemistry=${process.env.NEXT_PUBLIC_CHEMISTRY ?? ""}${process.env.NEXT_PUBLIC_CERT_PDF === "1" ? "|cert=1" : ""}${process.env.NEXT_PUBLIC_RANKINGS === "1" ? "|rankings=1" : ""}${process.env.NEXT_PUBLIC_REPORTS === "1" ? "|reports=1" : ""}${process.env.NEXT_PUBLIC_SEARCH === "1" ? "|search=1" : ""}${process.env.NEXT_PUBLIC_VOTE === "1" ? "|vote=1" : ""}${process.env.NEXT_PUBLIC_COMPARE === "1" ? "|compare=1" : ""}${process.env.NEXT_PUBLIC_LANGS === "1" ? `|langs=1${process.env.LANGS_BUILD}` : ""}${process.env.NEXT_PUBLIC_ONE_STEP === "1" ? "|onestep=1" : ""}`;
  } catch {
    return "";
  }
})();
const BUILD = (() => {
  const s = JSON.stringify(clientAssets) + SECTION_FLAGS;
  let h = 2166136261;
  for (let i = 0; i < s.length; i++) h = Math.imul(h ^ s.charCodeAt(i), 16777619) >>> 0;
  return h.toString(36);
})();
// The other languages (docs/languages.md). vinext renders every page with the marks its translations are put on. They are taken
// off here for everyone who has not chosen a language, so an English page weighs what it did; the pages of those who have are
// stored apart, one copy for all the languages. Each mark starts with a word made up by this isolate (lib/i18n.ts reads it) and
// removed from what is sent: a text written by a person cannot pass for a mark, which could cut a payload whose length is written in it.
const LANGS_ON = (() => {
  try { return process.env.NEXT_PUBLIC_LANGS === "1"; } catch { return false; }
})();
const MARK = Symbol.for("lts.marks");
const LANG_READER = /(?:^|; )lts_lang=(?:fr|es|zh|hi|pt)(?:;|$)/; // (signed in or not: lib/i18n.ts)
const readsLang = (req: Request) => LANGS_ON && LANG_READER.test(req.headers.get("cookie") ?? "");
let unmark: ((s: string) => string) | undefined, forget: (s: string) => string = (s) => s;
function unmarker(): (s: string) => string {
  const store = globalThis as unknown as Record<symbol, string | undefined>;
  const word = store[MARK] ??= `~${Math.random().toString(36).slice(2, 12).padEnd(10, "0")}~`;
  // In a tag; in a navigation's payload (JSON); in the same payload inside a page's scripts (JSON in a JavaScript text).
  const html = new RegExp(` data-[a-z]+="${word}[^"]*"`, "g");
  const group = (one: string, q: string) => {
    const all = `${one}(?:,${one})*(?:,${q}suppressHydrationWarning${q}:true)?`;
    return new RegExp(`${all},|,?${all}(?=})`, "g");
  };
  const json = group(`"data-[a-z]+":"${word}(?:[^"\\\\]|\\\\.)*"`, '"');
  const script = group(`\\\\"data-[a-z]+\\\\":\\\\"${word}(?:[^"\\\\]|\\\\[^"\\\\]|\\\\\\\\(?:\\\\["\\\\]|[^"\\\\]))*\\\\"`, '\\\\"');
  // The head's script (lib/i18n.ts langHead), under the 1,024 characters from which a text is written with its length.
  const head = new RegExp(`${word}\\{(?:(?!${word})[^])*\\}${word}`, "g");
  // A page's payload comes in several scripts, and a mark cut between two of them stays (harmless, one or two a page): without the word.
  const next = '"\\)</script><script>[^"<]*"vinext\\.navigationRuntime"[^"<]*\\.push\\("';
  const halves = new RegExp([...word].slice(1).map((_, i) => `${word.slice(0, i + 1)}(${next})${word.slice(i + 1)}`).join("|"), "g");
  forget = (s) => s.replaceAll(word, "").replace(halves, (...m) => m.slice(1, word.length).find((x) => x) as string);
  return (s) => forget(s.includes(word) ? s.replace(head, "").replace(html, "").replace(json, "").replace(script, "") : s);
}
/** vinext's answer, with the marks when `marked` and without them otherwise. Read as it arrives, up to the last whole tag or row. */
async function render(req: Request, env: unknown, ctx: ExecutionContext, marked: boolean): Promise<Response> {
  if (!LANGS_ON) return inner.fetch(req, env, ctx);
  const take = (unmark ??= unmarker());
  const res = await inner.fetch(req, env, ctx);
  const type = /^text\/(html|x-component)/.exec(res.headers.get("content-type") ?? "")?.[1];
  if (!type || !res.body) return res;
  const clean = marked ? forget : take;
  const end = type === "html" ? ">" : "\n", from = new TextDecoder("utf-8", { ignoreBOM: true }), to = new TextEncoder();
  let held = "";
  const out = new Response(res.body.pipeThrough(new TransformStream<Uint8Array, Uint8Array>({
    transform(bytes, c) {
      const s = from.decode(bytes, { stream: true }), cut = s.lastIndexOf(end) + 1;
      if (!cut) { held += s; return; }
      const whole = held + s.slice(0, cut);
      held = s.slice(cut);
      c.enqueue(to.encode(clean(whole)));
    },
    flush(c) { c.enqueue(to.encode(clean(held + from.decode()))); },
  })), res);
  out.headers.delete("content-length");
  return out;
}
const NO_CACHE_HEADERS = ["rsc", "next-router-state-tree", "next-router-prefetch", "next-router-segment-prefetch", "next-url", "next-action",
  "x-vinext-interception-context", "x-vinext-interception-id", "x-vinext-mounted-slots", "x-vinext-rsc-render-mode",
  "x-vinext-rsc-state-fingerprint", "authorization", "x-oma-secret"];

// The revalidate of each ISR route (app/**/page.tsx): vinext marks a page's first render in an isolate no-store, but
// it is the same page; storing it at once saves every other isolate of the data centre a render. The pages of
// SEARCH_ONLY are stored under this TTL alone (no s-maxage). 1 Dec, Workers CPU: /feed, /p/<id> and /a/<handle> no
// longer re-render faster than the data they show changes (events of the feed 60 s, of a problem 180 s; a profile's
// credits, leaderboard and pull requests 5 minutes).
const PHYSICS_PAGE = /^\/physics(\/verify|\/p\/[^/]+(\/agent\.txt)?)?$/;
const OPS_PAGE = /^\/live\/(status|queue)$/;
// NEXT_PUBLIC_FAST_CLICKS=1 at build (vite.config.ts reads it too): the last lines of ROUTE_TTL, and no
// double load on a click after a deploy (scripts/stable_compat_id.mjs). Unset or "0": as before.
const FAST_CLICKS = (() => {
  try {
    return process.env.NEXT_PUBLIC_FAST_CLICKS === "1";
  } catch {
    return false;
  }
})();
const ROUTE_TTL: [RegExp, number][] = [
  [/^\/$/, 60], [/^\/solved(\/(open|pending|misstated|known|warmup|step))?$/, 60], [/^\/live$/, 30], [/^\/feed$/, 60], [/^\/board(\/one-step)?$/, 120],
  [/^\/p\/[^/]+\/agent\.txt$/, 300], [/^\/p\/[^/]+$/, 180], [/^\/a\/[^/]+$/, 300],
  [/^\/(contributors|graveyard|prizes|programs|review|research)(\/[^/]+)?$/, 300], [/^\/calendar$/, 600],
  [/^\/live\/(labs|tokens)$/, 300], [/^\/live\/countries$/, 600],
  // /track?q=<PR, handle or receipt> (app/track): each lookup reads the ledger shards, the PR lists and the site's
  // receipts, so one URL is rendered at most once a minute per data centre, and never served older (NO_STALE).
  [/^\/track$/, 60],
  // /search?q=<words>&<filters> (app/search): one address is one page for everybody, never served older than its minute (NO_STALE too).
  [/^\/search$/, 60],
  // /compare?a=<name>&b=<name> (app/compare): one address is one page for everybody; it may say "being prepared", so never served older (NO_STALE too).
  [/^\/compare$/, 120],
  // The votes for the next fields: the same page for everybody, never served older than its minute (NO_STALE too).
  [/^\/vote$/, 60],
  // The bots' status and queue: a page past its minute may say "working" about a bot that has stopped (NO_STALE too).
  [OPS_PAGE, 60],
  // Biology (launch): its pages read only the bundled catalogue and the biology repository's results (5 minutes,
  // lib/biology.ts), so each isolate's first render is stored for the data centre too instead of re-rendered per
  // isolate; the team panel is fetched by the browser (/api/desk/board), never part of the stored page.
  [/^\/biology(\/challenges(\/[^/]+)?|\/verify|\/p\/[^/]+(\/agent\.txt)?)?$/, 300],
  // A first physics render can be no-store. Recheck problem status and instructions after five minutes.
  [PHYSICS_PAGE, 300],
  // Computer science and chemistry: bundled catalogues; a chemistry page also reads whether its problem is solved.
  [/^\/(cs|chemistry)(\/p\/[^/]+(\/agent\.txt)?)?$/, 300],
  // The other pages, the same for everybody: written once and bundled, or (/status) read from the solved list. Not listed,
  // each new isolate's first render was handed out and stored nowhere (vinext marks it no-store), and a click to one was
  // rendered every time: 24 Dec, /status 2.4 s and /join 0.8 s where a stored page takes 0.1 to 0.4 s.
  ...(FAST_CLICKS ? [
    [/^\/status$/, 300],
    [/^\/(about|faq|impact|join|map|privacy|refused|sponsors|support|terms|verify)$/, 600],
    [/^\/(letters|news|papers)(\/[^/]+)?$/, 600],
  ] as [RegExp, number][] : []),
];
const routeTtl = (path: string) => ROUTE_TTL.find(([re]) => re.test(path))?.[1] ?? 0;

// Crawlers (search engines, AI crawlers, SEO tools) read the same pages over and over and do not need live counts to
// the minute: they get their own copy of each page, kept 6 hours. People always get the normal copy (at most a minute
// or two old), so nothing changes for them; the crawlers stop costing a full render per visit.
const CRAWLER = /(?<!cu)bot\b|bot\/|crawler|spider|slurp|bytespider|petalbot|facebookexternalhit|ia_archiver|semrush|ahrefs|gptbot|claudebot|perplexity|ccbot|amazonbot|applebot|elevenlabs/i;
const CRAWLER_TTL = 6 * 3600;
const PROFILE = /^\/a\/[^/]+$/;

function eligible(req: Request, url: URL): boolean {
  if (req.method !== "GET" || SKIP.test(url.pathname) || url.searchParams.has("_rsc")) return false;
  const h = req.headers;
  // Every header vinext varies its response on (its Vary list), plus actions and credentials: a request carrying any
  // of them is rendered for itself and never stored, so nobody can plant a variant in the shared copy.
  for (const k of NO_CACHE_HEADERS) if (h.has(k)) return false;
  return true;
}

// A link followed from another site often carries a tag for that site's own statistics: ?utm_source=chatgpt.com on every link an
// assistant quotes, ?fbclid=<one per click> from Facebook, ?gclid= from an advertisement. No page of the site reads them (its pages
// are made the same with and without: vinext answers such an address with its copy of the page itself, canonical link included), but
// each was a stored copy of its own, so nearly every such visitor waited for a full render (25 Dec 2026: /?utm_source=chatgpt.com
// 0.60 s to the first byte, the stored home page 0.10 s). Such a request is now answered as the address without the tags: the same
// stored copy, and the same render when there is none. The visitor's address bar keeps them (nothing is redirected). Only these
// names, written this way; any other query (?page=, ?q=, ?window=…) is part of the key as before.
const TAG = /^(?:utm_[a-z_]{1,24}|fbclid|gclid|gbraid|wbraid|dclid|msclkid|twclid|ttclid|igshid|li_fat_id|mc_cid|mc_eid|yclid|srsltid|_hsenc|_hsmi)$/;
function untagged(url: URL): URL | null {
  if (url.search.length < 2) return null;
  const pairs = url.search.slice(1).split("&"), kept = pairs.filter((p) => !TAG.test(p.split("=", 1)[0]));
  if (kept.length === pairs.length) return null;
  const to = new URL(url.toString());
  to.search = kept.length ? `?${kept.join("&")}` : "";
  return to;
}

// Client navigations (a click on a link: GET <path>?_rsc=..., header RSC: 1) are stored too, under the path alone. For a
// plain navigation vinext drops the router-state headers before it renders (canonicalizePrewarmableRscRequestHeaders in
// vinext's app-rsc-handler), so the payload is the same whichever page the click came from (checked byte for byte on 21
// Dec). Only those requests are stored: any prefetch, interception, mounted-slots, non-navigation render mode, action or
// credential header renders for itself. Same routes, TTLs and stale window as the pages. Before this, every click was
// a full render (1-3 s, about a second of CPU), even on a page just opened by someone else.
// The orders of /live/labs that are addresses of their own (lib/labsview.ts VIEWS): no other query makes a copy.
const LABS_BY = /^\?by=(problems|proofs|week)$/;
const labsOdd = (path: string, search: string) => path === "/live/labs" && search !== "" && !LABS_BY.test(search);
const RSC_DROPPED = new Set(["rsc", "next-router-state-tree", "next-url", "x-vinext-mounted-layouts", "x-vinext-rsc-state-fingerprint"]);
const RSC_ID = (() => {
  try {
    return `|${process.env.__VINEXT_RSC_COMPATIBILITY_ID ?? ""}|${process.env.__VINEXT_RSC_BUILD_IDENTITY ?? ""}`;
  } catch {
    return "";
  }
})();
function rscEligible(req: Request, url: URL): boolean {
  if (req.method !== "GET" || SKIP.test(url.pathname) || req.headers.get("rsc") !== "1" || !routeTtl(url.pathname) || labsOdd(url.pathname, rscSearch(url))) return false;
  const mode = req.headers.get("x-vinext-rsc-render-mode");
  if (mode !== null && mode !== "navigation") return false;
  for (const k of NO_CACHE_HEADERS) if (k !== "x-vinext-rsc-render-mode" && !RSC_DROPPED.has(k) && req.headers.has(k)) return false;
  return true;
}
// The query without vinext's _rsc (it only names the request headers, which do not change this payload).
function rscSearch(url: URL): string {
  const pairs = url.search.slice(1).split("&").filter((p) => p && !/^(_|%5[Ff])rsc(=|$)/.test(p));
  return pairs.length ? `?${pairs.join("&")}` : "";
}
const RSC_VARY = "x-rsc-vary";
// The rankings of /contributors said "being prepared" from 19:33 on 24 Dec 2026 until their first copy: a page stored then would be shown once
// more, up to a day later, in every data centre that has it. Under another key it is not (these pages only).
const rankKey = (url: URL) => (url.pathname === "/contributors" && /[?&]window=(week|last-week|new|fields|models)(&|$)/.test(url.search) ? "|2" : "");

async function rscRoute(req: Request, url: URL, env: unknown, ctx: ExecutionContext, cache: Cache): Promise<Response> {
  const search = rscSearch(url);
  const marked = readsLang(req);
  const key = new Request(`${ORIGIN}/${marked ? "__rsc_lang" : "__rsc"}/${BUILD}${RSC_ID}${rankKey(url)}${url.pathname}${search}`);
  const hit = await cachedPage(cache, key, url.pathname) ?? await lateCopy(cache, key, url.pathname);
  if (hit) {
    const stale = expired(hit);
    if (stale && claim(key.url)) {
      // vinext's canonical navigation request for this path: RSC: 1 and an empty _rsc (no other header named)
      const again = new Request(`${ORIGIN}${url.pathname}${search ? `${search}&` : "?"}_rsc`, { headers: { rsc: "1", accept: "text/x-component" } });
      ctx.waitUntil(afterAnswer().then(async () => {
        if (await madeMeanwhile(cache, key, url.pathname)) return;
        const res = await render(again, env, ctx, marked);
        if (!rscStore(url, res, key, cache, ctx)) await res.body?.cancel();
      })
        .catch(() => undefined)
        .finally(() => refreshing.delete(key.url)));
    }
    const r = new Response(hit.body, hit);
    r.headers.set("cache-control", "no-store, must-revalidate");
    const vary = r.headers.get(RSC_VARY);
    if (vary) r.headers.set("vary", vary);
    r.headers.delete(RSC_VARY);
    r.headers.delete(FRESH_UNTIL);
    r.headers.set("x-page-cache", stale ? "STALE" : "HIT");
    return r;
  }
  const res = await render(req, env, ctx, marked);
  rscStore(url, res, key, cache, ctx);
  return res;
}

/** Stores a navigation payload when it is a plain 200 (no redirect, error, cookie, or vinext's old copy). */
function rscStore(url: URL, res: Response, key: Request, cache: Cache, ctx: ExecutionContext): boolean {
  const type = res.headers.get("content-type") ?? "";
  if (res.status !== 200 || !type.startsWith("text/x-component") || isStale(res) || res.headers.has("set-cookie")) return false;
  for (const k of res.headers.keys()) if (k.startsWith("x-vinext-rsc-redirect") || k === "x-vinext-special-error-status") return false;
  const ttl = Math.min(routeTtl(url.pathname), url.pathname === "/live" ? 30 : url.pathname === "/feed" ? 60 : 600);
  if (!(ttl > 0)) return false;
  const copy = new Response(res.clone().body, res);
  copy.headers.set(RSC_VARY, res.headers.get("vary") ?? "");
  copy.headers.delete("vary");
  copy.headers.set("cache-control", `public, max-age=${ttl + staleFor(ttl, url.pathname)}`);
  copy.headers.set(FRESH_UNTIL, String(Date.now() + ttl * 1000));
  // A page that threw is a 200 here too: its payload has a row <id>:E{"digest":...}. Stored, it would replace the last good copy for a day.
  ctx.waitUntil(copy.arrayBuffer().then(async (b) => {
    const text = await new Response(b).text();
    return unfinished(text) ? keepLate(cache, key, url.pathname, text, copy) : cache.put(key, new Response(b, copy));
  }).catch(() => undefined));
  return true;
}
const RSC_ERROR = /[0-9a-f]:E\{"digest":/;
// Nor is a profile whose details are being prepared (components/ProfileView.tsx data-partial): the next visitor asks again, and a complete copy stays.
const PARTIAL = /data-partial(="1"|\\?":\\?"1)/;
// Nor a problem's page or brief that says its steps, its records or its proofs could not be read (app/p/[id]/page.tsx data-unread, lib/pack.ts STEPS_UNREAD, PROOFS_UNREAD_HERE): kept,
// it would replace the last good copy, 6 hours for crawlers. Nor a science page or a problem list that could not read the accepted proofs (components/AsOf.tsx).
// (/feed, "events": the quote before the attribute is the page's own, a person's text has a backslash there)
const UNREAD = /data-unread(="(steps|proofs|records|events)"|\\?":\\?"(steps|proofs|records)")|[^\\]"data-unread":"events"|Reduction steps: they could not be read just now|NOTE: the accepted proofs could not be read just now/;
const MAY_BE_UNREAD = /^\/(feed|p\/[^/]+(\/agent\.txt)?|(cs|chemistry|physics)(\/p\/[^/]+)?|programs\/[^/]+)$/;
const incomplete = (payload: string) => PARTIAL.test(payload) || UNREAD.test(payload);
const unfinished = (payload: string) => RSC_ERROR.test(payload) || incomplete(payload);
// A science page or brief that could not read the accepted proofs is kept 30 seconds under a key of its own, never in place of the page's copy:
// while the proofs cannot be read, a data centre asks KV and the ledger again for a page at most that often, not once a visitor.
const PROOFS_LATE = /data-unread(="(proofs|events)"|\\?":\\?"proofs")|[^\\]"data-unread":"events"|NOTE: the accepted proofs could not be read just now/;
const SCIENCE = /^\/((cs|chemistry|physics)(\/p\/[^/]+(\/agent\.txt)?)?|feed|programs\/[^/]+|p\/[^/]+\/agent\.txt)$/; // (and the brief of any problem, a problem list, and /feed when its events could not be read)
const LATE_TTL = 30;
const lateKey = (key: Request) => new Request(key.url.replace(`${ORIGIN}/`, `${ORIGIN}/__late/`));
const lateCopy = async (cache: Cache, key: Request, path: string): Promise<Response | undefined> => {
  const hit = SCIENCE.test(path) ? await cache.match(lateKey(key)).catch(() => undefined) : undefined;
  return hit && !expired(hit) ? hit : undefined;
};
/** Keeps `body`, the text of `res`, that way if it says so. */
async function keepLate(cache: Cache, key: Request, path: string, body: string, res: Response): Promise<void> {
  if (!SCIENCE.test(path) || !PROOFS_LATE.test(body) || RSC_ERROR.test(body)) return;
  const copy = new Response(body, res);
  copy.headers.delete("vary");
  copy.headers.set("cache-control", `public, max-age=${LATE_TTL}`);
  copy.headers.set(FRESH_UNTIL, String(Date.now() + LATE_TTL * 1000));
  await cache.put(lateKey(key), copy);
}

// Machine-readable answers that are not pages for search results: the JSON API and the plain-text briefs for agents
// (/join.txt, /p/<id>/agent.txt: one per problem, a copy of its page), and the JSON of a submission receipt (/r/<seq>).
// Kept out of the index with X-Robots-Tag, not with a robots.txt Disallow: agent fetchers that honour robots.txt still
// read them, and so does Google's renderer.
const NOINDEX = /^\/(api\/|r\/|(join|math|physics|biology|cs|chemistry)\.txt$|((physics|biology|cs|chemistry)\/)?p\/[^/]+\/agent\.txt$)/;

function secure(res: Response, path: string): Response {
  if (NOINDEX.test(path) && !res.headers.has("x-robots-tag")) {
    const r = new Response(res.body, res);
    r.headers.set("x-robots-tag", "noindex");
    res = r;
  }
  const type = res.headers.get("content-type") ?? "";
  // JSON without a charset is shown as Latin-1 by some browsers (Safari: "NP â‰  coNP"): say UTF-8.
  if (type === "application/json") {
    const r = new Response(res.body, res);
    r.headers.set("content-type", "application/json; charset=utf-8");
    return r;
  }
  if (!type.startsWith("text/html")) return res;
  const r = new Response(res.body, res);
  // No framing by other sites (clickjacking) and no full URLs leaked to other sites in Referer.
  r.headers.set("x-frame-options", "SAMEORIGIN");
  r.headers.set("content-security-policy", "frame-ancestors 'self'");
  r.headers.set("referrer-policy", "strict-origin-when-cross-origin");
  return r;
}

// A URL copied out of a sentence often keeps what follows it: "see https://lefttosolve.com/p/X." or "(…/join.txt)" or
// "**…/board**". No page, id or file of the site ends with such a character, so a GET or HEAD for such a path is sent
// to the path without it instead of a 404. A closing bracket is kept when the path opens one (a front's name).
const TAIL = /(?:[.,;:!'"*>\])]|%(?:20|22|27|2[Cc]|3[Ee]|29|5[Dd]))$/;
function untrailed(url: URL): string | null {
  if (/^\/(_next|__|cdn-cgi)\//.test(url.pathname)) return null;
  let p = url.pathname;
  for (let m = TAIL.exec(p); m && p.length > 1; m = TAIL.exec(p)) {
    const c = decodeURIComponent(m[0]);
    if (c === ")" && p.split(/\(|%28/).length > p.split(/\)|%29/).length - 1) break;
    if (c === "]" && p.split(/\[|%5[Bb]/).length > p.split(/\]|%5[Dd]/).length - 1) break;
    p = p.slice(0, -m[0].length);
  }
  p = p.replace(/^\/{2,}/, "/"); // (one slash at the start, as every address of the site has)
  return p !== url.pathname && p.length > 0 ? p : null;
}

export default {
  async fetch(req: Request, env: unknown, ctx: ExecutionContext): Promise<Response> {
    if (req.method === "GET" || req.method === "HEAD") {
      const url = new URL(req.url);
      // One host for search engines: without this (and without a redirect rule on the zone), www.lefttosolve.com serves
      // every page a second time. GET and HEAD only, so a client that POSTs to the www address (submissions, the desk)
      // is not turned into a GET by the redirect.
      if (url.hostname === "www.lefttosolve.com") {
        return new Response(null, { status: 301, headers: { Location: `${ORIGIN}${url.pathname}${url.search}`, "Cache-Control": "public, max-age=86400" } });
      }
      const to = untrailed(url);
      if (to) return new Response(null, { status: 308, headers: { Location: `${to}${url.search}`, "Cache-Control": "public, max-age=3600" } });
      // Crawlers walk every combination of a profile's list filters and pages (?proofs=, ?activity=, ?kind=, ?days=...):
      // each one is a full render of the profile (about a second of CPU), 29% of the Worker's CPU on 16 Dec. A crawler is
      // sent to the profile itself (the variants are not for search results: robots.txt, app/a/[handle]/page.tsx); people
      // keep every filter. Private: a shared cache must not hand this redirect to a person.
      if (url.search && PROFILE.test(url.pathname) && CRAWLER.test(req.headers.get("user-agent") ?? "")) {
        return new Response(null, { status: 301, headers: { Location: `${ORIGIN}${url.pathname}`, "Cache-Control": "private, max-age=3600" } });
      }
    }
    // Last resort: nothing the site answers is a 500. vinext turns an exception a route did not catch into an empty
    // 500; here it becomes a 503 with Retry-After (agents' tools and webhooks retry it), logged. Every other status,
    // and every successful answer, passes through unchanged.
    let res: Response;
    try {
      const page = route(req, env, ctx);
      // The owner's private dashboard (lib/ownerdash.ts, docs/owner-dashboard.md; OWNER_DASH, off by default). Not a page of app/: for
      // anybody else `page` is the answer, the application's own 404, as for any address that does not exist. It is made while the
      // login is checked, so a member who is not the owner does not wait for the check. Without a login cookie nothing is even loaded.
      if (ownerAsked(req, env)) {
        page.catch(() => undefined);
        const own = await import("../lib/ownerdash").then((m) => m.ownerDash(req.headers.get("cookie"))).catch(() => { console.error({ event: "owner_dash_error" }); return null; });
        if (own) {
          ctx.waitUntil(page.then((r) => r.body?.cancel()).catch(() => undefined));
          return own;
        }
      }
      res = await page;
    } catch (e) {
      console.error("worker: uncaught", req.method, new URL(req.url).pathname, e);
      return unavailable(req);
    }
    if (res.status === 500) {
      console.error("worker: 500 answered as 503", req.method, new URL(req.url).pathname);
      ctx.waitUntil(Promise.resolve(res.body?.cancel()).catch(() => undefined));
      return unavailable(req);
    }
    return secure(res, new URL(req.url).pathname);
  },
  // The cron (cloudflare.config.ts triggers, every minute): bounded steps (SUBMIT_BLOB_BACKFILL_STEPS, within 110 s) of
  // the bodies' backfill from D1 to the Hugging Face bucket, only while SUBMIT_BLOB_BACKFILL is "1" and SUBMIT_BLOB_STORE
  // is "hf" (lib/submitenv.ts runBlobBackfill); otherwise it returns at once. Loaded here only, so page requests do not load it. An error is logged
  // (no body, key or header in it) and the next minute tries again.
  // Then, once an hour while SUBMIT_BLOB_RECONCILE is "1", the bucket's listing compared with D1 (read-only; lib/submitenv.ts
  // runBlobReconcile): counts logged.
  // First, the "solved elsewhere" reports missing from the desk's list are added (lib/elsewherestore.ts mergeReports; nothing
  // else writes that list): one listing and one read of KV, a write only when one is missing.
  async scheduled(controller: unknown, env: unknown, _ctx: ExecutionContext): Promise<void> {
    const at = Number((controller as { scheduledTime?: unknown } | null)?.scheduledTime) || Date.now();
    try {
      const store = (env as { DESK_KV?: import("../lib/elsewherestore").ReportKV } | null)?.DESK_KV;
      if (store) {
        const [{ mergeReports }, lost, cleared, settled] = await Promise.all([import("../lib/elsewherestore"), import("../data/elsewhere_reports_lost.json"),
          import("../data/elsewhere_cleared.json"), import("../data/gen/settled_ids.json")]);
        let timer: ReturnType<typeof setTimeout> | undefined;
        const added = await Promise.race([mergeReports(store, lost.default.reports, cleared.default.entries, Date.now(), new Set<string>(settled.default)),
          new Promise<never>((_, no) => { timer = setTimeout(() => no(new Error("KV did not answer in 10 s")), 10_000); })]).finally(() => clearTimeout(timer));
        if (added) console.log({ event: "elsewhere_reports_restored", added });
      }
    } catch (e) {
      console.error({ event: "elsewhere_reports_error", error: String(e).slice(0, 300) });
    }
    try {
      const { runBlobBackfill } = await import("../lib/submitenv");
      await runBlobBackfill();
    } catch (e) {
      console.error({ event: "blob_backfill_error", error: String(e).slice(0, 300) });
    }
    try {
      const { runBlobReconcile } = await import("../lib/submitenv");
      await runBlobReconcile(at);
    } catch (e) {
      console.error({ event: "blob_reconcile_error", error: String(e).slice(0, 300) });
    }
    // The "your proof is accepted" emails (lib/accountmail.ts, docs/account-mail.md): returns at once unless switched on.
    try {
      const { runAcceptedMail } = await import("../lib/accountmail");
      await runAcceptedMail();
    } catch {
      console.error({ event: "mail_run_error" }); // (never the error's text: it could quote an address)
    }
    // The bots' status and queue history (lib/opsstatus.ts, docs/ops-status.md): one run in five does anything.
    try {
      const { runOpsSample } = await import("../lib/opsstatus");
      await runOpsSample(at);
    } catch (e) {
      console.error({ event: "ops_sample_error", error: String(e).slice(0, 300) });
    }
    // Once an hour, while attempt records are kept (OMA_SUPABASE_TELEMETRY): those older than 90 days become daily totals
    // by model and are deleted (supabase/migrations/052_attempt_records.sql).
    try {
      if (new Date(at).getUTCMinutes() === 17) {
        const { attemptPrune, attemptRecordsOn } = await import("../lib/db");
        if (attemptRecordsOn()) await attemptPrune();
      }
    } catch (e) {
      console.error({ event: "attempt_prune_error", error: String(e).slice(0, 300) });
    }
    // The operations notice (lib/opsnotice.ts, docs/ops-notice.md): returns at once unless switched on.
    try {
      const { runOpsNotice } = await import("../lib/opsnotice");
      await runOpsNotice(at);
    } catch {
      console.error({ event: "ops_notice_error" }); // (never the error's text: it could quote an address)
    }
    // The merges counted for the owner's dashboard (lib/ownerdash.ts): one run in five, one small row; at once when it is off.
    try {
      const { runOwnerTrail } = await import("../lib/ownerdash");
      await runOwnerTrail(at);
    } catch (e) {
      console.error({ event: "owner_trail_error", error: String(e).slice(0, 300) });
    }
    // The rankings, the labs report and the badges (lib/tablesmake.ts), about one minute in ten: after the steps above, so that a
    // run cut off here does not cost them their minute, and never in the same run as the merges below, whose memory and time left
    // nothing for them (24 Dec 2026).
    let tables = false;
    try {
      const { renewTables } = await import("../lib/tablesmake");
      const made = await renewTables(at);
      tables = made !== null;
      if (made) console.log({ event: "tables_renewed", keys: made });
    } catch (e) {
      console.error({ event: "tables_error", error: String(e).slice(0, 300) });
    }
    // The profile slices that are missing or too old (lib/slicesmake.ts), with the ledger read a few shards at a time: a run of its own too.
    if (!tables) try {
      const { renewSlices } = await import("../lib/slicesmake");
      const made = await renewSlices(at);
      tables = made !== null;
      if (made) console.log({ event: "slices_renewed", keys: made });
    } catch (e) {
      console.error({ event: "slices_error", error: String(e).slice(0, 300) });
    }
    // Last, because it takes the most memory: the shared ledger merges, made again before they run out (lib/db.ts
    // renewLedgerMerges), so requests do not each build them. Not in a run that made the tables or slices above: in the next one.
    if (tables) return;
    try {
      const { renewLedgerMerges } = await import("../lib/db");
      const renewed = await renewLedgerMerges();
      if (renewed.length) console.log({ event: "ledger_merges_renewed", keys: renewed.length });
    } catch (e) {
      console.error({ event: "ledger_merges_error", error: String(e).slice(0, 300) });
    }
  },
};

/** This exact address, a plain GET with a login cookie, and nothing that a script of the site or a tool adds. */
function ownerAsked(req: Request, env: unknown): boolean {
  if (req.method !== "GET" || (env as { OWNER_DASH?: string } | null)?.OWNER_DASH !== "1") return false;
  const url = new URL(req.url);
  return url.pathname === "/owner" && !url.search && /(?:^|;)\s*__Host-lts_session=/.test(req.headers.get("cookie") ?? "") && !NO_CACHE_HEADERS.some((k) => req.headers.has(k));
}

const DOWN_HTML = `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Left to Solve · back in a moment</title><style>body{font:16px/1.5 system-ui,sans-serif;max-width:560px;margin:15vh auto;padding:0 16px;color:#111;background:#fff}
@media (prefers-color-scheme:dark){body{color:#eee;background:#111}a{color:#9cf}}</style></head>
<body><h1>Back in a moment</h1><p>This page could not be built just now: one of the site's data sources is not answering.
Nothing is lost. Reload in half a minute, or go to the <a href="/">home page</a>.</p></body></html>`;

/** 503 with Retry-After: JSON for the API, a short page for browsers, plain text for agents and everything else. */
function unavailable(req: Request): Response {
  const path = new URL(req.url).pathname;
  const headers: Record<string, string> = { "Retry-After": "30", "Cache-Control": "no-store", "Access-Control-Allow-Origin": "*" };
  const head = req.method === "HEAD";
  if (path.startsWith("/api/")) {
    return new Response(head ? null : JSON.stringify({ error: "temporarily_unavailable", hint: "Retry in 30 seconds." }), { status: 503, headers: { ...headers, "Content-Type": "application/json" } });
  }
  const html = (req.headers.get("accept") ?? "").includes("text/html") && !req.headers.has("rsc") && !path.endsWith(".txt");
  if (html) return new Response(head ? null : DOWN_HTML, { status: 503, headers: { ...headers, "Content-Type": "text/html; charset=utf-8" } });
  return new Response(head ? null : "Temporarily unavailable: retry in 30 seconds.\n", { status: 503, headers: { ...headers, "Content-Type": "text/plain; charset=utf-8" } });
}

// Pages that read nothing but their query string (no cookies, no headers): vinext renders them as dynamic (private,
// no-store), yet one URL is one page for everybody, so they are stored like the others under their route's TTL (the
// key includes the query). A page added here must never read cookies() or headers().
// The full lists /solved/<kind> read ?page= (app/solved/page.tsx): stored per page like /feed?before=.
// /track reads only ?q= too (app/track/page.tsx), and sends any other query to its one canonical URL.
// /search reads only its own filters (app/search/page.tsx), and sends any other spelling of them to one address.
// /compare reads only its two names and its tab (app/compare/page.tsx), and sends any other spelling of them to one address.
// /live/labs reads only ?by= (app/live/labs/page.tsx); any other query is sent to the page itself (LABS_BY).
// /programs/<source>, /cs/p/<id> and /chemistry/p/<id> read only their address: without a list of their ids (generateStaticParams) vinext calls them
// dynamic too, and until 25 Dec 2026 they were made again for every visitor, whatever ROUTE_TTL says.
// /papers/wanted reads only ?page= (app/papers/wanted/page.tsx).
// /live/status and /live/queue read nothing of the request: dynamic so that vinext keeps no old copy of them per isolate.
const SEARCH_ONLY = /^\/(contributors|feed|track|search|compare|live\/(status|queue|labs)|a\/[^/]+|programs\/[^/]+|(cs|chemistry)\/p\/[^/]+|papers\/wanted|solved\/(open|pending|misstated|known|warmup|step))$/;

// Stale-while-revalidate, as Next's ISR does: a stored page is fresh for its TTL; after that, for a while longer, it
// is still served at once (x-page-cache: STALE) while one background render per isolate replaces it. The next visitor
// gets the new copy; nobody waits for a full render because the copy just expired. Past the stale window the entry is
// gone and the page is rendered while the visitor waits, as before (only after a day without a visit).
const FRESH_UNTIL = "x-page-cache-fresh-until";
// 24 hours: a page nobody opened for a while in this data centre is still served at once from the stored copy (and
// re-rendered in the background for the next visitor) instead of making the visitor wait 1-2 s for a full render.
// Status lookups, search results (they say what is open), the bots' status and queue, and physics instructions must expire even when a refresh returns 404.
const noStale = (path: string) => path === "/track" || path === "/search" || path === "/compare" || path === "/vote" || OPS_PAGE.test(path) || PHYSICS_PAGE.test(path);
function expired(r: Response): boolean {
  const t = Number(r.headers.get(FRESH_UNTIL) ?? 0);
  return t > 0 && Date.now() > t;
}
async function cachedPage(cache: Cache, key: Request, path: string): Promise<Response | undefined> {
  let hit: Response | undefined;
  try { hit = await cache.match(key); } catch { return undefined; }
  if (!hit || !noStale(path) || !expired(hit)) return hit;
  await hit.body?.cancel();
  return undefined;
}
const staleFor = (ttl: number, path: string) => {
  if (noStale(path)) return 0;
  if (path === "/live" || path === "/feed") return Math.max(0, (path === "/live" ? 120 : 300) - ttl);
  return 24 * 3600;
};
const refreshing = new Map<string, number>();
/** Whether this request makes the page again. A renewal Cloudflare cuts off (30 s after the answer, or out of CPU) never says that
 * it ended: a minute later another may begin, or this isolate would not renew the page for as long as it lives. */
function claim(k: string): boolean {
  const at = refreshing.get(k);
  if (at !== undefined && Date.now() - at < 60_000) return false;
  refreshing.set(k, Date.now());
  return true;
}
// A page served from its stored copy is made again after it has left, not beside it: rendering keeps the isolate's only thread
// busy for a second or more (in a new isolate it first loads the page's code), and the copy waited behind it (24 Dec 2026: stored
// pages past their time, 0.9 and 1.9 s to the first byte).
const AFTER_MS = 300;
const afterAnswer = () => new Promise<void>((r) => setTimeout(r, AFTER_MS));
/** Whether another isolate of the data centre stored the page during that wait, or found less than 30 seconds ago that its proofs cannot be
 * read (lateCopy): it is not made twice. */
async function madeMeanwhile(cache: Cache, key: Request, path: string): Promise<boolean> {
  const r = await cache.match(key).catch(() => undefined);
  await r?.body?.cancel().catch(() => undefined);
  if (r !== undefined && !expired(r)) return true;
  const late = await lateCopy(cache, key, path);
  await late?.body?.cancel().catch(() => undefined);
  return late !== undefined;
}

// vinext keeps its own copy of each page in every isolate. Once that copy is older than the page's revalidate, vinext
// answers with it (x-vinext-cache: STALE) and renders a new one in the background. The old copy can be very old (an
// isolate that has not rendered the page for an hour), so it is never stored for the whole data centre: the visitor who
// asked gets it, and once vinext's new render has finished (in this isolate, a few seconds) the page is asked again
// and that copy is stored instead. Storing those STALE copies as fresh is what kept the home page's counters behind.
const isStale = (res: Response) => res.headers.get("x-vinext-cache") === "STALE";
const VINEXT_REGEN = Symbol.for("vinext.isrCache.pendingRegenerations");
async function vinextRendered(): Promise<void> {
  const pending = (globalThis as unknown as Record<symbol, Map<string, Promise<unknown>> | undefined>)[VINEXT_REGEN];
  const runs = pending instanceof Map ? [...pending.values()] : [];
  const sleep = (ms: number) => new Promise<void>((r) => setTimeout(r, ms));
  await Promise.race([runs.length ? Promise.allSettled(runs) : sleep(3000), sleep(15_000)]);
}

// SHARED_PAGES=1 (cloudflare.config.ts; anything else: off). The Cache API is one store per data centre: the first visitor of
// a quiet one waited 1.4 to 3.4 s for a full render of these pages, and so did a visitor of /live two minutes after the last
// one (24 Dec). One last copy for the whole network is kept in KV: read only when this data centre has none, served at once
// (STALE) while the page is rendered in the background, as for any expired copy. Written at most about every five minutes
// a page. The page's own address only (no query), never a crawler's copy nor one with the marks of the other languages (`own`). Under the build's key
// too: a copy never asks for scripts that a deploy removed. Each data centre remembers when it last made the page (`seenKey`) and never
// goes back to an older copy: /solved shows points and /live the labs' counts, and none may read lower than it did there.
const SHARED_MAX_AGE: Record<string, number> = { "/live": 600, "/board": 3600, "/solved": 3600 }; // seconds
const SHARED_EVERY = 300;
const SHARED_WAIT_MS = 600; // a slow KV must not add to the wait for a render
type PageKV = {
  getWithMetadata(k: string, type: "stream"): Promise<{ value: ReadableStream | null; metadata: { at?: number } | null }>;
  put(k: string, v: string, o: { expirationTtl: number; metadata: { at: number } }): Promise<void>;
};
const sharedAt = new Map<string, number>(); // when this isolate last looked at each copy
function sharedStore(env: unknown, url: URL, own: boolean): PageKV | null {
  const e = env as { SHARED_PAGES?: string; DESK_KV?: PageKV } | null;
  return e?.SHARED_PAGES === "1" && !own && !url.search && Object.hasOwn(SHARED_MAX_AGE, url.pathname) ? e.DESK_KV ?? null : null;
}
const sharedKey = (url: URL) => `page:${BUILD}:${url.pathname}`;
const seenKey = (url: URL) => new Request(`${ORIGIN}/__html_seen/${BUILD}${url.pathname}`);

async function sharedCopy(env: unknown, url: URL, own: boolean, cache: Cache): Promise<Response | undefined> {
  const kv = sharedStore(env, url, own);
  if (!kv) return undefined;
  let timer: ReturnType<typeof setTimeout> | undefined;
  try {
    const got = await Promise.race([kv.getWithMetadata(sharedKey(url), "stream"), new Promise<null>((r) => { timer = setTimeout(() => r(null), SHARED_WAIT_MS); })]);
    if (!got?.value) return undefined;
    const at = Number(got.metadata?.at ?? 0), seen = await cache.match(seenKey(url));
    if (Date.now() - at > SHARED_MAX_AGE[url.pathname] * 1000 || (seen && Number(await seen.text()) > at)) {
      await got.value.cancel();
      return undefined;
    }
    // (fresh until just before the time it was made: always past, even read in the same millisecond, so the page is rendered for this data centre behind the answer)
    return new Response(got.value, { headers: { "content-type": "text/html; charset=utf-8", [FRESH_UNTIL]: String(at - 1) } });
  } catch {
    return undefined;
  } finally {
    clearTimeout(timer);
  }
}

/** Keeps a page just stored here as the network's last copy too, unless a recent one is there. Behind the answer. */
function share(env: unknown, url: URL, res: Response, own: boolean, cache: Cache, ctx: ExecutionContext) {
  const kv = sharedStore(env, url, own), key = sharedKey(url), now = Date.now();
  if (!kv || !(res.headers.get("content-type") ?? "").startsWith("text/html")) return;
  ctx.waitUntil(cache.put(seenKey(url), new Response(String(now), { headers: { "cache-control": `public, max-age=${SHARED_MAX_AGE[url.pathname]}` } })).catch(() => undefined));
  if (now - (sharedAt.get(key) ?? 0) < SHARED_EVERY * 1000) return;
  sharedAt.set(key, now);
  const page = res.clone();
  ctx.waitUntil((async () => {
    const last = await kv.getWithMetadata(key, "stream");
    await last.value?.cancel();
    if (now - Number(last.metadata?.at ?? 0) < SHARED_EVERY * 1000) return void (await page.body?.cancel());
    await kv.put(key, await page.text(), { expirationTtl: Math.max(...Object.values(SHARED_MAX_AGE)), metadata: { at: now } });
  })().catch(() => undefined));
}

/** Asks vinext for the page (again, after its re-render when it answers STALE) and stores the answer. Background only. */
async function refreshCopy(url: URL, headers: Headers, bot: boolean, key: Request, cache: Cache, env: unknown, ctx: ExecutionContext): Promise<void> {
  const again = () => new Request(url.toString(), { method: "GET", headers });
  const marked = !bot && readsLang(again());
  let res = await render(again(), env, ctx, marked);
  if (isStale(res)) {
    await res.body?.cancel();
    await vinextRendered();
    res = await render(again(), env, ctx, marked);
  }
  if (store(again(), url, res, bot, key, cache, ctx)) share(env, url, res, bot || marked, cache, ctx);
  await res.body?.cancel();
}

function store(req: Request, url: URL, res: Response, bot: boolean, key: Request, cache: Cache, ctx: ExecutionContext): boolean {
  if (isStale(res)) return false;
  const m = /s-maxage=(\d+)/.exec(res.headers.get("cache-control") ?? "")
    ?? ((res.headers.get("x-vinext-cache") === "MISS" || SEARCH_ONLY.test(url.pathname)) && routeTtl(url.pathname) ? ["", String(routeTtl(url.pathname))] : null);
  const type = res.headers.get("content-type") ?? "";
  const vary = (res.headers.get("vary") ?? "").toLowerCase().split(",").map((v) => v.trim()).filter(Boolean);
  const variant = vary.includes("*") || vary.some((v) => v !== "accept-encoding" && req.headers.has(v));
  if (res.status !== 200 || variant || res.headers.has("set-cookie") || !/^text\/(html|plain)/.test(type)) return false;
  if (!m) { // (no-store: an answer that could not read the accepted proofs, among others)
    if (SCIENCE.test(url.pathname)) ctx.waitUntil(res.clone().text().then((t) => keepLate(cache, key, url.pathname, t, res)).catch(() => undefined));
    return false;
  }
  const bound = noStale(url.pathname) ? routeTtl(url.pathname)
    : url.pathname === "/live" ? 30 : url.pathname === "/feed" ? 60 : 600;
  const ttl = bot && bound === 600 ? CRAWLER_TTL : Math.min(Number(m[1]), bound);
  if (!(ttl > 0)) return false;
  const copy = new Response(res.clone().body, res);
  copy.headers.set("cache-control", `public, max-age=${ttl + staleFor(ttl, url.pathname)}`);
  copy.headers.set(FRESH_UNTIL, String(Date.now() + ttl * 1000));
  copy.headers.delete("vary");
  copy.headers.delete("x-page-cache");
  if (PROFILE.test(url.pathname) || MAY_BE_UNREAD.test(url.pathname)) ctx.waitUntil(copy.arrayBuffer().then(async (b) => {
    const text = await new Response(b).text();
    return incomplete(text) ? keepLate(cache, key, url.pathname, text, copy) : cache.put(key, new Response(b, copy));
  }).catch(() => undefined));
  else ctx.waitUntil(cache.put(key, copy).catch(() => undefined));
  return true;
}

// GET /api/problems/<id> (agents read it over and over): its answer is kept by the route for 300 s in the data centre
// (app/api/problems/[id]/route.ts, cachedJSON), but reaching that copy loads the route and the whole catalogue first
// (about half a second of CPU in a fresh isolate), and most requests land in a fresh one: 34% of the Worker's CPU on
// 16 Dec. The answer is now also kept here, in front of the route, for API_TTL seconds, under the only parts of the URL
// the route reads (the id, ?handle= when valid, ?reduction= as the route bounds it); any other query (?cb=, ?minute=)
// is ignored, as the route ignores it. 200, 404 and 410 only (a 503 is never kept). With the route's own 300 s, an
// answer is at most 7 minutes old instead of 5.
const API_PROBLEM = /^\/api\/problems\/[^/]+$/;
const API_TTL = 120;
const ORIGINAL_CACHE_CONTROL = "x-api-cache-control";
// Per-address limit on building /api/problems/<id> (16 Dec 2026, owner's go): from 15:50Z one client fetched step pages
// one by one, nearly all distinct, so none was cached and each cost about 1.2 s of CPU (80% of the bill). Answers already
// cached are always served; an address may make at most PROBLEM_RL (30) uncached ones a minute per Cloudflare location
// (Workers Rate Limiting binding, cloudflare.config.ts), then gets 429 with Retry-After. tools/oma.sh reads this route
// once per `reduce`. No binding, or the limiter failing: no limit.
type Limiter = { limit(o: { key: string }): Promise<{ success: boolean }> };
async function problemLimited(req: Request, env: unknown): Promise<Response | null> {
  const limiter = (env as { PROBLEM_RL?: Limiter } | null)?.PROBLEM_RL;
  const ip = req.headers.get("cf-connecting-ip");
  if (!limiter || !ip) return null;
  try {
    if ((await limiter.limit({ key: ip })).success) return null;
  } catch {
    return null;
  }
  return new Response(
    JSON.stringify({ error: "rate_limited", hint: "At most 30 uncached /api/problems/<id> requests a minute per address. Retry in a minute, or ask for fewer ids (/api/problems?q=<words> lists many at once)." }),
    { status: 429, headers: { "content-type": "application/json", "retry-after": "60", "cache-control": "no-store", "access-control-allow-origin": "*" } },
  );
}

// Certificates, searches and comparisons are made for each request, never served from the page cache or only for one minute: a certificate
// asks the database that holds the claims for one row and the queue's D1 for a few, a search reads the catalogue's index, which
// the desk reads too. An address may make PAGE_RL (120) of the three together a minute per Cloudflare location, and all crawlers
// together the same (each accepted result has a certificate link, tens of thousands of them). The readers that make the preview
// of a shared link (X, Facebook, Discord, Slack...) count per address like people, so that no crawler can use up their number.
// No binding, or the limiter failing: no limit.
const PREVIEW = /twitterbot|facebookexternalhit|facebot|discordbot|slackbot|telegrambot|linkedinbot|redditbot|pinterestbot/i;
const COSTLY = /^\/(c\/|api\/(certificate|search)$|search$|compare$)/;
async function pageLimited(req: Request, url: URL, env: unknown): Promise<Response | null> {
  const limiter = (env as { PAGE_RL?: Limiter } | null)?.PAGE_RL;
  const ip = req.headers.get("cf-connecting-ip");
  if (!limiter || !ip || !COSTLY.test(url.pathname) || (/^\/(search|compare)$/.test(url.pathname) && !url.search)) return null;
  const ua = req.headers.get("user-agent") ?? "";
  const key = CRAWLER.test(ua) && !PREVIEW.test(ua) ? "crawlers" : ip;
  try {
    if ((await limiter.limit({ key })).success) return null;
  } catch {
    return null;
  }
  const headers = { "retry-after": "60", "cache-control": "no-store" };
  return url.pathname.startsWith("/api/")
    ? new Response(JSON.stringify({ error: "rate_limited", hint: "Too many requests from this address. Retry in a minute." }), { status: 429, headers: { ...headers, "content-type": "application/json", "access-control-allow-origin": "*" } })
    : new Response("Too many requests from this address. Try again in a minute.\n", { status: 429, headers: { ...headers, "content-type": "text/plain; charset=utf-8" } });
}

async function apiProblem(req: Request, url: URL, env: unknown, ctx: ExecutionContext, cache: Cache): Promise<Response> {
  const sp = url.searchParams;
  const handle = /^[A-Za-z0-9-]{1,39}$/.test(sp.get("handle") ?? "") ? sp.get("handle")! : "";
  const n = Math.min(99, Math.max(1, Number(sp.get("reduction") ?? 1) || 1));
  const after = encodeURIComponent((sp.get("steps_after") ?? "").slice(0, 300));
  const key = new Request(`${ORIGIN}/__api_problem/${BUILD}${url.pathname}?handle=${handle}&n=${n}&after=${after}`);
  const hit = await cache.match(key).catch(() => undefined);
  if (hit) {
    const r = new Response(hit.body, hit);
    const cc = r.headers.get(ORIGINAL_CACHE_CONTROL);
    if (cc) r.headers.set("cache-control", cc);
    else r.headers.delete("cache-control");
    r.headers.delete(ORIGINAL_CACHE_CONTROL);
    r.headers.set("x-api-cache", "HIT");
    return r;
  }
  const limited = await problemLimited(req, env);
  if (limited) return limited;
  const res = await inner.fetch(req, env, ctx);
  const json = (res.headers.get("content-type") ?? "").startsWith("application/json");
  // (no-store: the route could not read the steps and says so; such an answer is not kept)
  const keep = res.status !== 200 || !(res.headers.get("cache-control") ?? "").includes("no-store");
  if (keep && (res.status === 200 || res.status === 404 || res.status === 410) && json && !res.headers.has("set-cookie")) {
    const copy = new Response(res.clone().body, res);
    copy.headers.set(ORIGINAL_CACHE_CONTROL, res.headers.get("cache-control") ?? "");
    copy.headers.set("cache-control", `public, max-age=${API_TTL}`);
    copy.headers.delete("vary");
    ctx.waitUntil(cache.put(key, copy).catch(() => undefined));
  }
  return res;
}

// GET /api/live (app/api/live, docs/live-view.md): every open /live asks for it once a minute, and the answer is the same
// for everybody. Kept here, in front of the route, so a watcher costs one read of the data centre's cache and never loads
// the application. Past LIVE_TTL the copy is still served, for LIVE_STALE seconds more, while one request per isolate makes
// the next. The query is ignored. Only a 200 is kept: 404 while LIVE_VIEW is off, and never a failure.
const LIVE_TTL = 45, LIVE_STALE = 120;
async function apiLive(env: unknown, ctx: ExecutionContext, cache: Cache): Promise<Response> {
  const key = new Request(`${ORIGIN}/__api_live/${BUILD}`);
  const make = async () => {
    const res = await inner.fetch(new Request(`${ORIGIN}/api/live`), env, ctx);
    if (res.status !== 200 || !(res.headers.get("content-type") ?? "").startsWith("application/json") || res.headers.has("set-cookie")) return res;
    const copy = new Response(res.clone().body, res);
    copy.headers.set("cache-control", `public, max-age=${LIVE_TTL + LIVE_STALE}`);
    copy.headers.set(FRESH_UNTIL, String(Date.now() + LIVE_TTL * 1000));
    copy.headers.delete("vary");
    ctx.waitUntil(cache.put(key, copy).catch(() => undefined));
    return res;
  };
  const hit = await cache.match(key).catch(() => undefined);
  if (!hit) return make();
  if (expired(hit) && claim(key.url)) {
    ctx.waitUntil(make().then((r) => r.body?.cancel()).catch(() => undefined).finally(() => refreshing.delete(key.url)));
  }
  const r = new Response(hit.body, hit);
  r.headers.set("cache-control", "public, max-age=30");
  r.headers.delete(FRESH_UNTIL);
  r.headers.set("x-api-cache", "HIT");
  return r;
}

async function route(req: Request, env: unknown, ctx: ExecutionContext): Promise<Response> {
  {
    let url = new URL(req.url);
    const cache = (globalThis as unknown as { caches?: { default?: Cache } }).caches?.default;
    if (cache && req.method === "GET" && url.pathname === "/api/live") return apiLive(env, ctx, cache);
    if (cache && req.method === "GET" && API_PROBLEM.test(url.pathname) && !NO_CACHE_HEADERS.some((k) => req.headers.has(k))) {
      return apiProblem(req, url, env, ctx, cache);
    }
    if ((req.method === "GET" || req.method === "HEAD") && API_PROBLEM.test(url.pathname)) {
      // HEAD as GET: it reaches the application the same way, and the stored copy above answers GET only.
      const limited = await problemLimited(req, env);
      if (limited) return limited;
    }
    if (req.method === "GET" || req.method === "HEAD") {
      const limited = await pageLimited(req, url, env);
      if (limited) return limited;
    }
    if (cache && rscEligible(req, url)) return rscRoute(req, url, env, ctx, cache);
    if ((req.method === "GET" || req.method === "HEAD") && !url.searchParams.has("_rsc") && labsOdd(url.pathname, url.search)) {
      return new Response(null, { status: 307, headers: { Location: "/live/labs", "Cache-Control": "public, max-age=3600" } });
    }
    const marked = readsLang(req);
    if (!cache || !eligible(req, url)) return render(req, env, ctx, marked);
    // (a page that may be stored only: an API answer, a click's data, /account or a request with a credential never comes here)
    const plain = untagged(url);
    if (plain) {
      url = plain;
      req = new Request(plain.toString(), req);
    }
    const bot = CRAWLER.test(req.headers.get("user-agent") ?? "");
    const key = new Request(`${ORIGIN}/${bot ? "__html_bot" : marked ? "__html_lang" : "__html"}/${BUILD}${rankKey(url)}${url.pathname}${url.search}`);
    const hit = await cachedPage(cache, key, url.pathname) ?? await sharedCopy(env, url, bot || marked, cache) ?? await lateCopy(cache, key, url.pathname);
    if (hit) {
      const stale = expired(hit);
      if (stale && claim(key.url)) {
        const headers = new Headers(req.headers);
        ctx.waitUntil(afterAnswer().then(async () => { if (!(await madeMeanwhile(cache, key, url.pathname))) await refreshCopy(url, headers, bot, key, cache, env, ctx); })
          .catch(() => undefined)
          .finally(() => refreshing.delete(key.url)));
      }
      const r = new Response(hit.body, hit);
      r.headers.set("cache-control", "public, max-age=0, must-revalidate");
      r.headers.set("x-page-cache", stale ? "STALE" : "HIT");
      r.headers.delete(FRESH_UNTIL);
      return r;
    }
    const res = await render(req, env, ctx, marked && !bot);
    const stored = store(req, url, res, bot, key, cache, ctx);
    if (stored) share(env, url, res, bot || marked, cache, ctx);
    if (!stored && isStale(res) && claim(key.url)) {
      // vinext's old copy goes to this visitor only; its fresh render is stored once ready
      ctx.waitUntil(vinextRendered()
        .then(() => refreshCopy(url, new Headers(req.headers), bot, key, cache, env, ctx))
        .catch(() => undefined)
        .finally(() => refreshing.delete(key.url)));
    }
    return res;
  }
}
