import "server-only";
import { env } from "cloudflare:workers";
import { opsView } from "@/lib/opsstatus";
import type { Sample } from "@/lib/opsstatus-core";
import type { D1Like } from "@/lib/submitstore";
import { ownerDashOn, ownerGate } from "@/lib/ownergate";
import { KEYS, addPoint, pointOf, queryOf, readAnswer, specs, type Key, type Part, type Parts, type Point } from "@/lib/ownerfigures";
import { pageHtml, type Dash } from "@/lib/ownerpage";

/**
 * The owner's dashboard, GET /owner (docs/owner-dashboard.md). worker/entry.ts asks here before the application; anything but the
 * owner gets null, and the request goes on to the application, which knows no such page: its own 404. So nothing of this
 * is in a script, a navigation, a list of routes or a stored page. Off unless OWNER_DASH is "1".
 *
 * Costs next to nothing: one small row written every five minutes for the merges; Cloudflare is asked only when the owner opens the page,
 * at most every ten minutes, and its answers are kept in the site's private database.
 */
type Env = { SUBMISSIONS?: D1Like; OPS_SAMPLES?: unknown; LANDABLE_COUNT?: unknown; CF_ANALYTICS_TOKEN?: unknown; CF_ACCOUNT_ID?: unknown; CF_ZONE_ID?: unknown };
const bindings = () => env as unknown as Env;
const on = (v: unknown) => String(v ?? "").trim() === "1";
const TRAIL = "owner:trail", FIGURES = "owner:cf", SUPABASE = "owner:supabase";
const FRESH_MS = 10 * 60_000, WAIT_MS = 8000;
const put = (db: D1Like, k: string, v: string) =>
  db.prepare("INSERT INTO ops_state (k, v) VALUES (?1, ?2) ON CONFLICT (k) DO UPDATE SET v = excluded.v").bind(k, v).run();

/** A step of the Worker's cron, two minutes after each sample of lib/opsstatus.ts: its two counters, kept for an hour and forty minutes. */
export async function runOwnerTrail(at = Date.now()): Promise<void> {
  const { SUBMISSIONS: db, OPS_SAMPLES } = bindings();
  if (!db || !ownerDashOn() || !on(OPS_SAMPLES) || Math.floor(at / 60_000) % 5 !== 2) return;
  const { results } = await db.prepare("SELECT k, v FROM ops_state WHERE k IN ('latest', ?1)").bind(TRAIL).all<{ k: string; v: string }>();
  const get = (k: string) => results.find((r) => r.k === k)?.v ?? "null";
  const sample = JSON.parse(get("latest")) as Sample | null, was = (JSON.parse(get(TRAIL)) ?? []) as Point[];
  const next = sample ? addPoint(was, pointOf(sample)) : was;
  if (next !== was) await put(db, TRAIL, JSON.stringify(next));
}

/** The three Worker secrets, and the names of those that are missing or not of the right form (never their values). */
function access(): { token: string; tag: Record<"zones" | "accounts", string>; unset: string[] } {
  const e = bindings(), text = (v: unknown, re: RegExp) => (typeof v === "string" && re.test(v.trim()) ? v.trim() : "");
  const token = text(e.CF_ANALYTICS_TOKEN, /^[A-Za-z0-9_-]{20,200}$/), accounts = text(e.CF_ACCOUNT_ID, /^[0-9a-f]{32}$/), zones = text(e.CF_ZONE_ID, /^[0-9a-f]{32}$/);
  const unset = Object.entries({ CF_ANALYTICS_TOKEN: token, CF_ACCOUNT_ID: accounts, CF_ZONE_ID: zones }).filter(([, v]) => !v).map(([k]) => k);
  return { token, tag: { zones, accounts }, unset };
}

/** One figure from Cloudflare's own counters. Whatever goes wrong becomes a reason of ours: its text and the token are never logged. */
async function ask<K extends Key>(k: K, now: number, token: string, tag: Record<"zones" | "accounts", string>): Promise<Part<K>> {
  const s = specs(now)[k];
  try {
    const r = await fetch("https://api.cloudflare.com/client/v4/graphql", {
      method: "POST", redirect: "error", signal: AbortSignal.timeout(WAIT_MS),
      headers: { Authorization: `Bearer ${token}`, "Content-Type": "application/json" }, body: JSON.stringify({ query: queryOf(s as never, tag[s.scope]) }),
    });
    const got = readAnswer(s, r.status, await r.json().catch(() => null));
    return "v" in got ? { at: now, v: got.v } : { why: got.why };
  } catch { return { why: "silent" }; }
}

/** The kept answers, asked again when they are ten minutes old. The time is stored before the questions leave: two tabs at once ask once. */
async function figures(db: D1Like | undefined, now: number): Promise<{ parts: Parts; unset: string[] }> {
  const { token, tag, unset } = access();
  const stored = db ? (await db.prepare("SELECT v FROM ops_state WHERE k = ?1").bind(FIGURES).first<{ v: string }>())?.v ?? null : null;
  let was: { asked: number; parts: Parts } = { asked: 0, parts: {} };
  try { was = { ...was, ...(JSON.parse(stored ?? "{}") as object) }; } catch { /* (unreadable: asked again) */ }
  // (without a place to keep the time, nothing says when it was last asked: not asked)
  if (unset.length || !db || now - was.asked < FRESH_MS) return { parts: was.parts, unset };
  const mark = JSON.stringify({ asked: now, parts: was.parts });
  const won = stored === null
    ? await db.prepare("INSERT INTO ops_state (k, v) VALUES (?1, ?2) ON CONFLICT (k) DO NOTHING RETURNING k").bind(FIGURES, mark).first()
    : await db.prepare("UPDATE ops_state SET v = ?2 WHERE k = ?1 AND v = ?3 RETURNING k").bind(FIGURES, mark, stored).first();
  if (!won) return { parts: was.parts, unset };
  const got = await Promise.all(KEYS.map(async (k) => [k, await ask(k, now, token, tag)] as const));
  // (a failure keeps the last good figure, with its time)
  const parts = Object.fromEntries(got.map(([k, p]) => [k, p.why ? { ...was.parts[k], why: p.why } : p])) as Parts;
  await put(db, FIGURES, JSON.stringify({ asked: now, parts }));
  return { parts, unset };
}

async function read(now: number): Promise<Dash> {
  const db = bindings().SUBMISSIONS;
  // (each source on its own: one that fails is said on the page, the others are shown)
  const none = async <T>(f: () => Promise<T>) => { try { return { ok: true, v: await f() }; } catch { return { ok: false, v: null }; } };
  const [view, trail, cf, supabase] = await Promise.all([
    none(opsView),
    none(async () => JSON.parse((await db?.prepare("SELECT v FROM ops_state WHERE k = ?1").bind(TRAIL).first<{ v: string }>())?.v ?? "[]") as Point[]),
    none(() => figures(db, now)),
    // (dollars a month, written there by hand: the code is public, the amount is not)
    none(async () => { const v = (await db?.prepare("SELECT v FROM ops_state WHERE k = ?1").bind(SUPABASE).first<{ v: string }>())?.v ?? ""; return /^\d{1,5}(\.\d{1,2})?$/.test(v) ? Number(v) : null; }),
  ]);
  // (LANDABLE_COUNT, as lib/opsstatus.ts landableOn reads it: the queue's tile of files that can still land, lib/landable.ts)
  return { now, landable: on(bindings().LANDABLE_COUNT), sample: view.v?.sample ?? null, hours: view.v?.hours ?? [], trail: trail.v ?? [], parts: cf.v?.parts ?? {}, unset: cf.v?.unset ?? access().unset, supabase: supabase.v, dbDown: !db || !view.ok || !trail.ok || !cf.ok };
}

/** null: not the owner (or switched off), and nothing more is said. */
export async function ownerDash(cookieHeader: string | null, now = Date.now()): Promise<Response | null> {
  if (!ownerDashOn() || !(await ownerGate(cookieHeader))) return null;
  const nonce = [...crypto.getRandomValues(new Uint8Array(16))].map((b) => b.toString(16).padStart(2, "0")).join("");
  return new Response(pageHtml(await read(now), nonce), { headers: {
    "Content-Type": "text/html; charset=utf-8", "Cache-Control": "private, no-store", Vary: "Cookie", "X-Robots-Tag": "noindex, nofollow, noarchive",
    // (nothing may run, load, be sent or be framed; the page's own style only)
    "Content-Security-Policy": `default-src 'none'; style-src 'nonce-${nonce}'; base-uri 'none'; form-action 'none'; frame-ancestors 'none'`,
    "X-Frame-Options": "DENY", "X-Content-Type-Options": "nosniff", "Referrer-Policy": "no-referrer", "Cross-Origin-Opener-Policy": "same-origin", "Cross-Origin-Resource-Policy": "same-origin",
  } });
}
