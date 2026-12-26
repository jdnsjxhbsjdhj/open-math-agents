import "server-only";
import { env } from "cloudflare:workers";
import { sendOpsNotice } from "@/lib/accountmail";
import type { Sample } from "@/lib/opsstatus-core";
import { SITE } from "@/lib/site";
import type { D1Like } from "@/lib/submitstore";
import { EMPTY, noticeText, readingOf, step, unsent, type State } from "@/lib/opsnotice-core";

/**
 * The operations notice (docs/ops-notice.md): one step of the Worker's cron, one minute after each sample of
 * lib/opsstatus.ts, in a run of its own. It reads two small rows, never GitHub or the queue; no page or route calls it.
 * Off unless OPS_NOTICE is "1".
 */
type Env = { SUBMISSIONS?: D1Like; OPS_SAMPLES?: unknown; OPS_NOTICE?: unknown };
const bindings = () => env as unknown as Env;
const on = (v: unknown) => String(v ?? "").trim() === "1";
const KEY = "notice";

export async function runOpsNotice(at = Date.now()): Promise<void> {
  const { SUBMISSIONS: db, OPS_SAMPLES, OPS_NOTICE } = bindings();
  if (!db || !on(OPS_NOTICE) || !on(OPS_SAMPLES) || Math.floor(at / 60_000) % 5 !== 1) return;
  const { results } = await db.prepare("SELECT k, v FROM ops_state WHERE k IN ('latest', ?1)").bind(KEY).all<{ k: string; v: string }>();
  const get = (k: string) => results.find((r) => r.k === k)?.v ?? null;
  const sample = JSON.parse(get("latest") ?? "null") as Sample | null, stored = get(KEY), was = stored ? (JSON.parse(stored) as State) : EMPTY;
  // (an old sample says nothing about now)
  if (!sample || at - sample.at > 10 * 60_000) return;
  const { state, notice } = step(was, readingOf(sample), at);
  if (state === was) return;
  // Stored before anything is sent, and only over what was read: of two runs at once, one sends.
  const v = JSON.stringify(state);
  const won = stored === null
    ? await db.prepare("INSERT INTO ops_state (k, v) VALUES (?1, ?2) ON CONFLICT (k) DO NOTHING RETURNING k").bind(KEY, v).first()
    : await db.prepare("UPDATE ops_state SET v = ?2 WHERE k = ?1 AND v = ?3 RETURNING k").bind(KEY, v, stored).first();
  if (!won || !notice) return;
  const failed = await sendOpsNotice(noticeText(notice, SITE, at));
  if (failed === null) return;
  if (failed !== was.failed) console.error({ event: "ops_notice_not_sent", why: failed });
  await db.prepare("UPDATE ops_state SET v = ?2 WHERE k = ?1 AND v = ?3").bind(KEY, JSON.stringify(unsent(was, state, failed)), v).run();
}
