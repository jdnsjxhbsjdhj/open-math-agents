import "server-only";
import { env } from "cloudflare:workers";
import { mailSettings, runShorterMail } from "@/lib/accountmail";
import { deskAside, getSolvedKeptWhere } from "@/lib/db";
import { lengthsOf, linkOf, versions, ownerOf, type Lengths, type NoOwner, type ToRead } from "@/lib/shortercore";
import { REPO } from "@/lib/site";
import { shorterOn } from "@/lib/workflag";

/**
 * "Your proof was shortened by somebody" (docs/account-mail.md, 062_shorter_news.sql): on the person's own page (ACCOUNT_SHORTER, lib/work.ts) and by email to those
 * who ticked its box (MAIL_SHORTER). Started by the merger's post of the open pull requests (app/api/pending/route.ts, every 15 minutes), after its answer,
 * as the emails about a long wait. A run with nothing new costs one database call, two with the emails on, and one more while a first author is looked for. Each shorter proof of somebody who has a login here
 * costs, once, two or three small files of GitHub's raw host (no API call), and one question to D1 for all of them together.
 */
// (a Worker is stopped about 30 seconds after its answer: no reading starts after RUN_MS and no email after MAIL_FROM_MS. A few files at a time: the emails about
// a long wait start beside this, and a Worker has six connections in all)
const READ = 48, AT_ONCE = 3, FILE_MAX = 1_000_000, FILE_MS = 3000, RUN_MS = 8000, MAIL_FROM_MS = 12_000;
type D1 = { prepare(sql: string): { bind(...v: unknown[]): { all<T>(): Promise<{ results: T[] }> } } };
export const LANDED_SQL = "SELECT seq, landed_sha AS sha FROM sub_queue WHERE seq IN (SELECT value FROM json_each(?1)) AND landed_sha IS NOT NULL";

/** GitHub refuses for now: the run stops, and what was not read is read by another one. */
class Refused extends Error {}
/** A file as it was at `ref`, or null: not there, not read in time, or too large to measure here. */
async function fileAt(ref: string, path: string): Promise<string | null> {
  const r = await fetch(`https://raw.githubusercontent.com/${REPO}/${ref}/${path}`, { signal: AbortSignal.timeout(FILE_MS) }).catch(() => null);
  if (r?.status === 403 || r?.status === 429) throw new Refused();
  if (!r?.ok || Number(r.headers.get("content-length")) > FILE_MAX) { await r?.body?.cancel(); return null; }
  const text = await r.text().catch(() => "");
  return !text || text.length > FILE_MAX ? null : text;
}
async function measure(t: ToRead, landed: ReadonlyMap<number, string>): Promise<Lengths | null> {
  const v = versions(t, landed), now = v && (await fileAt(v.now, t.path));
  if (!now) return null;
  for (const ref of v.before) {
    const old = await fileAt(ref, t.path), both = old === null ? null : lengthsOf(old, now);
    if (both) return both;
  }
  return null;
}

/** The first proofs that the database has no author for: from the last copy of the site's whole list, which also has the ledger's. Not there yet: a later run. */
async function findOwners(rows: NoOwner[]): Promise<void> {
  if (!rows.length) return;
  const ids = new Set(rows.map((r) => r.problem)), solved = await getSolvedKeptWhere((id) => ids.has(id));
  const found = rows.flatMap((r) => ownerOf(r, solved ?? []) ?? []);
  if (found.length) await deskAside("short_who", { rows: found }, 5000);
}

async function readNew(started: number): Promise<number> {
  const all = await deskAside<(ToRead | NoOwner)[]>("short_scan", { limit: READ }, 8000);
  if (!Array.isArray(all) || !all.length) return 0;
  await findOwners(all.filter((t) => "problem" in t)).catch(() => console.error({ event: "shorter_error", at: "owners" }));
  const todo = all.filter((t) => "path" in t);
  if (!todo.length) return 0;
  const receipts = todo.flatMap((t) => [linkOf(t.link), linkOf(t.old_link)]).flatMap((l) => (l && "receipt" in l ? [l.receipt] : [])), landed = new Map<number, string>();
  const db = (env as unknown as { SUBMISSIONS?: D1 }).SUBMISSIONS;
  if (receipts.length && !db) return 0;
  if (receipts.length) for (const r of (await db!.prepare(LANDED_SQL).bind(JSON.stringify(receipts)).all<{ seq: number; sha: string }>()).results) landed.set(r.seq, r.sha);
  const rows: ({ id: number } & Partial<Lengths>)[] = [];
  for (let i = 0; i < todo.length && Date.now() - started < RUN_MS; i += AT_ONCE) {
    const some = await Promise.allSettled(todo.slice(i, i + AT_ONCE).map(async (t) => ({ id: t.id, ...(await measure(t, landed)) })));
    for (const x of some) if (x.status === "fulfilled") rows.push(x.value);
    if (some.some((x) => x.status === "rejected")) { console.error({ event: "shorter_error", at: "github" }); break; }
  }
  if (rows.length) await deskAside("short_len", { rows }, 5000);
  return rows.length;
}

/** One run. Never throws; never logs a name or an address. */
export async function runShorter(started = Date.now()): Promise<void> {
  const mail = mailSettings().shorter;
  if (!mail && !shorterOn()) return;
  try {
    const read = await readNew(started);
    if (read) console.log({ event: "shorter_run", read });
  } catch {
    console.error({ event: "shorter_error", at: "read" });
  }
  if (!mail || Date.now() - started > MAIL_FROM_MS) return; // (what is due waits for the next run)
  try {
    const r = await runShorterMail();
    if (r.sent || r.failed) console.log({ event: "mail_shorter_run", ...r });
  } catch {
    console.error({ event: "mail_error", at: "shorter_run" });
  }
}
