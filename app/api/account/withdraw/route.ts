import { accountFromCookies, authOn, authSettings, notFound, seeOther } from "@/lib/auth";
import { claimedHandle, sameOrigin } from "@/lib/authcore";
import { readCapped } from "@/lib/deskthrottle";
import { pwTake } from "@/lib/passwordauth";
import { withdrawLimits } from "@/lib/passwordcore";
import { submitRestoreGuard } from "@/lib/submitenv";
import { sentFile, signedByPresentKey, standing, withdrawDb, withdrawFile } from "@/lib/withdraw";
import { SAID, STATUS, type Said } from "@/lib/withdrawcore";
import { withdrawOn } from "@/lib/workflag";

export const dynamic = "force-dynamic";

/**
 * POST file=<receipt number> (components/WithdrawFile.tsx on /account/work, this site only): the signed-in person takes their own
 * waiting file out of the queue. There is no GET. Whose file it is comes from the linked GitHub account of the session, never from the request.
 *
 * The queue knows people by their GitHub name, and a name can change hands. So two more things are asked of GitHub, and any doubt refuses:
 *  - that this account (by its permanent number) held the name after the file came, within 24 hours (confirmName with `since`): somebody who gave the
 *    name up cannot take back what its new holder sends;
 *  - that the key that signed the file is on the account's list now (signedByPresentKey): who takes a name over cannot take back
 *    what its former holder sent.
 *
 * Answers JSON to the button, and goes back to the page for a plain form.
 */
export async function POST(req: Request): Promise<Response> {
  const cfg = authSettings();
  if (!withdrawOn() || !authOn(cfg)) return notFound();
  const button = (req.headers.get("accept") ?? "").includes("application/json");
  const answer = (said: Said, at?: string) => button
    ? Response.json({ said, text: SAID[said], ...(at ? { at } : {}) }, { status: STATUS[said] ?? 409, headers: { "Cache-Control": "private, no-store", Vary: "Cookie" } })
    : seeOther(cfg, said === "not_signed_in" ? "/login?error=not_signed_in" : `/account/work?withdraw=${said}#site-files`);
  if (!sameOrigin(req.url, req.headers.get("origin"), req.headers.get("sec-fetch-site"))) return answer("forbidden");
  const me = await accountFromCookies(req.headers.get("cookie"), cfg);
  if (!me) return answer("not_signed_in");
  const handle = claimedHandle(me.account.identities);
  if (!handle) return answer("unlinked");
  const file = new URLSearchParams(await readCapped(req, 1024).catch(() => "")).get("file") ?? "";
  if (!/^[1-9]\d{0,14}$/.test(file)) return answer("unknown");
  const wait = await pwTake(withdrawLimits(cfg.secret, me.account.account));
  if (wait) return answer(wait);
  const db = withdrawDb(), seq = Number(file);
  let sentOff = false; // (the write has left for the database: from then on, a failure does not say that nothing was withdrawn)
  const ended = async (r: { said: Said; at?: string }) => {
    if (r.said === "withdrawn") await import("@/lib/work").then((w) => w.forgetMine(handle, me.account.account)).catch(() => undefined);
    return answer(r.said, r.at);
  };
  try {
    const { confirmName } = await import("@/lib/work"); // (the catalogue comes with it: only for a real try)
    // (a database being restored is left alone: lib/submitcore.ts)
    if (!db || (await submitRestoreGuard()).closed) return answer("unavailable");
    const sent = await sentFile(db, seq, handle), came = sent ? Date.parse(sent.at) : 0;
    if (Number.isNaN(came) || (await confirmName(me.account.identities, handle, cfg, Date.now(), came)) !== "yes") return answer("unconfirmed");
    if (sent?.state === "queued") {
      const key = await signedByPresentKey(sent, handle);
      if (key !== "yes") return answer(key === "no" ? "key" : "unconfirmed");
    }
    sentOff = sent?.state === "queued";
    return await ended(sentOff ? await withdrawFile(db, seq, handle) : await standing(db, seq, handle));
  } catch (e) {
    console.error("account: file not withdrawn", e instanceof Error ? e.message : "error");
    if (!db || !sentOff) return answer("unavailable");
    const r = await standing(db, seq, handle).catch(() => null);
    return !r ? answer("unsure") : r.said === "again" ? answer("unavailable") : ended(r);
  }
}
