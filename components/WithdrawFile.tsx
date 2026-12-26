"use client";
import { useEffect, useRef, useState, type FormEvent } from "react";
import { both, fit, ta, tr, trs, tx } from "@/lib/i18n";
import { isSaid, SAID, warning } from "@/lib/withdrawcore";

const SAY = Object.values(SAID);

/** "Withdraw" beside a file that waits (/account/work), then what it means and the button that does it. A plain form in a <details>:
 * it works without scripts too, and then the page itself says how it ended. */
export default function WithdrawFile({ seq, path }: { seq: number; path: string }) {
  const [busy, setBusy] = useState(false), [done, setDone] = useState(false), [say, setSay] = useState("");
  // (the button that had the focus is gone: it goes to what replaced it, which is then read out)
  const said = useRef<HTMLParagraphElement>(null);
  useEffect(() => { if (done) said.current?.focus(); }, [done]);
  async function send(e: FormEvent) {
    e.preventDefault();
    if (busy) return;
    setBusy(true); setSay("");
    let text: string = SAID.unsure, ok = false;
    try {
      const r = await fetch("/api/account/withdraw", { method: "POST", headers: { Accept: "application/json" }, body: new URLSearchParams({ file: String(seq) }) });
      const a = (await r.json()) as { said?: unknown };
      if (isSaid(a.said)) { text = SAID[a.said]; ok = a.said === "withdrawn"; }
    } catch { /* no answer */ }
    setBusy(false); setDone(ok); setSay(text);
  }
  if (done) return <p className="withdraw-said" role="status" tabIndex={-1} ref={said}
    {...tr("<b>Withdrawn.</b> It has left the queue. <a>Its receipt</a> stays and says so within a minute.", { a: `/r/${seq}` })} />;
  return (
    <details className="withdraw">
      <summary {...both(ta("aria-label", "Withdraw receipt {seq}", { seq: String(seq) }), tx("Withdraw"))} />
      <form method="post" action="/api/account/withdraw" onSubmit={send}>
        <p {...trs(warning(path).map((s) => [s]))} />
        <input type="hidden" name="file" value={seq} />
        <button type="submit" className="btn" disabled={busy} {...(busy ? tx("Withdrawing…") : tx("Withdraw receipt {seq}", { seq: String(seq) }))} />
      </form>
      <p role="status" {...fit(say, SAY)} />
    </details>
  );
}
