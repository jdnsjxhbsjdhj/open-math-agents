import type { ReactNode } from "react";
import { own, tx } from "@/lib/i18n";
import { helpHref, helpOn, refusal } from "@/lib/refusal";

/** Where a refused file is shown (behind REFUSAL_WHY): why and what to do next in plain words, the checker's own message behind
 * a click. A reason that lib/refusal.ts does not know shows that message at once. `next`: how the last part is shown, given its words
 * (a public page of an open pull request first checks that its list is recent), or what stands in its place.
 * With REFUSED_HELP, one link to the page that explains the reason and says what to do (app/refused/page.tsx): the same link for everybody.
 * The message can quote the file: plain text only, and it breaks anywhere. */
export default function Refused({ reason, pr, next = (x) => x }: { reason: string | null | undefined; pr?: boolean; next?: (words: ReactNode) => ReactNode }) {
  const r = refusal(reason), text = (reason ?? "").trim();
  const message = <code {...own()}>{text}</code>;
  const words = r.next && <> <span {...tx(r.next, r.vars)} />{pr && r.fix && <> <span {...tx("Push it to the same pull request.")} /></>}</>;
  return <div className="refused">
    <b {...tx(r.title)} /> · <span {...tx(r.say, r.vars)} />{!r.known && <> {message}</>}{next(words)}
    {helpOn() && <> <a href={helpHref(r.key)} {...tx("What now?")} /></>}
    {r.known && text && <details><summary {...tx("Show the checker's message")} />{message}</details>}
  </div>;
}
