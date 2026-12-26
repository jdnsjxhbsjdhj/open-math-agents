import type { Metadata } from "next";
import { notFound } from "next/navigation";
import Link from "@/components/Link";
import LinkToken from "@/components/LinkToken";
import { mailLinksOpen, mailSettings } from "@/lib/accountmail";
import { authSettings } from "@/lib/auth";
import { TOKEN } from "@/lib/mailcore";
import { N, texts, tr, tx } from "@/lib/i18n";

// Where the links of the emails lead. Never cached (worker/entry.ts skips /account). Opening it changes nothing: the button
// does. A confirmation's token is after a "#" (components/LinkToken.tsx): the server's logs never see it. A stop link has
// its token in the address, as mail programs' own unsubscribe needs (RFC 8058): all it can do is turn those emails off.
export const dynamic = "force-dynamic";
export const metadata: Metadata = { title: "Email", robots: { index: false, follow: false }, referrer: "same-origin" };

const DONE: Record<string, [string, string]> = {
  confirmed: [N("Your address is confirmed"), N("To hear about accepted work, tick the box in your account settings.")],
  stopped: [N("These emails are off"), N("You will get no more emails about accepted pull requests and proofs. You can turn them on again in your account settings.")],
  invalid: [N("This link does not work"), N("It was used already or is too old. You can ask for another in your account settings.")],
  unavailable: [N("Please try again"), N("The site could not do this just now. The link still works: open it again in a minute.")],
};
/** The same once the emails about a long wait, about shorter versions or about refused files are on (MAIL_WAITING, MAIL_SHORTER, MAIL_REFUSED): the link turns all of them off. */
const BOTH: Record<string, string> = {
  stopped: N("You will get no more emails about your pull requests and proofs. You can turn them on again in your account settings."),
};
/** The same where accounts can have a password (AUTH_PASSWORDS): without one there is nothing to reset. */
const WITH_PASSWORDS: Record<string, string> = {
  confirmed: N("It can now be used to reset your password. To hear about accepted work, tick the box in your account settings."),
  invalid: N("It was used already, is too old, or the password was changed since. You can ask for another in your account settings."),
};

export default async function Email({ searchParams }: { searchParams: Promise<Record<string, string | string[] | undefined>> }) {
  if (!mailLinksOpen()) notFound();
  const q = await searchParams;
  const token = (v: unknown) => (typeof v === "string" && TOKEN.test(v) ? v : null);
  const stop = token(q.stop), done = typeof q.done === "string" && Object.hasOwn(DONE, q.done) ? q.done : null;
  const { waiting, shorter, refused } = mailSettings(), both = waiting || shorter || refused;
  const said = done && [DONE[done][0], (authSettings().passwords && WITH_PASSWORDS[done]) || (both && BOTH[done]) || DONE[done][1]];
  const cutStop = !stop && !done && q.stop !== undefined; // (a link to stop the emails that lost its end is not a confirmation)
  const cut = texts(["This link is incomplete. Open it again from the message, or ask for another in"]);
  if (!stop && !done && !cutStop) return (
    <main className="wrap prose" style={{ maxWidth: 720 }}>
      <h1 {...tx("Confirm your email address")} />
      <LinkToken name="confirm" field="t" action="/api/mail/confirm"
        none={<p {...cut.mark}>{`${cut.text[0]} `}<Link href="/account/work?settings=open#email" {...tx("your account settings")} />.</p>}>
        <p {...tx("This makes the address part of your account.")} />
        <button type="submit" className="btn primary" {...tx("Confirm this address")} />
      </LinkToken>
    </main>
  );
  const [title, text] = stop ? [N("Stop these emails?"), both ? N("You will get no more emails about your pull requests and proofs. Your proofs and points do not change.")
    : N("You will get no more emails about accepted pull requests and proofs. Your proofs and points do not change.")]
    : said ?? DONE.invalid;
  return (
    <main className="wrap prose" style={{ maxWidth: 720 }}>
      <h1 {...tx(title)} />
      {cutStop ? <p {...tr("This link is incomplete. Open it again from the message, or untick the box in <a>your account settings</a>.", { a: "/account/work?settings=open#email" })} /> : <p {...tx(text)} />}
      {stop ? (
        <form method="post" action="/api/mail/unsubscribe">
          <input type="hidden" name="t" value={stop} />
          <button type="submit" className="btn primary" {...tx("Stop these emails")} />
        </form>
      ) : !cutStop && <p><Link href="/account/work?settings=open#email" {...tx("Account settings")} /></p>}
    </main>
  );
}
