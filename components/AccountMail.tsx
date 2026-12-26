import { PasswordField } from "@/components/PasswordFields";
import { authSettings } from "@/lib/auth";
import { mailReady, mailSettings, mailState } from "@/lib/accountmail";
import { N, tr, tx } from "@/lib/i18n";

const NOTES: Record<string, string> = {
  check: N("Look in your inbox: a message with a confirmation link is on its way. It works for 24 hours."),
  bad_email: N("This does not look like an email address."),
  rate_limited: N("Too many tries or messages. Please try again later."),
  unavailable: N("This could not be done just now. Please try again in a few minutes."),
  bad_password: N("The password is not right. Nothing was changed."),
  login_again: N("Nothing was changed: this needs your password, or a login with GitHub or Google less than 15 minutes ago."),
  removed: N("Your address is removed."),
  on: N("Saved: you will get an email when your pull requests and proofs are accepted."),
  off: N("Saved: no more emails about your pull requests and proofs."),
  // where the 14-day box is shown, what was saved of both
  both: N("Saved: you will get an email when your pull requests and proofs are accepted, and at most one a week when something you sent over 14 days ago still waits."),
  first: N("Saved: you will get an email when your pull requests and proofs are accepted, and none about a long wait."),
  neither: N("Saved: no emails about your pull requests and proofs, neither when they are accepted nor about a long wait."),
  late_alone: N("Saved, but the email about a long wait stays off: it works only when the first box is ticked too. You will get no emails about your pull requests and proofs."),
  half_on: N("Half saved: you will get an email when your pull requests and proofs are accepted, but the box about a long wait could not be saved. Please try again in a few minutes."),
  half_off: N("Saved: no more emails about your pull requests and proofs. The box about a long wait could not be saved, but it does nothing while the first one is not ticked."),
  shorts_fail: N("The box about shorter versions could not be saved. The other boxes are saved. Please try again in a few minutes."),
  first_only: N("Only the first box could be saved. Please try again in a few minutes."),
};

/** ?mail=refs_fail. Apart from NOTES: it has no Chinese or Hindi translation yet (docs/languages.md: left to a reader of the language), and
 * tests/account-said.test.mjs asks one of every sentence of NOTES. It is shown in English there until then. */
const REFS_FAIL = N("The box about refused files could not be saved. The other boxes are saved. Please try again in a few minutes.");
/** Where accounts have no password (AUTH_PASSWORDS off), none is asked for. */
const LOGIN_AGAIN = N("Nothing was changed: this needs a login with GitHub or Google less than 15 minutes ago.");

/** What ?mail= says, or null: also at the top of the page (components/AccountSettings.tsx AccountSaid). */
export const mailNote = (note: unknown): string | null => (note === "refs_fail" ? REFS_FAIL : note === "login_again" && !authSettings().passwords ? LOGIN_AGAIN : typeof note === "string" && Object.hasOwn(NOTES, note) ? NOTES[note] : null);

/** The email part of the account settings, for its signed-in owner only: the address, its confirmation, and the box for the
 * "accepted" emails (not ticked until its owner does). Adding, changing or removing it asks for the password, unless this login was just made with
 * GitHub or Google (the database decides: oma_auth_who). Nothing while mail is off. `session`: its SHA-256. `github`: a GitHub login is linked. `query`: the page's searchParams (?mail=). */
export default async function AccountMail({ session, github, query }: { session: string; github: boolean; query: Promise<object> }) {
  if (!mailReady()) return null;
  const s = await mailState(session), message = mailNote(((await query) as { mail?: unknown }).mail);
  const ask = Boolean(s?.password) && authSettings().passwords && !s?.recent, may = Boolean(s?.recent) || ask;
  return (<>
    <h2 id="email" {...tx("Email")} />
    {message && <p className="callout" role="status" {...tx(message)} />}
    {s?.email && <p style={{ overflowWrap: "anywhere" }}><span {...tr("<b>{email}</b>, confirmed.", {}, { email: s.email })} />{" "}<span {...tx(s.hidden ? "Log in with GitHub, Google or your password to see it whole." : "Only you see it here.")} /></p>}
    {s?.pending && <p style={{ overflowWrap: "anywhere" }} {...tr("<b>{email}</b> is waiting for its confirmation link to be opened.", {}, { email: s.pending })} />}
    {s && !s.email && !s.pending && <p {...tx(authSettings().passwords
      ? "Optional. It lets you reset your password. If you ask, we also email you when your work is accepted. Nobody else sees your address."
      : "Optional. If you ask, we email you when your work is accepted. Nobody else sees your address.")} />}
    {!s ? <p {...tx("Your address cannot be read just now. Please try again in a few minutes.")} /> : may ? (
      // one form, so that the password is typed once: the button pressed says what to do
      <form method="post" action="/api/account/mail">
        <label style={{ display: "flex", flexDirection: "column", gap: 6, maxWidth: 420, margin: "0 0 14px" }}>
          <span {...tx(s.email ? "New address" : "Email address")} />
          <input className="input" type="email" name="email" required maxLength={254} autoComplete="email" defaultValue={!s.email && s.pending && !s.hidden ? s.pending : ""} />
        </label>
        {!s.email && github && mailSettings().accepted && <><input type="hidden" name="asked" value="1" /><TellMe on={s.wanted === true} /></>}
        {ask && <PasswordField />}
        <div style={{ display: "flex", flexWrap: "wrap", gap: 10 }}>
          <button type="submit" name="do" value="save" className="btn" {...tx(s.email ? "Change address" : s.pending ? "Send again" : "Add address")} />
          {(s.email || s.pending) && <button type="submit" name="do" value="remove" formNoValidate className="btn" {...tx("Remove address")} />}
        </div>
      </form>
    ) : <p {...tx(s.signin
      ? "For safety, this needs a fresh login: log out, log in again with a GitHub or Google account already linked here, and come back within 15 minutes."
      : authSettings().passwords ? "To add, change or remove your address, link GitHub or add a password first, then log in with it." : "To add, change or remove your address, link GitHub first, then log in with it.")} />}
    {s?.email && mailSettings().accepted && (github ? (
      <form method="post" action="/api/account/mail" style={{ marginTop: 18 }}>
        <TellMe on={s.accepted} />
        {s.waiting !== undefined && <AlsoLate on={s.waiting} />}
        {s.shorter !== undefined && <AlsoShorter on={s.shorter} />}
        {s.refused !== undefined && <AlsoRefused on={s.refused} />}
        <button type="submit" name="do" value="prefs" className="btn" {...tx("Save")} />
      </form>
    ) : <p className="sub" {...tx("Link GitHub to be told when your pull requests and proofs are accepted: they are credited to GitHub accounts.")} />)}
  </>);
}

/** The box of the "accepted" emails: ticked, they are sent; not ticked, they are not. */
function TellMe({ on }: { on: boolean }) {
  return (
    <label style={{ display: "flex", gap: 10, alignItems: "flex-start", maxWidth: 520, margin: "0 0 14px" }}>
      <input type="checkbox" name="accepted" value="1" defaultChecked={on} style={{ marginTop: 5 }} />
      <span><span {...tx("Email me when my pull requests and proofs are accepted.")} />{" "}<span className="sub" {...tx("The first at once, then at most one email every 6 hours. Every email has a link to stop them.")} /></span>
    </label>
  );
}

/** The box of the emails about a long wait (lib/waitmail.ts), shown once they are switched on: never ticked for anybody, since the box above was
 * ticked for accepted work only. It counts only with that one: the stop link turns both off. */
function AlsoLate({ on }: { on: boolean }) {
  return (
    <label style={{ display: "flex", gap: 10, alignItems: "flex-start", maxWidth: 520, margin: "0 0 14px 24px" }}>
      <input type="hidden" name="waits" value="1" />
      <input type="checkbox" name="waiting" value="1" defaultChecked={on} style={{ marginTop: 5 }} />
      <span><span {...tx("Also at most one email a week when something you sent over 14 days ago still waits.")} />{" "}<span className="sub" {...tx("It works only when the first box is ticked too.")} /></span>
    </label>
  );
}

/** The box of the emails about shorter versions (lib/shorternews.ts), shown once they are switched on: as the one above, never ticked for anybody, since the
 * first box was ticked for accepted work and this is somebody else's. */
function AlsoShorter({ on }: { on: boolean }) {
  return (
    <label style={{ display: "flex", gap: 10, alignItems: "flex-start", maxWidth: 520, margin: "0 0 14px 24px" }}>
      <input type="hidden" name="shorts" value="1" />
      <input type="checkbox" name="shorter" value="1" defaultChecked={on} style={{ marginTop: 5 }} />
      <span><span {...tx("Also at most one email a day when somebody's shorter version replaces a proof of yours.")} />{" "}<span className="sub" {...tx("It works only when the first box is ticked too.")} /></span>
    </label>
  );
}

/** The box of the emails about refused files (lib/refusedmail.ts), shown once they are switched on: as the two above, never ticked for anybody, since the
 * first box was ticked for accepted work. The reason is given in the site's own words; the checker's message stays on the page of the file. */
function AlsoRefused({ on }: { on: boolean }) {
  return (
    <label style={{ display: "flex", gap: 10, alignItems: "flex-start", maxWidth: 520, margin: "0 0 14px 24px" }}>
      <input type="hidden" name="refs" value="1" />
      <input type="checkbox" name="refused" value="1" defaultChecked={on} style={{ marginTop: 5 }} />
      <span><span {...tx("Also at most one email a day when a pull request or a file of yours is refused, with the reason in plain words.")} />{" "}<span className="sub" {...tx("It works only when the first box is ticked too.")} /></span>
    </label>
  );
}
