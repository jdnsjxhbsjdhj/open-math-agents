import Link from "@/components/Link";
import { tr, tx } from "@/lib/i18n";
import { PasswordField } from "@/components/PasswordFields";

/**
 * No GitHub name for this login: nothing can be shown as theirs. `linked`: a GitHub account is linked, but the name it had
 * when it last logged in is held here by another one (038 oma_github_names), or changed.
 * Linking asks for the password or a recent login (lib/auth.ts linkState): `proof` says which this login needs ("now": nothing
 * more; null: it could not be read).
 */
export default function WorkUnlinked({ canLink, linked, proof }: { canLink: boolean; linked: boolean; proof: "now" | "password" | "again" | null }) {
  return (
    <div className="prose account-note">
      {linked ? <>
        <p {...tr("Your GitHub account is linked, but its name changed, or another account used it here first. Log out and log in with GitHub again. If this stays, see <a>About</a>.", { a: "/about" })} />
      </> : <>
        <p {...tx("Link your GitHub account to see your points, your place and your pull requests here.")} />
        {!canLink ? <p className="callout" {...tx("Linking GitHub is not available right now.")} /> : proof === "now" || proof === "password" ? (
          <form method="post" action="/api/auth/github/start">
            <input type="hidden" name="mode" value="link" />
            {proof === "password" && <PasswordField />}
            <button type="submit" className="btn primary" {...tx("Link GitHub")} />
          </form>
        ) : proof === "again" ? <p className="callout" {...tx("For safety, this needs a fresh login: log out, log in again with a GitHub or Google account already linked here, and come back within 15 minutes.")} />
          : <p className="callout" {...tx("GitHub cannot be linked just now. Please try again in a few minutes.")} />}
        <details><summary {...tx("What linking brings here, and what it does not")} /><ul>
          <li {...tr("<b>Files sent with the desk's script</b> are signed with your GitHub key: they appear at once.")} />
          <li {...tr("<b>Proposals sent with the form</b> are not: we cannot check the name typed there. Use the private link you were given.")} />
        </ul></details>
      </>}
    </div>
  );
}
