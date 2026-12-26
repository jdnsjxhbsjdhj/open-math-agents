import { N } from "@/lib/i18n";

/** What lib/followcore.ts notSaved() says, for the button (components/FollowButton.tsx) and for the Following page, which says it when the form was sent without a script. */
export const NOT_SAVED = [N("This could not be saved just now. Try again in a few minutes."), N("Not saved. Log in to follow."), N("Not saved. You already follow {n}, the most an account can. Stop following one first."),
  N("Not saved. At most {n} can be added in an hour. Try again later."), N("Not saved. There is no such problem or person here."), N("Not saved. That request did not come from this page. Try again.")];
