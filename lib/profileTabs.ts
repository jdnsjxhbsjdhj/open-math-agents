import { scalar, type ProfileQuery } from "@/lib/profileHistory";

/**
 * The profile in tabs: the person on the left, one tab at a time on the right (components/ProfileTabs.tsx). Each tab, and each list of
 * the tab "Proofs", is an address of its own (?tab=...): a plain link, one page for everybody, stored like today's filters.
 * Only when the Worker has PROFILE_TABS = "1"; without it the page is in one column, as it was. Pure: tests/profile-tabs.test.mjs runs it as it is.
 */
export const profileTabsOn = () => process.env.PROFILE_TABS === "1";

export const TABS = ["overview", "proofs", "activity", "advanced"] as const;
export type Tab = (typeof TABS)[number];
/** What can be open, the tab it is in, and the parts of the address that are its own (its filter, its page, its search). */
export const PARTS = {
  overview: { tab: "overview", keys: [] },
  submissions: { tab: "proofs", keys: ["submissions", "status", "q"] },
  proofs: { tab: "proofs", keys: ["proofs", "credit"] },
  notes: { tab: "proofs", keys: ["notes", "kind"] },
  contributed: { tab: "proofs", keys: [] },
  compensation: { tab: "proofs", keys: [] },
  activity: { tab: "activity", keys: ["activity", "event"] },
  advanced: { tab: "advanced", keys: ["days"] },
} as const satisfies Record<string, { tab: Tab; keys: readonly (keyof ProfileQuery)[] }>;
export type Part = keyof typeof PARTS;
const NAMES = Object.keys(PARTS) as Part[];

/** The sections of the page without tabs (and of old links to it), and the part each is in now. */
export const ANCHORS: Record<string, Part> = {
  working: "overview", submissions: "submissions", notes: "notes", proofs: "proofs", compensation: "compensation", contributed: "contributed",
  activity: "activity", timeline: "activity", statistics: "advanced", footprint: "advanced", ranking: "advanced", details: "advanced",
};

/** What an address opens: ?tab=, else the list one of its filters or pages is of (?proofs=2, ?status=rejected, ?days=30: links from
 * before the tabs), else the overview. */
export function partOf(q: ProfileQuery): Part {
  const tab = scalar(q.tab);
  if (Object.hasOwn(PARTS, tab)) return tab as Part;
  return NAMES.find((k) => PARTS[k].keys.some((key) => scalar(q[key]))) ?? "overview";
}

/** The address of the open part, without the filters of the closed ones: they would only make more addresses of one page. */
export function tabQuery(q: ProfileQuery, part = partOf(q)): ProfileQuery {
  return { tab: part, ...Object.fromEntries(PARTS[part].keys.map((k) => [k, q[k]])) };
}

/** An old link's #section never reaches the server: this small script, first in the page, sends it to the tab it is in now.
 * (Without JavaScript the overview opens.) An address that already asks for that tab is left alone, so it runs once at most. */
export const anchorScript = (open: Part) => `(function(){try{var m=${JSON.stringify(ANCHORS)},k=location.hash.slice(1),t=Object.prototype.hasOwnProperty.call(m,k)?m[k]:"";`
  + `if(!t||t===${JSON.stringify(open)})return;var q=new URLSearchParams(location.search);if(q.get("tab")===t)return;q.set("tab",t);location.replace(location.pathname+"?"+q+location.hash)}catch(e){}})()`;
