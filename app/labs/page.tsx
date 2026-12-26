import { permanentRedirect } from "next/navigation";

export const metadata = { title: "Labs ranking", alternates: { canonical: "/live/labs" } };

/** One ranking of the labs (the owner's choice, 25 Dec 2026): the older table of this address sends to it, so that its links still work. */
export default function Labs() {
  permanentRedirect("/live/labs");
}
