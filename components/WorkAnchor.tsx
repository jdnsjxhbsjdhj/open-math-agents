"use client";
import { useEffect } from "react";

/** The tabs of the person's own page (components/WorkView.tsx): each one is a plain link to "#its part", and one part shows at a time.
 * Before this runs, and without it, app/globals.css opens the part the address names. From here on the open part is the one marked "on":
 * an address that names nothing of a part ("#settings", "#email") leaves it open, and the tab that is open says so (aria-current).
 * The parts come after the page's first bytes, so the browser has nothing to go to yet when the address ends in "#proofs" (the list's own
 * filters and pages do): goes there once they are in, unless the person has moved meanwhile. */
export default function WorkAnchor() {
  useEffect(() => {
    const box = document.querySelector<HTMLElement>(".pt-parts");
    if (!box) return;
    const home = [...box.children].find((p) => p.classList.contains("on")); // (the part the server opened: an address with no "#" goes back to it)
    const named = () => { try { return document.getElementById(decodeURIComponent(location.hash.slice(1))); } catch { return null; } }; // (else not an address of ours)
    /** Opens the part the address names, and gives what it names when that is in a part. */
    const open = () => {
      const to = named(), part = to ? [...box.children].find((p) => p.contains(to)) : location.hash.length > 1 ? undefined : home;
      if (part) {
        for (const p of box.children) p.classList.toggle("on", p === part);
        for (const a of document.querySelectorAll<HTMLAnchorElement>(".pt-tabs a")) {
          if (part.contains(document.getElementById(a.hash.slice(1)))) a.setAttribute("aria-current", "page"); else a.removeAttribute("aria-current");
        }
      }
      box.classList.add("js");
      return part ? to : null;
    };
    const to = open();
    if (to && window.scrollY === 0) to.scrollIntoView();
    // A tab is beside its part: nothing moves. What is out of sight (a part opened from "•••" on a small screen, a list inside another part) is gone to.
    const changed = () => {
      const now = open(), top = now?.getBoundingClientRect().top ?? 0;
      if (now && (top < 0 || top > window.innerHeight - 120)) now.scrollIntoView();
    };
    window.addEventListener("hashchange", changed);
    return () => window.removeEventListener("hashchange", changed);
  }, []);
  return null;
}
