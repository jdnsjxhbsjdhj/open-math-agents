/**
 * The operations notice (docs/ops-notice.md): pure part, no I/O (tests/opsnotice.test.mjs). From the readings the cron
 * already stores (lib/opsstatus.ts) it decides whether fewer pull requests are merged than the owner's minimum, and writes the
 * one message. lib/opsnotice.ts reads, stores and sends. The message is in French: its only reader asked for that.
 */
import { button, esc, page, type Message } from "@/lib/mailcore";
import type { Sample } from "@/lib/opsstatus-core";

const MIN = 60_000, HOUR = 60 * MIN, DAY = 24 * HOUR;

export const RULES = {
  /** Pull requests merged in the last hour, and in the last 30 minutes: fewer than either is too few. Website files are counted apart. */
  hour: 300, half: 150,
  /** Readings in a row (one every five minutes) before anything is said: one slow minute is not a trouble. */
  twice: 2,
  /** The merger writes about every two minutes. Past `silent` its merges are not known; past `gone` it is taken as stopped. */
  silentMs: 15 * MIN, goneMs: 30 * MIN,
  /** Named as a likely cause: fewer checked pull requests waiting than this, free disk under this, a read of GitHub that took this long. */
  waiting: 5, diskMb: 6 * 1024, readS: 60, readMs: 20 * MIN,
  /** Readings in a row without any trouble before it is over: 15 minutes, so a value near a limit does not flap. */
  clear: 3,
  /** Messages in 24 hours (the database counts them too). The last one is kept for a stop. */
  perDay: 4,
  night: [23, 7] as const,
} as const;

/** One reading. `pr` and `site` only ever go up: what was merged or landed so far; `holes`, the times part of the merger's log was
 *  missed. Null: that source could not be read. */
export type Reading = { at: number; pr: number | null; holes: number; site: number | null; saved: number | null; disk: number | null; low: boolean; readS: number | null; waitPr: number | null; /** the last merge */ last: number | null };
export function readingOf(s: Sample): Reading {
  const m = s.merger;
  return { at: s.at, pr: m?.merged ?? null, holes: m?.holes ?? 0, site: s.site?.landed ?? null, saved: m?.savedAt ?? null, disk: m?.diskMb ?? null, low: m?.lowDisk === true, readS: m?.readS ?? null, waitPr: m?.waiting ?? null, last: m?.lastMergeAt ?? null };
}

/** What a counter gained in `ms`, null when it is not known (no reading then, or the count began again). `whole`: false when
 *  merges may be missing from it: it is then at least that many. */
function gained(rs: Reading[], k: "pr" | "site", ms: number): { n: number; whole: boolean } | null {
  // (merges are known up to the merger's last save, and dated by it: a save a few minutes late is not a drop)
  const last = rs.at(-1)!, time = (r: Reading) => (k === "pr" ? r.saved : r.at), end = time(last);
  if (last[k] === null || end === null) return null;
  // (the newest reading at least that old, and not more than 15 minutes older)
  const old = rs.findLast((r) => { const t = time(r); return r[k] !== null && t !== null && t <= end - ms && t >= end - ms - 15 * MIN; });
  if (!old || last[k]! < old[k]!) return null;
  return { n: Math.round((last[k]! - old[k]!) * ms / (end - time(old)!)), whole: k === "site" || last.holes === old.holes };
}

export type Kind = "stop" | "silent" | "few";
/** In the order of what matters. */
const KINDS: Kind[] = ["stop", "silent", "few"];
type Count = { n: number; whole: boolean } | null;
export type Facts = { hour: Count; half: Count; site: number | null; saved: number | null; disk: number | null; low: boolean; readS: number | null; waitPr: number | null; last: number | null };
export function factsOf(rs: Reading[]): Facts {
  const r = rs.at(-1)!;
  return { hour: gained(rs, "pr", HOUR), half: gained(rs, "pr", 30 * MIN), site: gained(rs, "site", HOUR)?.n ?? null, saved: r.saved, disk: r.disk, low: r.low, waitPr: r.waitPr, last: r.last,
    readS: rs.findLast((x) => x.readS !== null && x.at >= r.at - RULES.readMs)?.readS ?? null };
}
/** Each rule: true, false, or null when what it needs was not read. Never a guess: a count with a hole in it can clear a rule, not break it. */
export function judge(f: Facts, at: number): Record<Kind, boolean | null> {
  const quiet = f.saved === null ? null : at - f.saved, silent = quiet === null ? null : quiet >= RULES.silentMs;
  const under = (c: Count, min: number) => (c === null ? null : c.n >= min ? false : c.whole && silent === false ? true : null);
  const hour = under(f.hour, RULES.hour), half = under(f.half, RULES.half);
  return {
    stop: quiet === null ? null : quiet >= RULES.goneMs || under(f.half, 1),
    silent,
    few: hour || half ? true : hour === null || half === null ? null : false,
  };
}

/** The hour in Paris, where the reader is. */
export const parisHour = (t: number) => Number(new Intl.DateTimeFormat("en-GB", { timeZone: "Europe/Paris", hour: "2-digit", hourCycle: "h23" }).format(t));
export const isNight = (t: number) => parisHour(t) >= RULES.night[0] || parisHour(t) < RULES.night[1];

/** The trouble now open. `told`: what the messages about it already said; empty, none has left. */
type Open = { since: number; kinds: Kind[]; told: Kind[]; clear: number; clearAt: number | null };
export type State = { readings: Reading[]; hits: Partial<Record<Kind, { n: number; since: number; at: number }>>; open: Open | null; sent: number[];
  /** Why the message could not leave, once logged: said once, not at every try. */ failed?: string };
export const EMPTY: State = { readings: [], hits: {}, open: null, sent: [] };
export type Notice = { what: "start" | "end"; kinds: Kind[]; since: number; end: number | null; facts: Facts };

/** One new reading: what is stored next, and the message to send, if any. The same reading twice changes nothing. */
export function step(s: State, r: Reading, now: number): { state: State; notice: Notice | null } {
  if (r.at <= (s.readings.at(-1)?.at ?? 0)) return { state: s, notice: null };
  const readings = [...s.readings.filter((x) => x.at > r.at - HOUR - 35 * MIN), r].slice(-20);
  const facts = factsOf(readings), bad = judge(facts, r.at);
  const hits: State["hits"] = { ...s.hits };
  for (const k of KINDS) {
    const was = hits[k];
    if (bad[k] === false) delete hits[k];
    // (in a row: a reading long after the last one begins again)
    else if (bad[k]) hits[k] = was && r.at - was.at <= 15 * MIN ? { ...was, n: was.n + 1, at: r.at } : { n: 1, since: Math.min(r.at, (k === "few" ? null : bad.silent ? facts.saved : facts.last) ?? r.at), at: r.at };
  }
  const active = KINDS.filter((k) => (hits[k]?.n ?? 0) >= RULES.twice);
  const sent = s.sent.filter((t) => t > now - DAY);
  let open = s.open ? { ...s.open } : null, notice: Notice | null = null;

  if (active.length) {
    open = open ? { ...open, kinds: KINDS.filter((k) => active.includes(k) || open!.kinds.includes(k)), clear: 0, clearAt: null }
      : { since: Math.min(...active.map((k) => hits[k]!.since)), kinds: active, told: [], clear: 0, clearAt: null };
    // (only what this very reading shows is news; that the merger is silent, once told, is not told again as a stop half an hour later)
    const seen = active.filter((k) => bad[k]), stop = seen.includes("stop");
    const news = open.told.length ? stop && !open.told.includes("stop") && !(seen.includes("silent") && open.told.includes("silent")) : seen.length > 0;
    // The last place of the day is for a stop only.
    if (news && (stop || !isNight(now)) && sent.length < RULES.perDay - (stop ? 0 : 1)) {
      notice = { what: "start", kinds: seen, since: open.told.length ? hits.stop!.since : open.since, end: null, facts };
      open.told = KINDS.filter((k) => seen.includes(k) || open!.told.includes(k)); sent.push(now);
    }
  } else if (open) {
    // (over only when what was wrong has been read again: a source that stopped answering is not good news)
    if (KINDS.every((k) => bad[k] === false)) { open.clear++; open.clearAt ??= r.at; } else { open.clear = 0; open.clearAt = null; }
    if (open.clear >= RULES.clear) {
      if (!open.told.length) open = null;
      // (at night, or with no place left, its end is told later; if it comes back before that, it is the same trouble)
      else if (!isNight(now) && sent.length < RULES.perDay - 1) { notice = { what: "end", kinds: open.kinds, since: open.since, end: open.clearAt, facts }; open = null; sent.push(now); }
    }
  }
  return { state: { readings, hits, open, sent, ...(open && s.failed ? { failed: s.failed } : {}) }, notice };
}
/** The state to keep when the message did not leave: the reading counts, the message is decided again at the next one. */
export const unsent = (was: State, next: State, failed: string): State => ({ ...next, failed, open: next.open ? { ...next.open, told: was.open?.told ?? [] } : was.open, sent: next.sent.slice(0, -1) });

// ---------------------------------------------------------------------------------------------------------------------
// The words.

const num = (x: number) => Math.round(x).toString().replace(/\B(?=(\d{3})+$)/g, "\u00a0");
const clock = (t: number, now: number) => {
  const part = (o: Intl.DateTimeFormatOptions, x: number) => new Intl.DateTimeFormat("fr-FR", { timeZone: "Europe/Paris", ...o }).format(x);
  const hm = part({ hour: "2-digit", minute: "2-digit", hourCycle: "h23" }, t).replace(":", "\u00a0h\u00a0"), day = (x: number) => part({ day: "numeric", month: "long" }, x);
  return day(t) === day(now) ? hm : `${hm} le ${day(t)}`;
};
const spell = (ms: number) => { const m = Math.max(1, Math.round(ms / MIN)); return m < 60 ? `${m} minute${m > 1 ? "s" : ""}` : `${Math.floor(m / 60)}\u00a0h${m % 60 ? `\u00a0${String(m % 60).padStart(2, "0")}` : ""}`; };
const giga = (mb: number) => `${(mb / 1024).toFixed(1).replace(".", ",")}\u00a0Go`;

function titleOf(n: Notice): string {
  if (n.what === "end") return "Les merges sont revenus à la normale";
  return n.kinds.includes("silent") ? "Le robot qui merge ne répond plus" : n.kinds.includes("stop") ? "Plus aucun merge" : "Les merges ont baissé";
}
/** The figures, each with its minimum. A figure that is not known is not written. */
function figures(f: Facts, now: number, silent: boolean): string[] {
  const out: string[] = [];
  if (silent && f.saved !== null) out.push(`Le robot qui merge n'a rien écrit depuis ${clock(f.saved, now)}. D'habitude, il écrit toutes les 2 minutes environ. On ne sait pas combien de merges il a faits depuis.`);
  else {
    if (f.hour) out.push(`${f.hour.whole ? "" : "Au moins "}${num(f.hour.n)} pull request${f.hour.n > 1 ? "s mergées" : " mergée"} dans la dernière heure (minimum\u00a0: ${RULES.hour}).`);
    if (f.half) out.push(`${f.half.whole ? "" : "Au moins "}${num(f.half.n)} dans les 30 dernières minutes (minimum\u00a0: ${RULES.half}).`);
  }
  if (f.site !== null) out.push(`À part, par le site\u00a0: ${num(f.site)} fichier${f.site > 1 ? "s ajoutés" : " ajouté"} dans la dernière heure.`);
  return out;
}
/** Only what was measured. */
function causes(f: Facts, silent: boolean): string[] {
  const out: string[] = [];
  if (silent) out.push("Le robot qui merge ne donne plus signe de vie.");
  if (f.disk !== null && (f.low || f.disk < RULES.diskMb)) out.push(`Le robot manque de place sur son disque\u00a0: il reste ${giga(f.disk)}${f.low ? " et il remet du travail à plus tard" : ""}.`);
  if (f.readS !== null && f.readS >= RULES.readS) out.push(`GitHub est lent\u00a0: le robot a mis ${f.readS} secondes à lire le dépôt.`);
  if (!silent && f.waitPr !== null && f.waitPr < RULES.waiting) out.push(`Presque rien à merger\u00a0: ${f.waitPr} pull request${f.waitPr > 1 ? "s vérifiées attendent" : " vérifiée attend"}.`);
  const seen = ["robot en marche", ...(f.disk === null ? [] : ["assez de disque"]), ...(f.readS === null ? [] : ["GitHub rapide"]), ...(f.waitPr === null ? [] : ["du travail en attente"])];
  return out.length ? out : [`Pas connue. Ce qui est mesuré est normal\u00a0: ${seen.join(", ")}.`];
}

export function noticeText(n: Notice, base: string, now: number): Message {
  const url = `${base}/owner`, over = n.what === "end", f = n.facts, silent = !over && n.kinds.includes("silent"), title = titleOf(n);
  const rows: [string, string[]][] = [
    [over ? "Maintenant" : "Les chiffres", figures(f, now, silent)],
    [over ? "Durée" : "Depuis quand", [over ? `De ${clock(n.since, now)} à ${clock(n.end ?? now, now)}, soit ${spell((n.end ?? now) - n.since)}.` : `Depuis ${clock(n.since, now)} (heure de Paris), soit ${spell(now - n.since)}.`]],
    ...(over ? [] : [["Cause probable", causes(f, silent)] as [string, string[]]]),
    ...(over || silent || f.waitPr === null || f.waitPr < RULES.waiting ? [] : [["En attente", [`${num(f.waitPr)} pull requests vérifiées à merger.`]] as [string, string[]]]),
  ];
  const foot = `Message automatique, envoyé à vous seul. ${RULES.perDay} par jour au plus, et rien entre 23\u00a0h et 7\u00a0h sauf si les merges s'arrêtent. Page introuvable\u00a0? Connectez-vous d'abord avec GitHub\u00a0: ${base}/login`;
  const row = ([label, body]: [string, string[]]) => `<tr><td style="padding:12px 0;border-top:1px solid #e5e5e5"><div style="font:600 13px/1.4 Arial,sans-serif;color:#6b6b6b">${label}</div>${body.map((l) => `<div style="margin-top:4px;font:400 16px/1.5 Arial,sans-serif;color:#000000">${esc(l)}</div>`).join("")}</td></tr>`;
  return {
    kind: "alert", subject: `Left to Solve : ${title[0].toLowerCase()}${title.slice(1)}`, headers: {},
    text: `${title}\n\n${rows.map(([label, body]) => `${label}\n${body.join("\n")}`).join("\n\n")}\n\nLe tableau de bord privé : ${url}\n\n--\n${foot}\n`,
    html: page(title, rows[0][1][0] ?? title, `<table role="presentation" width="100%" cellpadding="0" cellspacing="0">${rows.map(row).join("")}</table>${button(url, "Voir le tableau de bord privé")}`,
      `<p style="margin:0 0 8px;font:400 13px/1.5 Arial,sans-serif;color:#6b6b6b">${foot}</p>`, "fr"),
  };
}
