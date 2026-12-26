/**
 * The owner's dashboard as one page of HTML, in French (docs/owner-dashboard.md). No script and nothing loaded from anywhere; every
 * name that comes from outside (addresses, sites, programs) goes through esc(). Pure: tests/ownerdash.test.mjs.
 */
import { MIN, SAMPLE_STALE_MS, landableNow, type Sample } from "@/lib/opsstatus-core";
import { DAY, HOUR, MERGES_AN_HOUR, PRICES, billOf, fullHours, gained, isRobot, lastDay, mergerSilent, type Key, type Line, type Merged, type Named, type Part, type Parts, type Point, type Why } from "@/lib/ownerfigures";

export type HourRow = { at: number; pr: number | null; site: number | null };
export type Dash = {
  now: number; sample: Sample | null; hours: HourRow[]; trail: Point[]; parts: Parts;
  /** The Worker secrets that are not there (or not of the right form). Any: Cloudflare is not asked. */ unset: string[];
  /** Dollars a month, from the private database. */ supabase?: number | null;
  /** LANDABLE_COUNT is "1": the queue also shows the files that can still land (lib/landable.ts), or "inconnu". */ landable?: boolean;
  /** The site's own database did not answer. */ dbDown?: boolean; /** Said on the page itself: made-up figures. */ demo?: boolean;
};

export const esc = (s: unknown) => String(s).replace(/[&<>"']/g, (c) => `&#${c.charCodeAt(0)};`);
const nf = (d: number) => new Intl.NumberFormat("fr-FR", { maximumFractionDigits: d });
/** (narrow no-break spaces: a figure is never cut at a line's end) */
export const int = (n: number) => nf(0).format(Math.round(n));
const short = (n: number) => (n >= 1e9 ? `${nf(1).format(n / 1e9)} milliards` : n >= 1e6 ? `${nf(1).format(n / 1e6)} M` : int(n));
const size = (b: number) => (b >= 1e9 ? `${nf(2).format(b / 1e9)} Go` : `${nf(0).format(b / 1e6)} Mo`);
export const usd = (n: number) => `${new Intl.NumberFormat("fr-FR", { minimumFractionDigits: 2, maximumFractionDigits: 2 }).format(n)} $`;
const pct = (a: number, b: number) => (b > 0 ? `${nf(1).format((100 * a) / b)} %` : "inconnu");
const clock = (t: number, o: Intl.DateTimeFormatOptions = { hour: "2-digit", minute: "2-digit" }) => new Intl.DateTimeFormat("fr-FR", { timeZone: "Europe/Paris", ...o }).format(t);
const dayName = (d: string) => clock(Date.parse(`${d}T12:00:00Z`), { day: "numeric", month: "short" });
const ago = (ms: number) => { const m = Math.max(0, Math.round(ms / MIN)); return m < 1 ? "à l'instant" : m < 90 ? `il y a ${m} min` : m < 2880 ? `il y a ${Math.round(m / 60)} h` : `il y a ${Math.round(m / 1440)} jours`; };
const unit = (l: Pick<Line, "unit">, n: number) => (l.unit === "bytes" ? size(n) : l.unit === "ms" ? `${nf(1).format(n / 3_600_000)} h` : short(n));

type Mark = "mesuré" | "estimé" | "inconnu";
const mark = (m: Mark) => `<span class="m ${m === "mesuré" ? "ok" : m === "estimé" ? "es" : "no"}">${m}</span>`;
export const WHY: Record<Why, string> = {
  right: "la clé Cloudflare n'a pas ce droit, ou n'est plus valable", id: "l'identifiant du compte ou de la zone n'est pas le bon",
  field: "Cloudflare n'a pas cette mesure", limit: "Cloudflare refuse : trop de questions ou période trop longue", silent: "Cloudflare n'a pas répondu", shape: "la réponse de Cloudflare n'a pas la forme prévue",
};
const NAME: Record<Key, string> = {
  days: "pages vues par jour", visits: "visites par jour", pages: "pages les plus vues", countries: "pays", referrers: "provenance des visites", agents: "robots", status: "erreurs", broken: "adresses en erreur",
  worker: "requêtes", cpu: "temps de calcul", d1: "lignes D1", d1size: "taille D1", kv: "usage KV", kvsize: "taille KV", r2: "usage R2", r2size: "taille R2", email: "emails",
};
const COUNTRY = new Intl.DisplayNames(["fr"], { type: "region" });
const country = (c: string) => { try { return /^[A-Z]{2}$/.test(c) && c !== "XX" && c !== "T1" ? COUNTRY.of(c) ?? c : c === "T1" ? "Tor" : "Pays inconnu"; } catch { return c; } };

const tile = (label: string, value: string, m: Mark, note = "", big = false) =>
  `<div class="t${big ? " big" : ""}"><span class="l">${label}</span><b>${value}</b>${mark(m)}${note ? `<span class="s">${note}</span>` : ""}</div>`;
/** A tile two columns wide, for the queue's five tiles (LAND_CSS): the open pull requests and this one, then the three others. */
const wide = (...a: Parameters<typeof tile>) => tile(...a).replace('<div class="t', '<div class="t w2');
/** `text`: the cells hold words, which may go on to the next line; otherwise a figure is never cut, and a wide table scrolls. */
const table = (head: string[], rows: string[][], text = false) => rows.length
  ? `<div class="w${text ? "" : " n"}"><table><thead><tr>${head.map((h) => `<th scope="col">${h}</th>`).join("")}</tr></thead><tbody>${rows.map((r) => `<tr>${r.map((c) => `<td>${c}</td>`).join("")}</tr>`).join("")}</tbody></table></div>` : `<p class="s">Rien sur cette période.</p>`;
const more = (body: string) => `<details><summary>Voir plus</summary>${body}</details>`;

/** The first round number at or above `max`, on a scale of 1, 2, 3, 5. */
export const top = (max: number) => { const p = 10 ** Math.floor(Math.log10(Math.max(1, max))); return [1, 2, 3, 5, 10].map((k) => k * p).find((x) => x >= max)!; };
const W = 720, H = 250, L = 66, R = 10, T = 16, B = 34;
/** One curve. A gap where nothing is known; each column says its figures when pointed at. `limit`: the dashed line, named in the title above. */
function curve(points: { label: string; n: number | null; tip: string }[], every: number, title: string, limit?: number): string {
  const max = top(Math.max(1, limit ?? 0, ...points.map((p) => p.n ?? 0)) * 1.02), step = (W - L - R) / Math.max(1, points.length - 1);
  const x = (i: number) => +(L + i * step).toFixed(1), y = (n: number) => +(T + (H - T - B) * (1 - n / max)).toFixed(1);
  let d = "", area = "", run: number[] = [];
  const close = () => { if (run.length) area += `M${x(run[0])} ${y(0)}${run.map((i) => `L${x(i)} ${y(points[i].n!)}`).join("")}L${x(run.at(-1)!)} ${y(0)}Z`; run = []; };
  points.forEach((p, i) => { if (p.n === null) return close(); d += `${run.length ? "L" : "M"}${x(i)} ${y(p.n)}`; run.push(i); });
  close();
  const end = points.findLastIndex((p) => p.n !== null);
  return `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="${esc(title)}">` +
    [0, max / 2, max].map((v) => `<line class="g" x1="${L}" x2="${W - R}" y1="${y(v)}" y2="${y(v)}"/><text x="${L - 7}" y="${y(v) + 4}" text-anchor="end">${v >= 10_000 ? short(v) : int(v)}</text>`).join("") +
    points.map((p, i) => ((points.length - 1 - i) % every === 0 ? `<text x="${x(i)}" y="${H - 6}" text-anchor="${i > points.length - 3 ? "end" : "middle"}">${p.label}</text>` : "")).join("") +
    (limit ? `<line class="lim" x1="${L}" x2="${W - R}" y1="${y(limit)}" y2="${y(limit)}"/>` : "") +
    `<path class="a" d="${area}"/><path class="c" d="${d}"/>` +
    (end >= 0 ? `<circle class="e" cx="${x(end)}" cy="${y(points[end].n!)}" r="4.5"/>` : "") +
    points.map((p, i) => `<rect class="h" x="${+(x(i) - step / 2).toFixed(1)}" y="${T}" width="${+step.toFixed(1)}" height="${H - T - B}"><title>${esc(p.tip)}</title></rect>`).join("") + `</svg>`;
}

function merges(d: Dash): string {
  const half = gained(d.trail, 30 * MIN, d.now), one = gained(d.trail, HOUR, d.now), sum = lastDay(d.hours, d.now), silent = mergerSilent(d.sample, d.now), full = fullHours(d.hours, d.now);
  const day = sum && silent ? { ...sum, least: true } : sum;
  const last = full.at(-1), hour = !silent && last && last.pr !== null && d.now - last.at < 3 * HOUR ? { at: last.at, pr: last.pr } : null;
  const pace = one ?? hour, good = pace ? pace.pr >= MERGES_AN_HOUR : null;
  // (under the minimum on a count that may have missed some: not known)
  const unsure = good === false && one?.least === true, state = good === null || unsure ? "no" : good ? "ok" : "bad";
  const word = good === null ? (silent ? "Le robot qui merge ne donne plus signe de vie : rythme inconnu" : "Rythme inconnu") : unsure ? "Peut-être en dessous du minimum" : good ? "Le minimum est atteint" : "En dessous du minimum";
  const files = (n: number | null) => (n === null ? "fichiers du site : inconnu" : `en plus, ${int(n)} fichiers du site`);
  const t = (label: string, g: Merged | null, min: number, none: string, big = false) =>
    tile(label, g ? `${g.least ? "au moins " : ""}${int(g.pr)}` : "inconnu", g ? (g.least ? "estimé" : "mesuré") : "inconnu", g ? `minimum ${int(min)}<br>${files(g.site)}` : none, big);
  const wait = silent ? "le robot qui merge n'écrit plus" : d.trail.length ? "les relevés sont trop récents ou interrompus" : "le premier chiffre vient une heure après la mise en route";
  const say = (n: number | null) => (n === null ? "inconnu" : int(n)), at = (t0: number) => clock(t0, { weekday: "short", hour: "2-digit", minute: "2-digit" });
  const pts = full.map((h) => ({ label: clock(h.at, { hour: "2-digit" }).replace(/\s/g, ""), n: h.pr, tip: `${at(h.at)} : ${say(h.pr)} pull requests mergées (minimum ${MERGES_AN_HOUR}), ${files(h.site)}` }));
  return `<section><h2>Pull requests mergées</h2><p class="st ${state}"><i aria-hidden="true">${state === "no" ? "?" : good ? "✓" : "!"}</i> ${word}${pace ? ` : ${int(pace.pr)} sur ${MERGES_AN_HOUR} ${one ? "dans la dernière heure" : `entre ${clock(hour!.at)} et ${clock(hour!.at + HOUR)}`}` : ""}</p>
<div class="g3">${t("Dernière heure", one, MERGES_AN_HOUR, wait, true)}${t("30 dernières minutes", half, MERGES_AN_HOUR / 2, wait)}${t("24 dernières heures pleines", day, MERGES_AN_HOUR * 24, "il manque des heures dans les relevés")}</div>
<h3>Par heure, 48 heures <span class="s">(en pointillé : le minimum, ${MERGES_AN_HOUR})</span></h3>${pts.some((p) => p.n !== null) ? curve(pts, 6, `Pull requests mergées par heure sur 48 heures, minimum ${MERGES_AN_HOUR}`, MERGES_AN_HOUR) : `<p class="s">Aucun relevé.</p>`}
${more(`<p class="s">Le minimum compte les pull requests, comme l'alerte par email. Les fichiers du site, envoyés sans pull request et arrivés sur main, sont à part. Quand le robot va très vite, son journal défile et quelques merges peuvent manquer au compte. Heures de Paris.</p>${table(["Heure", "Pull requests", "Fichiers du site"], full.slice(-24).reverse().map((h) => [at(h.at), say(h.pr), say(h.site)]))}`)}</section>`;
}

function queue(d: Dash): string {
  const s = d.sample, old = s && d.now - s.at > SAMPLE_STALE_MS;
  const t = (label: string, n: number | null | undefined, note = "") => tile(label, n === null || n === undefined ? "inconnu" : int(n), n === null || n === undefined ? "inconnu" : "mesuré", note);
  // (files that open pull requests carry and main does not have; "inconnu", never a guess, while the PR ledger is not known)
  const land = d.landable ? landableNow(s, d.now) : null;
  const files = !d.landable ? "" : wide("Fichiers de preuve qui peuvent encore arriver sur main", land ? int(land.proofs) : "inconnu", land ? "mesuré" : "inconnu",
    land ? `dans les pull requests ouvertes, absents de main ; compté à ${clock(land.through)}, avant toute vérification : c'est un maximum` : "le registre des pull requests n'est pas à jour, ou le relevé est ancien");
  return `<section><h2>File d'attente</h2>${old ? `<p class="st bad"><i aria-hidden="true">!</i> Le relevé s'est arrêté ${ago(d.now - s.at)} : ces chiffres sont anciens.</p>` : ""}
<div class="${d.landable ? "gq" : "g4"}">${t("Pull requests ouvertes", s?.checks?.open)}${files}${t("Vérifiées, à merger", s?.merger?.waiting)}${t("Fichiers du site en attente", s?.site?.waiting)}${t("Vérifications en cours", s?.checks?.running, s?.checks?.queued == null ? "" : `${int(s.checks.queued)} attendent`)}</div>
${s ? `<p class="s">Relevé ${ago(d.now - s.at)}. Détail : <a href="/live/status">état des robots</a>, <a href="/live/queue">file d'attente</a>.</p>` : `<p class="s">Aucun relevé.</p>`}</section>`;
}

const part = <K extends Key>(d: Dash, k: K) => d.parts[k] as Part<K> | undefined;
const why = (d: Dash, k: Key) => (d.unset.length ? "Cloudflare n'est pas branché" : part(d, k)?.why ? WHY[part(d, k)!.why!] : "pas encore lu");
function visits(d: Dash): string {
  const days = part(d, "days")?.v, vs = part(d, "visits")?.v, st = part(d, "status")?.v, ag = part(d, "agents")?.v;
  const today = new Date(d.now).toISOString().slice(0, 10), before = new Date(d.now - DAY).toISOString().slice(0, 10);
  const of = (x: string) => days?.find((r) => r.day === x), v = (x: string) => vs?.find((r) => r.name === x)?.n;
  const y = of(before), n = of(today), vy = v(before), vn = v(today);
  const list = (k: "pages" | "countries" | "referrers" | "broken", title: string, head: string, col: string, name: (s: string) => string, max: number, from = 0) => {
    const l = part(d, k)?.v as Named[] | undefined;
    return `<div><h3>${title}</h3>${l ? table([head, col], l.slice(from, max).map((r) => [esc(name(r.name)), int(r.n)])) : `<p class="s">${mark("inconnu")} ${why(d, k)}</p>`}</div>`;
  };
  const bare = (s: string) => s || "Accès direct, ou site non dit";
  return `<section><h2>Visites</h2>
<div class="g4">${tile("Visites hier", vy === undefined ? "inconnu" : int(vy), vy === undefined ? "inconnu" : "estimé", vy === undefined ? why(d, "visits") : `aujourd'hui : ${vn === undefined ? "inconnu" : int(vn)}`)}
${tile("Pages vues hier", y ? int(y.views) : "inconnu", y ? "mesuré" : "inconnu", y ? `aujourd'hui : ${n ? int(n.views) : "inconnu"}` : why(d, "days"))}
${tile("Part de robots", ag && ag.all ? pct(ag.bots, ag.all) : "inconnu", ag && ag.all ? "estimé" : "inconnu", ag ? "au moins, des pages vues en 24 h" : why(d, "agents"))}
${tile("Erreurs du site (5xx)", st && st.all ? int(st.e5) : "inconnu", st && st.all ? "estimé" : "inconnu", st ? `${pct(st.e5, st.all)} des requêtes en 24 h` : why(d, "status"))}</div>
${days?.length ? `<h3>Pages vues par jour, 30 jours</h3>${curve(days.filter((r) => r.day < today).map((r) => ({ label: dayName(r.day), n: r.views, tip: `${dayName(r.day)} : ${int(r.views)} pages vues, ${v(r.day) === undefined ? "visites inconnues" : `${int(v(r.day)!)} visites`}, ${int(r.requests)} requêtes` })), 7, "Pages vues par jour sur 30 jours")}` : ""}
<div class="g3 l">${list("pages", "Pages les plus vues, 24 h", "Page", "Vues", (s) => s, 5)}${list("countries", "Pays, 24 h", "Pays", "Visites", country, 5)}${list("referrers", "D'où viennent les visites, 24 h", "Site", "Visites", bare, 5)}</div>
${more(`<ul class="s"><li>Ces chiffres sont ceux que Cloudflare compte déjà pour faire marcher le site. Aucun cookie, aucun traceur, personne n'est suivi.</li>
<li>Une visite est une page ouverte en venant d'un autre site, ou directement. Les robots y sont compris. Cloudflare calcule les chiffres « estimé » sur un échantillon.</li>
<li>Un robot qui se fait passer pour un navigateur est compté comme une personne : la vraie part de robots est donc plus grande.${ag?.cut ? " Seuls les 500 programmes les plus fréquents sont lus." : ""}</li><li>Les jours sont ceux de l'heure universelle : ils commencent à 1 h ou 2 h à Paris.</li></ul>
<div class="g3 l">${list("pages", "Pages suivantes", "Page", "Vues", (s) => s, 20, 5)}${list("countries", "Pays suivants", "Pays", "Visites", country, 20, 5)}${list("referrers", "Sites suivants", "Site", "Visites", bare, 20, 5)}</div>
<div class="g3 l">${list("broken", "Adresses en erreur 5xx, 24 h", "Erreur et adresse", "Fois", (s) => s, 10)}<div><h3>Robots les plus fréquents, 24 h</h3>${ag ? table(["Programme", "Vues"], ag.top.filter((r) => isRobot(r.name)).map((r) => [esc(r.name || "Sans nom"), int(r.n)])) : `<p class="s">${mark("inconnu")} ${why(d, "agents")}</p>`}</div></div>
${days?.length ? `<h3>Jour par jour</h3>${table(["Jour", "Visites", "Pages vues", "Adresses différentes", "Requêtes"], days.slice().reverse().map((r) => [dayName(r.day) + (r.day === today ? " (en cours)" : ""), v(r.day) === undefined ? "inconnu" : int(v(r.day)!), int(r.views), int(r.addresses), int(r.requests)]))}<p class="s">Une adresse est une connexion à Internet, pas une personne ; les agents et les robots y sont.</p>` : ""}`)}</section>`;
}

function costs(d: Dash): string {
  const b = billOf(d.parts, d.now, d.supabase ?? null), month = clock(d.now, { month: "long", year: "numeric", timeZone: "UTC" }); // (the month that is counted)
  const cf = b.lines.filter((l) => l.month !== null).reduce((a, l) => a + l.month!, 0), cfNow = b.lines.filter((l) => l.now !== null).reduce((a, l) => a + l.now!, 0);
  const some = b.lines.some((l) => l.used !== null), early = some && b.month === null, gap = b.missing.length;
  const price = (l: Line) => (l.used === null ? `inconnu` : usd(l.month ?? l.now!));
  return `<section><h2>Coûts de ${esc(month)}</h2>
<div class="g3">${tile("Total estimé à la fin du mois", `au moins ${usd(b.month ?? b.now)}`, "estimé", early ? "trop tôt pour prévoir la fin du mois : ce qui est déjà dû" : "les parts inconnues ne sont pas comptées", true)}
${tile("Cloudflare", some ? `${gap ? "au moins " : ""}${usd(b.plan + (early ? cfNow : cf))}` : `au moins ${usd(b.plan)}`, "estimé", some ? `abonnement ${usd(b.plan)}, puis l'usage${gap ? ` ; ${gap} mesure${gap > 1 ? "s" : ""} inconnue${gap > 1 ? "s" : ""}` : ""}` : "l'abonnement seul : l'usage est inconnu")}
${b.supabase === null ? tile("Supabase", "inconnu", "inconnu", "montant à noter une fois") : tile("Supabase", usd(b.supabase), "estimé", "montant noté à la main, sans les dépassements")}</div>
${table(["Poste", "Ce mois-ci", ""], [
    ["GitHub Actions", "0,00 $ : gratuit pour un dépôt public", mark("estimé")],
    ["Emails", (() => { const e = b.lines.at(-1)!; return e.used === null ? "inconnu" : `${int(e.used)} envoyés, ${usd(e.month ?? e.now!)}`; })(), mark(b.lines.at(-1)!.used === null ? "inconnu" : "estimé")],
    ["Supabase : données envoyées, taille de la base", `à lire dans Supabase : Organization, Usage`, mark("inconnu")],
    ["Hetzner, Hugging Face, nom de domaine", "à lire sur leurs factures", mark("inconnu")],
  ], true)}
${more(`${table(["Cloudflare", "Utilisé ce mois-ci", "Prévu en fin de mois", "Compris dans l'abonnement", "Coût prévu"], b.lines.map((l) => [l.name, l.used === null ? `inconnu` : unit(l, l.used), l.end === null ? "inconnu" : unit(l, l.end), unit(l, l.free), price(l)]))}
<ul class="s"><li>« Utilisé » est mesuré par Cloudflare, pour tout le compte. « Prévu » suppose le même rythme jusqu'à la fin du mois. Le coût est notre calcul avec les prix publics lus le 25 décembre 2026, hors taxes ; seule la facture fait foi.</li>
<li>La facture de Cloudflare peut aller d'une autre date à une autre : ici on compte du 1er à la fin du mois (heure universelle).</li>
<li>Supabase : un montant fixe, noté à la main, pas lu sur une facture.</li>
<li>Pas comptés, car inconnus : les journaux de Cloudflare et de Supabase, et les données envoyées par Supabase au-delà de 250 Go (0,09 $ par Go).</li></ul>`)}</section>`;
}

function sources(d: Dash): string {
  if (d.unset.length) return `<p class="call"><b>Cloudflare n'est pas branché.</b> Les visites et l'usage restent « inconnu » tant qu'il manque : ${d.unset.map((s) => `<code>${esc(s)}</code>`).join(", ")}.</p>`;
  const bad = (Object.keys(d.parts) as Key[]).filter((k) => d.parts[k]?.why);
  if (!bad.length) return "";
  const by = [...new Set(bad.map((k) => d.parts[k]!.why!))], kept = bad.some((k) => d.parts[k]?.v !== undefined);
  return `<p class="call"><b>${bad.length} mesure${bad.length > 1 ? "s" : ""} de Cloudflare n'${bad.length > 1 ? "ont" : "a"} pas pu être lue${bad.length > 1 ? "s" : ""}</b>${bad.length < 5 ? ` (${bad.map((k) => NAME[k]).join(", ")})` : ""} : ${by.map((w) => WHY[w]).join(" ; ")}.${kept ? " Les dernières valeurs lues sont gardées." : ""}</p>`;
}

const CSS = `:root{color-scheme:light dark;--bg:#fff;--b2:#f5f5f5;--ln:#e5e5e5;--tx:#000;--mu:#333;--fa:#6b6b6b;--ac:#1452b8;--ok:#1a7f37;--bad:#d1242f;--wa:#8a4b08;--wt:#fff6e8;--wl:#f0d2a8}
@media(prefers-color-scheme:dark){:root{--bg:#121212;--b2:#1e1e1e;--ln:#2f2f2f;--tx:#ededed;--mu:#c4c4c4;--fa:#9c9c9c;--ac:#5b8fe8;--ok:#4ac26b;--bad:#ff7b72;--wa:#f0b866;--wt:#2b2111;--wl:#5c4317}}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--tx);font:16px/1.5 system-ui,-apple-system,"Segoe UI",sans-serif}
main{max-width:1060px;margin:0 auto;padding:28px 20px 60px}h1{font-size:1.7rem;margin:0}h2{font-size:1.3rem;margin:0 0 12px}h3{font-size:.95rem;margin:22px 0 8px}
header{display:flex;flex-wrap:wrap;gap:4px 18px;align-items:baseline;justify-content:space-between;margin-bottom:22px}a{color:var(--ac)}
section{border-top:1px solid var(--ln);padding:26px 0}.s{color:var(--fa);font-size:.85rem}ul.s{padding-left:18px}.call{border:1px solid var(--wl);background:var(--wt);color:var(--wa);border-radius:12px;padding:12px 16px;margin:0 0 22px;overflow-wrap:anywhere}
.g3,.g4{display:grid;gap:12px;grid-template-columns:repeat(3,minmax(0,1fr))}.g4{grid-template-columns:repeat(4,minmax(0,1fr))}.g3.l{gap:0 26px}
.t{border:1px solid var(--ln);border-radius:14px;padding:14px 16px;display:flex;flex-direction:column;align-items:flex-start;gap:4px}.t .l{color:var(--mu);font-size:.88rem}.t b{font-size:1.55rem;line-height:1.2;font-weight:650}.t.big b{font-size:2.1rem}
.m{font-size:.74rem;border-radius:999px;padding:1px 9px;border:1px solid var(--ln);color:var(--mu);white-space:nowrap}.m.ok{border-color:var(--ok)}.m.es{border-style:dashed;border-color:var(--fa)}.m.no{background:var(--b2);color:var(--fa)}
.st{font-weight:650;margin:0 0 14px}.st i{display:inline-block;width:22px;height:22px;line-height:22px;text-align:center;border-radius:50%;font-style:normal;color:var(--bg);background:var(--fa);margin-right:4px}.st.ok i{background:var(--ok)}.st.bad i{background:var(--bad)}
svg{display:block;width:100%;height:auto}svg text{font-size:11px;fill:var(--fa)}.g{stroke:var(--ln)}.c{fill:none;stroke:var(--ac);stroke-width:2;stroke-linejoin:round;stroke-linecap:round}.a{fill:var(--ac);fill-opacity:.1}.e{fill:var(--ac);stroke:var(--bg);stroke-width:2}.lim{stroke:var(--mu);stroke-width:1.5;stroke-dasharray:6 4}.h{fill:transparent}.h:hover{fill:var(--tx);fill-opacity:.07}
.w{overflow-x:auto;margin-top:12px}.n td:not(:first-child),.n th:not(:first-child){white-space:nowrap}.n td:first-child{min-width:110px}table{border-collapse:collapse;width:100%;font-size:.88rem;font-variant-numeric:tabular-nums}th,td{text-align:left;padding:7px 12px 7px 0;border-bottom:1px solid var(--ln);vertical-align:top;overflow-wrap:anywhere}th{color:var(--fa);font-weight:500;overflow-wrap:normal}
.l td:last-child,.l th:last-child{text-align:right;padding-right:0;white-space:nowrap}details{margin-top:18px}summary{cursor:pointer;color:var(--ac);font-weight:600;padding:8px 0}
.demo{position:sticky;top:0;background:#8a4b08;color:#fff;text-align:center;font-weight:650;padding:7px 12px}code{overflow-wrap:anywhere}
@media(max-width:760px){.g3{grid-template-columns:minmax(0,1fr)}.g4{grid-template-columns:repeat(2,minmax(0,1fr))}main{padding:20px 16px 40px}.t{padding:12px}svg text{font-size:18px}}`;

/** Only with LANDABLE_COUNT on: five tiles in the queue. Three columns, the new tile two wide; on a phone two columns, the wide tile on its own row. */
const LAND_CSS = `.gq{display:grid;gap:12px;grid-template-columns:repeat(3,minmax(0,1fr))}.gq .w2{grid-column:span 2}@media(max-width:760px){.gq{grid-template-columns:repeat(2,minmax(0,1fr));grid-auto-flow:dense}}`;

export function pageHtml(d: Dash, nonce: string): string {
  const asked = Math.max(0, ...Object.values(d.parts).map((p) => p?.at ?? 0));
  return `<!doctype html><html lang="fr"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><meta name="robots" content="noindex,nofollow"><title>Tableau de bord</title><style nonce="${nonce}">${CSS}${d.landable ? LAND_CSS : ""}</style></head><body>${d.demo ? `<div class="demo">Données d'exemple : aucun de ces chiffres n'est réel</div>` : ""}<main>
<header><h1>Tableau de bord</h1><span class="s">Page privée, faite à ${clock(d.now)}. ${asked ? `Cloudflare lu ${ago(d.now - asked)}. ` : ""}<a href="/owner">Actualiser</a></span></header>
${d.dbDown ? `<p class="call"><b>La base du site ne répond pas.</b> Les merges et la file sont inconnus pour le moment.</p>` : ""}${sources(d)}${merges(d)}${queue(d)}${visits(d)}${costs(d)}
<p class="s">Mesuré : lu à la source. Estimé : calculé, ou compté sur un échantillon. Inconnu : aucune source ne le dit. <a href="/account">Mon compte</a> (pour se déconnecter).</p></main></body></html>`;
}
