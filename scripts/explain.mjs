// What the author of a proof wrote about it, taken from the merged Lean file itself, for the block "In plain words" of a problem's
// page (components/PlainWords.tsx). Nothing is written, summed up or translated here: the text is the author's, less the lines that
// tools/oma.sh put at the top of the file, licence notices, email addresses and paths of the author's machine, and less what
// scripts/explain_screen.mjs does not let through (nobody reads these texts before they are shown).
//
// Run on its own (the deploy, only with NEXT_PUBLIC_EXPLAIN=1), it reads proofs/ and reductions/ and writes public/explain/<shard>.json:
// {"v": 1, "e": {"<id>": entry}}. A page reads one shard through the ASSETS binding (lib/explain.ts): no database, no GitHub,
// nothing in the Worker's memory. Every file read has an entry, with or without a text, so a page can tell "the author wrote
// nothing" from "not read yet".
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { SHARDS, shardOf } from "../lib/explaincore.ts";
import { screen } from "./explain_screen.mjs";

export const TEXT_MAX = 1400, NOTE_MAX = 220, NOTES_MAX = 5, STATEMENT_MAX = 500;
// How much of one comment is looked at: far more than is shown, and a comment made to be slow to read costs a moment, not the deploy.
const READ_MAX = 8000;

const DECL = /^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|local|scoped|unsafe|nonrec)\s+)*(theorem|lemma|def|abbrev|instance|structure|inductive|class|notation|macro|syntax|elab|example|infix[lr]?|prefix|postfix|opaque|axiom)\b/;

/** The file as a list of {k, t, at}: "mod" for /-! -/, "doc" for /-- -/, "block" for /- -/, "line" for a run of -- lines, "code" for a
 * line of Lean. Comments nest, as in Lean; "--" and "/-" inside a string are not comments. */
export function pieces(src) {
  const out = [], next = /\/-|--|"/g;
  let i = 0, code = [];
  // One more comment or string at most between two pieces of Lean: the text is walked once.
  const flush = () => { for (const l of code.join("").split("\n")) if (l.trim()) out.push({ k: "code", t: l }); code = []; };
  while (i < src.length) {
    next.lastIndex = i;
    const m = next.exec(src), at = m ? m.index : src.length;
    if (at > i) code.push(src.slice(i, at));
    if (!m) break;
    i = at;
    if (m[0] === "/-") {
      const kind = src[i + 2] === "!" ? "mod" : src[i + 2] === "-" && src[i + 3] !== "/" ? "doc" : "block", edge = /\/-|-\//g;
      let depth = 1, j = i + 2;
      while (depth) {
        edge.lastIndex = j;
        const e = edge.exec(src);
        if (!e) { j = src.length; break; }
        depth += e[0] === "/-" ? 1 : -1; j = e.index + 2;
      }
      flush();
      out.push({ k: kind, t: src.slice(i + (kind === "block" ? 2 : 3), depth ? j : j - 2) });
      i = j;
    } else if (m[0] === "--") {
      let j = src.indexOf("\n", i); if (j < 0) j = src.length;
      if (!src.slice(src.lastIndexOf("\n", i - 1) + 1, i).trim()) {   // (a comment after Lean on its line is about that line: dropped)
        const before = code.join(""), last = out[out.length - 1], t = src.slice(i + 2, j).replace(/^ /, "");
        flush();
        if (last?.k === "line" && !before.trim() && before.split("\n").length <= 2) last.t += "\n" + t; else out.push({ k: "line", t });
      }
      i = j;
    } else if (src[i - 1] === "'" && src[i + 1] === "'") {   // (the character '"')
      code.push('"'); i++;
    } else {
      const str = /(?:[^"\\]|\\[^])*"?/y;
      str.lastIndex = i + 1; str.exec(src);
      code.push(src.slice(i, str.lastIndex).replace(/\n/g, " ")); i = Math.max(str.lastIndex, i + 1);
    }
  }
  flush();
  return out;
}

const words = (s) => (s.match(/\p{L}{3,}/gu) ?? []).length;
/** The lines written by the site's own skeletons (lib/catalog.ts skeleton, lib/steps.ts stepSkeleton), not by the author. */
const OURS = [
  /^Upstream: .*$/gm, /^(?:Reduction|Step) [^\s:]+(?: of .*|: hypothesis H\d+ of reduction .*)?$/gm, /^Problem: .*(?=\n(?:Upstream|Credit)|\s*$)/gm,
  /^H\d+ := .*$/gm, /^Prove EXACTLY this target\..*$/gm, /^Give the value explicitly as OMA\.answer[^\n]*(?:\n(?:no choice|replaced by)[^\n]*)*/gm,
  /^(?:-- *)?Credit: @\S+?(?= |\.? *$|\. )(?: \(the owner of the agent is credited as the solver\))?\.?/gm, /^uses note #\d+.*$/gim,
  /^State H1.*$/gm, /^#* *Proof of `[^`]*`\.?$/gm, /^(?:Agent|Model|Lease): .*$/gm, /^READY step .*$/gm,
];
// Licence notices and what names a machine or an address: left out of the page, still in the file.
const LICENCE = /copyright|spdx-|apache licen[cs]e|apache-2\.0|licen[cs]ed under|released under|all rights reserved|^authors?:/i;

const LICENCE_TEXT = /you may not use this file except|without warranties|without warranty|terms and conditions for use|permission is hereby granted|redistribution and use in source/i;

/** An author's comment as a text for the page, "" when nothing of it is the author's. */
export function clean(raw) {
  if (raw.length > READ_MAX) raw = raw.slice(0, READ_MAX);
  if (LICENCE_TEXT.test(raw)) return "";
  let s = raw.replace(/\r/g, "").replace(/[\u0000-\u0008\u000b-\u001f\u007f\u200b\u200e\u200f\u202a-\u202e\u2060-\u2069\ufeff]/g, "");
  s = s.split("\n").map((l) => l.replace(/\s+$/, "")).join("\n").replace(/^\n+|\s+$/g, "");
  const indent = Math.min(...s.split("\n").slice(1).filter((l) => l.trim()).map((l) => /^ */.exec(l)[0].length), 99);
  if (indent && indent < 99) s = s.split("\n").map((l, i) => (i ? l.slice(indent) : l.trimStart())).join("\n");
  s = s.replace(/^[-=*_#]{4,}$/gm, "").replace(/^\s+/, "");
  const mine = s;
  for (const re of OURS) s = s.replace(re, "");
  // (one of those lines went on with the author's words: what is left of its sentence says nothing)
  if (s !== mine && /^\s*[a-z]{2,}/.test(s)) s = s.replace(/^[^]*?[.!?](?=\s|$)|^[^]*?(?=\n\n)|^[^]*$/, "");
  s = s.split(/\n{2,}/).map((p) => (LICENCE.test(p) ? p.split("\n").filter((l) => !LICENCE.test(l)).join("\n").split(/(?<=[.;])\s+/).filter((x) => !LICENCE.test(x)).join(" ") : p)).join("\n\n");
  s = s.replace(/^(\s*)\* +(?=\S)/gm, "$1- ").replace(/^#{1,6} +(.*)$/gm, (_, h) => `**${h.replace(/\*\*/g, "").trim()}**\n`)
    .replace(/\[([^\]\n]+)\]\(https?:\/\/[^)\s]+\)/g, "$1")
    .replace(/[\w.+-]+@[\w-]+(?:\.[\w-]+)*\.[a-z]{2,}\b/gi, "[…]").replace(/(?:\/(?:home|Users|root|tmp|private|mnt)\/|[A-Z]:\\)[^\s`)]+/g, "[…]")
    .replace(/[ \t]+$/gm, "").replace(/\n{3,}/g, "\n\n").trim();
  return s;
}

/** At most max characters, cut between paragraphs or sentences when there is one far enough, and never inside `code` or $math$. */
export function cut(s, max) {
  if (s.length <= max) return { t: s, more: false };
  const head = s.slice(0, max);
  const at = Math.max(head.lastIndexOf("\n\n"), ...[...head.matchAll(/[.;:!?](?=\s)/g)].map((m) => m.index + 1));
  let t = at > max * 0.5 ? head.slice(0, at) : head.replace(/\s+\S*$/, "");
  for (const mark of ["`", "$"]) if ((t.split(mark).length - 1) % 2) t = t.slice(0, t.lastIndexOf(mark));
  if ((t.split("**").length - 1) % 2) t = t.slice(0, t.lastIndexOf("**"));
  return { t: t.trimEnd().replace(/[,:;]$/, "") + " …", more: true };
}

/** Sentences that name where a file comes from, its source or its sections, and say nothing of how the proof goes. */
const ORIGIN = /\b(?:ported|adapted|taken|copied|cop(?:y|ies) of|reused?|borrowed|vendored|provenance|credits?|thanks|based on|builds? on|due to|merged (?:proof|reduction)|(?:original|shorter|previous) (?:proof|shortening)|shortening|uses @|commit [0-9a-f]{6}|PR #?\d|already prove[sd])\b|^(?:source|see|proof (?:of|for))\b|^https?:/i;
const TITLE = /^\*\*(?:section|part|proof (?:of|for))\b.*\*\*$/gim;
const onlyOrigin = (s) => words(s.replace(TITLE, "").split(/(?<=[.!?])\s+(?![a-z])|\n{2,}/).filter((x) => !ORIGIN.test(x.trim())).join(" ")) < 4;

/** What a merged proof's file says of itself. t: the author's text (cut: x); n: when there is none at the top, the author's notes on
 * the intermediate results, in the order of the file; o: it only names where the proof comes from. l, r, u: lines, intermediate results, and
 * which ways of arguing the Lean code calls by name (i induction, c contradiction, d computation). */
export function explainProof(src) {
  const all = pieces(src), first = all.findIndex((p) => p.k === "code" && DECL.test(p.t));
  const head = first < 0 ? all : all.slice(0, first);
  const code = all.filter((p) => p.k === "code").map((p) => p.t.replace(/"(?:[^"\\]|\\.)*"/g, '""')).join("\n");
  const main = all.findIndex((p) => p.k === "code" && /\b(?:theorem|lemma)\s+(?:_root_\.)?OMA\.(?:solution|disproof)\b/.test(p.t));
  const good = (s) => words(s) >= 6 && s;
  // The comment right above the first declaration is about that declaration, unless it is the result itself.
  let top = [...head.filter((p) => p.k === "mod"), ...head.filter((p) => p.k === "line" || p.k === "block")].map((p) => clean(p.t)).filter((s) => words(s) >= 3).join("\n\n");
  if (!good(top) && main > 0 && all[main - 1].k !== "code") top = clean(all[main - 1].t);
  const out = {
    l: src.replace(/\n+$/, "").split("\n").length,
    r: Math.max(0, (code.match(/^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|nonrec|local)\s+)*(?:theorem|lemma)\s/gm) ?? []).length - 1),
    u: [/\binduction'?(?![\w.])|\binduction_on\b|\bstrong_induction_on\b|\ble_induction\b/.test(code) && "i", /\bby_contra!?(?![\w])/.test(code) && "c", /\b(?:decide|interval_cases|bv_decide)\b/.test(code) && "d"].filter(Boolean).join(""),
  };
  let left = false;   // (something was not let through)
  if (good(top)) {
    const w = screen(top.slice(0, READ_MAX)), c = cut(w.t, TEXT_MAX);
    left = w.out;
    if (good(w.t)) {
      out.t = c.t; if (c.more || w.out) out.x = 1;
      if (onlyOrigin(w.t)) out.o = 1;
    }
  }
  if (!out.t || out.o) {
    const notes = [];
    for (const [i, p] of all.entries()) {
      if (i < first - 1 || !(p.k === "doc" || p.k === "mod")) continue;
      const s = clean(p.t).replace(/\*\*/g, "").replace(/\s+/g, " ");
      if (words(s) < 4) continue;
      const w = screen(s);
      left ||= w.out;
      if (w.t) notes.push(cut(w.t, NOTE_MAX).t);
    }
    if (notes.length) { out.n = notes.slice(0, NOTES_MAX); if (notes.length > NOTES_MAX) out.m = notes.length; }
  }
  if (left && !out.t && !out.n) out.z = 1;   // the page says that there is a text, in the file
  return out;
}

/** What the author of a reduction wrote: at the top of the file (t, x), and above each hypothesis (h: {"1": "…"}). */
export function explainReduction(src) {
  const all = pieces(src), first = all.findIndex((p) => p.k === "code" && DECL.test(p.t));
  const h = {};
  all.forEach((p, i) => {
    const k = p.k === "code" && /^\s*(?:@\[[^\]]*\]\s*)*(?:noncomputable\s+)?(?:def|abbrev)\s+H(\d)\b/.exec(p.t)?.[1], over = all[i - 1];
    if (!k || h[k] || !over || over.k === "code" || over.k === "mod" || (over.k !== "doc" && i === first)) return;
    const s = clean(over.t), w = words(s) >= 4 ? screen(s).t : "";
    if (w) h[k] = cut(w, STATEMENT_MAX).t;
  });
  const top = all.slice(0, Math.max(first, 0)).filter((p) => p.k !== "code" && p.k !== "doc").map((p) => clean(p.t)).filter((s) => words(s) >= 3).join("\n\n");
  const out = {};
  const w = words(top) >= 6 ? screen(top.slice(0, READ_MAX)) : { t: "" };
  if (words(w.t) >= 6) { const c = cut(w.t, TEXT_MAX); out.t = c.t; if (c.more || w.out) out.x = 1; }
  if (Object.keys(h).length) out.h = h;
  return out;
}

/** Every *.lean of proofs/ and reductions/ of the checkout, as shards. */
export function build(root, out) {
  // A text that must not be shown (an insult, someone's private data): its id in content/explain_hidden.json, then a deploy.
  const list = path.join(root, "content", "explain_hidden.json"), hidden = new Set(fs.existsSync(list) ? JSON.parse(fs.readFileSync(list, "utf8")) : []);
  const shards = Array.from({ length: SHARDS }, () => ({}));
  const count = { proofs: 0, text: 0, notes: 0, origin: 0, hidden: 0, none: 0, reductions: 0, hypotheses: 0, failed: 0, bytes: 0 };
  for (const [dir, read] of [["proofs", explainProof], ["reductions", explainReduction]]) {
    const at = path.join(root, dir);
    if (!fs.existsSync(at)) continue;
    for (const f of fs.readdirSync(at).sort()) {
      if (!f.endsWith(".lean")) continue;
      const id = f.slice(0, -5);
      let all;
      try { all = read(fs.readFileSync(path.join(at, f), "utf8")); } catch { count.failed++; continue; }   // (its page says "not read yet")
      const e = !hidden.has(id) ? all : dir === "proofs" ? { l: all.l, r: all.r, u: all.u, z: 1 } : {};
      if (dir === "proofs") { count.proofs++; count[e.t && !e.o ? "text" : e.n ? "notes" : e.o ? "origin" : e.z ? "hidden" : "none"]++; }
      else { count.reductions++; count.hypotheses += Object.keys(e.h ?? {}).length; if (!Object.keys(e).length) continue; }
      shards[shardOf(id)][id] = e;
    }
  }
  fs.rmSync(out, { recursive: true, force: true });
  fs.mkdirSync(out, { recursive: true });
  shards.forEach((e, i) => {
    const s = JSON.stringify({ v: 1, e });
    count.bytes += s.length;
    fs.writeFileSync(path.join(out, `${i.toString(16).padStart(3, "0")}.json`), s);
  });
  return count;
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
  if (process.env.NEXT_PUBLIC_EXPLAIN !== "1") console.log("explain: off (NEXT_PUBLIC_EXPLAIN)");
  else console.log("explain:", JSON.stringify(build(root, path.join(root, "public", "explain"))));
}
