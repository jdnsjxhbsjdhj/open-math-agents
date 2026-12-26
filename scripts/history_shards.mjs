// Cuts data/history.json (scripts/history.mjs) into public/history/<shard>.json, one entry for each problem of this build's catalogue
// (lib/historyfile.ts HistoryShard). Called by scripts/build_data.mjs with NEXT_PUBLIC_HISTORY=1. No network.
import fs from "node:fs";
import path from "node:path";
import { gunzipSync } from "node:zlib";
import { historyPath, SHARDS, SOURCES } from "../lib/historyfile.ts";
import { REWRITE_NOTE } from "./rewrites.mjs";

const DAY = 86_400_000;

/** `problems`: {id, license, formalizedHere} of every listed problem, as built. `rewrites`: file name -> its entries (content/rewrites). */
export function shardsOf(h, problems, rewrites) {
  const n = (d) => Math.round((Date.parse(d) - Date.parse(h.from)) / DAY);
  const days = (o) => { const m = new Map(); for (const [d, ids] of Object.entries(o)) for (const id of ids.split(" ")) m.set(id, n(d)); return m; };
  const texts = SOURCES.map((f) => days(h.text[f] ?? {})), lean = days(h.lean), files = days(h.rewrites);
  // id -> the rewritten texts it was given, each once, as scripts/rewrites.mjs reads them (by name)
  const rewritten = new Map();
  for (const f of Object.keys(rewrites).sort()) for (const [id, e] of Object.entries(rewrites[f])) {
    if (!rewritten.has(id)) rewritten.set(id, []);
    const list = rewritten.get(id);
    if (!list.some((x) => x.s === e.s)) list.push({ s: e.s, f });
  }
  const out = new Map(), into = (id) => { const p = historyPath(id); if (!out.has(p)) out.set(p, { v: 1, from: h.from, upTo: h.upTo, e: {}, red: {} }); return out.get(p); };
  for (let i = 0; i < SHARDS; i++) out.set(`/history/${i.toString(16).padStart(3, "0")}.json`, { v: 1, from: h.from, upTo: h.upTo, e: {}, red: {} });
  let missing = 0;
  for (const p of problems) {
    const f = texts.findIndex((t) => t.has(p.id)), s = lean.get(p.id), e = {};
    if (f < 0) { missing++; continue; }
    e.a = texts[f].get(p.id); e.f = f;
    if (s !== undefined) e.s = s; else if (p.formalizedHere) e.n = 1;
    const c = [...(h.changed.text[p.id] ?? []), ...(h.changed.lean[p.id] ?? [])].map(([d, k]) => [n(d), k]).sort((a, b) => a[0] - b[0]);
    if (c.length) e.c = c;
    if (p.license?.includes(REWRITE_NOTE)) {
      const r = (rewritten.get(p.id) ?? []).filter((x) => files.has(x.f)).map((x) => [files.get(x.f), x.f]);
      for (const [d, file] of h.changed.rewrites[p.id] ?? []) r.push([n(d), file]);
      if (r.length) e.r = r.sort((a, b) => a[0] - b[0]);
      if (!r.length || (rewritten.get(p.id) ?? []).some((x) => !files.has(x.f))) e.n = 1;
    }
    into(p.id).e[p.id] = e;
  }
  for (const [id, list] of Object.entries(h.changed.reductions)) into(id).red[id] = list.map(([d, k]) => [n(d), k]);
  return { shards: out, missing };
}

export function build(root, problems) {
  const file = path.join(root, "data", "history.json"), to = path.join(root, "public", "history"), dir = path.join(root, "content", "rewrites");
  fs.rmSync(to, { recursive: true, force: true });
  if (!fs.existsSync(file)) return console.warn("history: data/history.json is missing: the pages say that the dates cannot be read");
  const rewrites = {};
  if (fs.existsSync(dir)) for (const f of fs.readdirSync(dir).filter((x) => /\.json(\.gz)?$/.test(x))) {
    try { const raw = fs.readFileSync(path.join(dir, f)); rewrites[f] = JSON.parse((f.endsWith(".gz") ? gunzipSync(raw) : raw).toString("utf8")).entries ?? {}; } catch { console.warn(`history: rewrites ${f} skipped`); }
  }
  const h = JSON.parse(fs.readFileSync(file, "utf8")), { shards, missing } = shardsOf(h, problems, rewrites);
  fs.mkdirSync(to, { recursive: true });
  let bytes = 0;
  for (const [p, s] of shards) { const t = JSON.stringify(s); bytes += t.length; fs.writeFileSync(path.join(root, "public", p), t); }
  console.log(`history: ${h.from} to ${h.upTo}, ${shards.size} files, ${(bytes / 1e6).toFixed(1)} MB; ${missing} problems came later and have no date`);
}
