#!/usr/bin/env node
// Brings data/history.json up to date: the day each problem's text and Lean statement came into this repository, and the days they
// changed (the page of a problem shows them, NEXT_PUBLIC_HISTORY, lib/historyread.ts). The deploy has no git history, so the file is
// committed, and says itself up to which day it goes: run this by hand, commit the file. Nothing runs it on a schedule.
//   node scripts/history.mjs                 every whole day (UTC) after the last one in the file, up to yesterday
//   node scripts/history.mjs --snaps f.json  the days and commits of f.json ({"2026-12-24": "<commit>"}), without the GitHub API
//   … --git DIR                              reads this repository, which must hold those commits, lists and files: nothing is fetched
// It compares main at the end of each day with the day before: two changes on one day count as one, and a change undone the same day is
// not seen. Cost: one GitHub API call a day (GH_TOKEN if set) and about ten small git requests a day (4 MB). GitHub's limits are shared with
// the merger (25 Dec 2026: 29 days in one go were answered 429): at most DAYS_MAX days a run, it stops at the first refusal, and the days done are kept.
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { gunzipSync } from "node:zlib";
import { splitLean } from "../lib/auditstatic.ts";
import { SOURCES } from "../lib/historyfile.ts";

const REPO = "lefttosolve2/open-math-agents", DAY = 86_400_000, DAYS_MAX = 7;
const FILE = path.join(path.dirname(fileURLToPath(import.meta.url)), "..", "data", "history.json");
const day = (t) => new Date(t).toISOString().slice(0, 10);
const LISTS = SOURCES.filter((f) => !f.endsWith("/")), DIRS = SOURCES.filter((f) => f.endsWith("/"));

export const empty = () => ({ v: 1, about: "Written by scripts/history.mjs. Ids separated by spaces, under the day (UTC) they were first on main at its end. changed: L the Lean code, c only its comments, t the title, s the text, b both, x the Lean file taken out, y put back.",
  from: null, upTo: null, commits: {}, text: Object.fromEntries(SOURCES.map((f) => [f, {}])), lean: {}, rewrites: {}, changed: { lean: {}, reductions: {}, text: {}, rewrites: {} } });

/** Which part of a Lean file changed: L its code, c only its comments. */
export function leanChange(before, after) {
  const code = (s) => { const t = splitLean(s.replaceAll("\r\n", "\n")).code; return (typeof t === "string" ? t : "").replace(/\s+/g, " ").trim(); };
  return code(before) === code(after) ? "c" : "L";
}
const sha = (s) => createHash("sha256").update(String(s ?? "")).digest("hex").slice(0, 16);
/** id -> [title, text], both as short hashes, of one of the catalogue's files. */
export function rowsOf(file, bytes) {
  const d = JSON.parse((file.endsWith(".gz") ? gunzipSync(bytes) : bytes).toString("utf8")), out = new Map();
  if (file.endsWith("extra2.json")) for (const r of d.rows) out.set(r[0], [sha(r[1]), sha(r[4])]);
  else if (file.endsWith("extra3.json.gz")) for (const r of d.rows) out.set(`mo-${r[0]}`, [sha(r[1]), sha(r[9])]);
  else if (Array.isArray(d.problems)) for (const p of d.problems) out.set(p.id, [sha(p.title), sha(p.statement), ...(p.lean ? [sha(p.lean)] : [])]);
  else out.set(d.id, [sha(d.title), sha(d.statement)]);
  return out;
}

/** Adds the ids that were in no earlier day, under this one. */
function firstSeen(byDay, d, ids, known) {
  const now = ids.filter((id) => !known.has(id)).sort();
  for (const id of now) known.add(id);
  if (now.length) byDay[d] = now.join(" ");
}
const known = (byDay) => new Set(Object.values(byDay).flatMap((s) => s.split(" ")));
const note = (o, id, d, k) => (o[id] ??= []).push([d, k]);

/** One day into the file. `tree(path)`: file name -> hash of what a folder held at the end of that day, `before(path)` the day before
 * (null on the first day); `blob(hash)`: a file's bytes. */
export function addDay(h, d, commit, tree, before, blob) {
  const first = !h.from;
  if (!first && d <= h.upTo) throw new Error(`${d} is already in the file`);
  for (const [dir, seen, changed] of [["statements/", h.lean, h.changed.lean], ["reductions/", null, h.changed.reductions]]) {
    const now = tree(dir), old = first ? {} : before(dir), ids = Object.keys(now).filter((f) => f.endsWith(".lean")).map((f) => f.slice(0, -5));
    if (ids.length < Object.keys(old).filter((f) => f.endsWith(".lean")).length * 0.9) throw new Error(`${d}: ${dir} lost files (${ids.length}): is this commit on main?`);
    const was = seen && known(seen);
    // (taken out, and put back on a later day)
    for (const f of Object.keys(old)) if (f.endsWith(".lean") && !now[f]) note(changed, f.slice(0, -5), d, "x");
    if (was) for (const id of ids) if (!first && !old[`${id}.lean`] && was.has(id)) note(changed, id, d, "y");
    if (seen) firstSeen(seen, d, ids, was);
    for (const id of ids) if (old[`${id}.lean`] && old[`${id}.lean`] !== now[`${id}.lean`]) note(changed, id, d, leanChange(blob(old[`${id}.lean`]).toString("utf8"), blob(now[`${id}.lean`]).toString("utf8")));
  }
  const compare = (src, a, b) => {
    firstSeen(h.text[src], d, [...b.keys()], known(h.text[src]));
    for (const [id, [title, text, lean]] of b) {
      const o = a.get(id);
      if (!o) continue;
      if (o[0] !== title || o[1] !== text) note(h.changed.text, id, d, o[1] === text ? "t" : o[0] === title ? "s" : "b");
      if (o[2] && lean && o[2] !== lean) note(h.changed.lean, id, d, "L");
    }
  };
  const at = (get, f) => get(f.slice(0, f.lastIndexOf("/") + 1))[f.slice(f.lastIndexOf("/") + 1)];
  for (const f of LISTS) {
    const now = at(tree, f), old = first ? null : at(before, f);
    if (now && now !== old) compare(f, old ? rowsOf(f, blob(old)) : new Map(), rowsOf(f, blob(now)));
  }
  for (const dir of DIRS) {
    const now = tree(dir), old = first ? {} : before(dir), names = Object.keys(now).filter((f) => f.endsWith(".json"));
    firstSeen(h.text[dir], d, names.map((f) => f.slice(0, -5)), known(h.text[dir]));
    for (const f of names) if (old[f] && old[f] !== now[f]) compare(dir, rowsOf(f, blob(old[f])), rowsOf(f, blob(now[f])));
  }
  const now = tree("content/rewrites/"), old = first ? {} : before("content/rewrites/"), names = Object.keys(now).filter((f) => /\.json(\.gz)?$/.test(f));
  firstSeen(h.rewrites, d, names, known(h.rewrites));
  // (a file of rewritten texts that was written again: which ones changed)
  for (const f of names) if (old[f] && old[f] !== now[f]) {
    const read = (x) => JSON.parse((f.endsWith(".gz") ? gunzipSync(blob(x)) : blob(x)).toString("utf8")).entries ?? {}, a = read(old[f]), b = read(now[f]);
    for (const id of Object.keys(b)) if (a[id]?.s !== b[id].s) note(h.changed.rewrites, id, d, f);
  }
  h.from ??= d; h.upTo = d; h.commits[d] = commit;
}

/** The last commit that landed on main by the end of that day (UTC). A day's list also holds the commits of merged branches, whose
 * files are older: only the merger's own commits and squashed pull requests count. */
export function lastOnMain(list, d) {
  const landed = (c) => { const by = c.commit.committer, line = c.commit.message.split("\n")[0];
    return (by.name === "github-actions[bot]" && (c.parents.length === 2 || /^\[(?:site|batch)\]/.test(line))) || (by.name === "GitHub" && /\(#\d+\)$/.test(line)); };
  return list.filter((c) => landed(c) && c.commit.committer.date.slice(0, 10) === d).sort((a, b) => b.commit.committer.date.localeCompare(a.commit.committer.date))[0]?.sha ?? null;
}
async function commitOf(d) {
  const headers = { accept: "application/vnd.github+json", "user-agent": "lefttosolve-build", ...(process.env.GH_TOKEN ? { authorization: `Bearer ${process.env.GH_TOKEN}` } : {}) };
  const r = await fetch(`https://api.github.com/repos/${REPO}/commits?per_page=100&until=${d}T23:59:59Z`, { headers });
  if (!r.ok) throw new Error(`GitHub ${r.status} for ${d}`);
  const c = lastOnMain(await r.json(), d);
  if (!c) throw new Error(`no commit of main found for ${d}`);
  return c;
}

async function main() {
  const h = fs.existsSync(FILE) ? JSON.parse(fs.readFileSync(FILE, "utf8")) : empty(), arg = (name) => { const i = process.argv.indexOf(name); return i > 0 ? process.argv[i + 1] : null; };
  const snaps = arg("--snaps"), local = arg("--git");
  const todo = [];
  if (snaps) for (const [d, c] of Object.entries(JSON.parse(fs.readFileSync(snaps, "utf8"))).sort()) { if (!h.upTo || d > h.upTo) todo.push([d, c]); }
  else {
    if (!h.upTo) throw new Error("data/history.json is missing: start it with --snaps");
    for (let t = Date.parse(h.upTo) + DAY; t + DAY <= Date.now() && todo.length < DAYS_MAX; t += DAY) todo.push([day(t), await commitOf(day(t))]);
  }
  if (!todo.length) return console.log(`history: already up to ${h.upTo}`);
  if (!local && todo.length > DAYS_MAX) throw new Error(`${todo.length} days: at most ${DAYS_MAX} a run from GitHub`);
  const dir = local ?? fs.mkdtempSync(path.join(os.tmpdir(), "history-"));
  const git = (...a) => execFileSync("git", ["-C", dir, ...a], { maxBuffer: 1 << 28, stdio: ["ignore", "pipe", "inherit"], env: { ...process.env, ...(local ? { GIT_NO_LAZY_FETCH: "1" } : {}) } });
  try {
    if (!local) {
      git("init", "-q", "--bare"); git("remote", "add", "origin", `https://github.com/${REPO}`);
      // (no history and no file: each list is asked for when it is read)
      for (const [k, v] of [["core.repositoryformatversion", "1"], ["extensions.partialClone", "origin"], ["remote.origin.promisor", "true"], ["remote.origin.partialclonefilter", "tree:0"], ["gc.auto", "0"]]) git("config", k, v);
      git("fetch", "-q", "--filter=tree:0", "--depth=1", "origin", ...[h.commits[h.upTo], ...todo.map((t) => t[1])].filter(Boolean));
    }
    const trees = new Map(), tree = (c) => (p) => {
      const k = `${c}:${p}`;
      if (!trees.has(k)) trees.set(k, Object.fromEntries(git("ls-tree", "-z", c, p).toString("utf8").split("\0").filter((l) => / blob /.test(l)).map((l) => [l.slice(l.indexOf("\t") + 1 + p.length), l.split(" ")[2].split("\t")[0]])));
      return trees.get(k);
    };
    const blob = (x) => git("cat-file", "blob", x);
    let last = h.commits[h.upTo] ?? null;
    for (const [d, c] of todo) {
      addDay(h, d, c, tree(c), last && tree(last), blob);
      for (const k of trees.keys()) if (!k.startsWith(c)) trees.delete(k);
      last = c;
      fs.writeFileSync(FILE, JSON.stringify(h, null, 1) + "\n");
      console.log(d, c.slice(0, 10));
    }
    console.log(`history: ${h.from} to ${h.upTo}, ${(fs.statSync(FILE).size / 1e6).toFixed(1)} MB`);
  } finally { if (!local) fs.rmSync(dir, { recursive: true, force: true }); }
}
if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) await main();
