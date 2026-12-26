// lts_list_science section "cs" (lib/mcp-tools.ts) with the computer-science section on, over the small list of
// tests/cs_desk_stub.mjs. (Off: tests/mcp.test.mjs.) Run: node --test tests/mcp-cs.test.mjs
import assert from "node:assert/strict";
import test from "node:test";
import { state } from "./cs_desk_stub.mjs";

const T = await import("../lib/mcp-tools.ts");
const run = async (args) => { const r = await T.callTool("lts_list_science", args); return { ...r, json: JSON.parse(r.text) }; };

test("the tool names the section and its filters", () => {
  const t = T.MCP_TOOLS.find((x) => x.name === "lts_list_science");
  assert.deepEqual(t.inputSchema.properties.section.enum, ["physics", "biology", "cs"]);
  assert.ok(t.inputSchema.properties.check && t.inputSchema.properties.field);
});
test("the list, its filters, and which problems can be taken", async () => {
  const { json } = await run({ section: "cs", limit: 50 });
  assert.equal(json.total, 9);
  const by = Object.fromEntries(json.items.map((x) => [x.id, x]));
  assert.equal(by["example-code"].take, "tools/oma.sh next --problem example-code");
  assert.equal(by["example-code"].checked_by, "program");
  assert.equal(by["example-person"].checked_by, "person");
  for (const [id, status] of [["example-gone", "withdrawn"], ["example-done", "solved"], ["example-lean-unlisted", "open"]]) assert.deepEqual([by[id].status, by[id].take], [status, null], id);
  assert.equal((await run({ section: "cs", check: "lean" })).json.total, 5);
  assert.equal((await run({ section: "cs", field: "coding", status: "open" })).json.total, 1);
});
test("one problem with its brief; an unknown one and a wrong filter are errors", async () => {
  assert.match((await run({ section: "cs", id: "example-code" })).json.agent_brief, /tools\/oma\.sh submit example-code/);
  assert.equal((await run({ section: "cs", id: "nope" })).isError, true);
  assert.equal((await T.callTool("lts_list_science", { section: "cs", check: "x" })).isError, true);
});
test("a problem whose Lean proof was accepted is neither open nor called solved until its statement is confirmed, and is not offered", async () => {
  state.solved = ["example-lean", "example-code"]; // (a file problem has no Lean proof)
  const one = (await run({ section: "cs", id: "example-lean" })).json;
  assert.deepEqual([one.status, one.take], ["checking", null]);
  assert.match(one.proof, /\/p\/example-lean$/);
  assert.match(one.agent_brief, /STATUS: Lean accepted a proof, and its statement is being verified\. .*\/p\/example-lean\. Pick another problem\./);
  assert.doesNotMatch(one.agent_brief, /problem is solved|oma\.sh next/);
  for (const status of ["open", "settled"]) assert.ok(!(await run({ section: "cs", status, limit: 50 })).json.items.some((x) => x.id === "example-lean"), status);
  const error = console.error; console.error = () => {};
  state.down = true;
  assert.equal((await run({ section: "cs", id: "example-lean" })).json.status, "open", "a read that fails: as before");
  state.down = false; state.solved = []; console.error = error;
});
