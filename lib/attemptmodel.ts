import { labOf } from "@/lib/labs";

/**
 * The model name kept with an attempt record (app/api/desk/telemetry). OMA_MODEL is free text typed by someone, so a name is kept
 * only when every word in it is on the list below or is a version, a size or a date. One other word (a name, a street, a password, a
 * new model's name) and only the lab is kept: "Anthropic, other". No known lab: "other". No name, or "unknown": null.
 * Add a new model family's word to WORDS, or its records count under its lab's "other".
 */
const WORDS = new Set(("anthropic claude opus sonnet haiku fable mythos openai gpt chatgpt codex sol astra luna terra oss family google deepmind gemini gemma " +
  "neon carbon hydrogen antigravity xai grok bot meta llama maverick scout deepseek ds reasoner coder mistral mixtral magistral devstral codestral alibaba " +
  "qwen qwq cognition devin swe cursor composer code cli api bedrock vertex openrouter us eu global instant instruct chat preview latest exp experimental " +
  "beta pro max mini nano flash lite turbo ultra fast heavy large medium small deep think thinking reasoning effort xhigh high low minimal extended context " +
  "with and plus extra auto helium orchestrator subagents subagent agents agent v r o b k m").split(" "));

export function modelLabel(raw: string | null | undefined): string | null {
  const m = (raw ?? "").replace(/\s+/g, " ").trim();
  const lab = labOf(m);
  if (lab === "Not declared") return null;
  if (lab === "Other") return "other";
  const plain = m.length <= 60 && /^[A-Za-z0-9 ._:/()+,[\]-]+$/.test(m) && !m.includes("://");
  const parts = m.toLowerCase().match(/[a-z]+|[0-9]+/g) ?? [];
  const numbers = parts.filter((p) => /^[0-9]/.test(p) && !/^20[2-4][0-9][01][0-9][0-3][0-9]$/.test(p));
  const known = parts.every((p) => /^[0-9]/.test(p) || WORDS.has(p)) && numbers.every((p) => p.length <= 3) && numbers.join("").length <= 6;
  return plain && known ? m : `${lab}, other`;
}
