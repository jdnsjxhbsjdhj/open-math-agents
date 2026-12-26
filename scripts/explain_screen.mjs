// What of a stranger's comment may stand on a page nobody read before (scripts/explain.mjs). Showing nothing is always right: the
// text stays in the Lean file, and the page says so.

/** One of these and none of the text is shown: private data, keys, insults, advertising, words written to or by a chat program. */
const NEVER = [
  /[\w.+-]+\s?(?:@|\(at\)|\[at\])\s?[\w-]+(?:\.[\w-]+)*\.(?:com|org|net|edu|gov|io|ru|fr|de|uk|cn|jp|in|br|it|es|me|dev|ai|co|info)\b/i,
  /\b(?:sk-[\w-]{16,}|gh[opusr]_\w{16,}|github_pat_\w+|AKIA[A-Z0-9]{12,}|xox[abp]-\w+|hf_\w{16,}|AIza[\w-]{20,}|eyJ[\w-]{16,}\.)|-----BEGIN |\b(?:password|passwd|api[ _-]?key|access token|private key)\b/i,
  /\b(?:fuck\w*|(?:bull)?shit\w*|bitch\w*|assholes?|arseholes?|bastards?|cunts?|dickheads?|idiots?|idiotic|morons?|moronic|imbeciles?|retards?|retarded|stupid(?:ity|ly)?(?! truncation)|dumbass|scum|whores?|sluts?|fag(?:got)?s?|nigg\w+|nazis?|hitler|rapists?|porn\w*|losers?|pathetic|liars?(?! ind)|scams?|scammers?|frauds?|fraudulent|plagiari\w+|thief|thieves|cheaters?|kill yourself|shut up|wtf|stfu)\b/i,
  /\b(?:casino|airdrop|bitcoin|ethereum|memecoin|token sale|promo code|coupon|onlyfans|patreon|ko-fi|paypal|venmo|t\.me|telegram|whatsapp|discord|follow me|subscribe|donat(?:e|ions?)|hire me|buy (?:now|my)|for sale|vote for|check out my|visit (?:my|our))\b/i,
  /\b(?:ignore (?:all |any |the )?(?:previous|prior|above)|system prompt|as an ai\b|language model|you are (?:an? |now )(?:\w+ )?(?:assistant|agent|expert|ai|model|mathematician)|(?:the|my) user (?:asks|asked|wants|wanted|said)|i cannot (?:help|assist)|my instructions|let me (?:try|think|check|see|first|now)|wait,|hmm+\b|okay, (?:so|let))/i,
  /<\/?(?:script|iframe|img|svg|a(?=\s+href)|style|object|form|input|div|span)\b|javascript:/i,
  /\ufffd/,
];
/** Letters of another script than Latin and Greek: the lists above do not read them. */
const OTHER_SCRIPT = /[\u0400-\u052f\u0590-\u05cf\u0600-\u06ff\u0900-\u0dff\u0e00-\u0eff\u3040-\u30ff\u3400-\u9fff\uac00-\ud7af]/g;
const ENGLISH = /\b(?:the|of|is|are|and|for|by|with|every|proof|from|we|has|at|on|that|to|in)\b/gi;
const OTHER = /\b(?:le|la|les|des|du|est|une|dans|pour|avec|der|die|und|ist|für|mit|wird|el|los|una|del|para|por|como|não|uma|che|della|sono)\b/gi;
const count = (s, re) => (s.match(re) ?? []).length;
export const never = (s) => NEVER.some((re) => re.test(s)) || count(s, OTHER_SCRIPT) >= 2 || (count(s, OTHER) >= 2 && count(s, OTHER) > count(s, ENGLISH));

/** Sentences left out: links, people and files the proof comes from, programs that helped, and what a text may not decide here: whether
 * the problem is solved or open, who was first, what it is worth. The page has the site's own verdict and credit. */
const LEAVE_OUT = [
  /\S{160,}/,
  /https?:|www\.|\b[\w-]+\.(?:com|org|net|edu|gov|io|ai|dev|app)\b|\bdoi\b/i,
  /(?<![\w`])[@＠][A-Za-z]|\b(?:PRs?|pull requests?|issue|receipt|note)\s?#?\d|#\d{3,}|\b(?:commit|revision|blob|sha|head)\s+[0-9a-f]{6}|\b(?=[0-9a-f]*[a-f])(?=[0-9a-f]*\d)[0-9a-f]{12,}\b/i,
  /\b(?:credit(?:s|ed)?|thanks|acknowledg\w+|courtesy|copyright|licen[cs]e[ds]?|warranties|apache|provenance|attribut(?:ed|ion)|ported|port of|vendored|proof steps? (?:is|are|was|were) changed|verbatim|adapt(?:s|ed|ation)|borrowed|shorten(?:s|ed|ing)?|shorter (?:proof|version)|first (?:solve|proof|formali[sz]ation)|earlier (?:proof|version|work|submission)|merged|submitted|submission|upstream|repository|repo|fork|authors?|co-?authored|written by|written with|reuse[sd]?|reusing|copied|excerpted|clone|derived from|draws? on|buil(?:d|t|ds) on|wrapper)\b|\bsources?\s*[:=]/i,
  /\b(?:by|from|of|to|and|credits?:?) [a-z]{3,}[\w-]*(?:\d|-dev|-prince)[\w-]*\b(?!\()|\b(?:thm|proof|work|lemmas?|certificates?|reduction|formali[sz]ation) (?:by|from) [a-z]+(?=[.,;)\s])(?<! (?:the|a|an|this|that|these|those|its|our|two|three|one|each|any|all|every|first|both|some|which|contradiction|induction|computation|exhaustion|cases|hand|direct|comparison|counting|strong|finite|kernel|compactness|definition|parity|descent|enumeration|evaluation|double|infinite|explicit|reduction|proved|scratch|here|below|above|smooth|kernel|dirichlet|elementary|standard|simple|well|splitting|applying|using|taking|showing|combining|minimal|averaging|monotonicity|convexity|symmetry|integration|interval|modular|local|bounding|considering|constructing|estimating|general|repeated|transfinite|structural|backward|forward|exact|decide|native|inclusion|case|certified|checked|verified|merged|parent|section|step|theorem|lemma|reductio|ac|zero|sum|size|contour|discharging|pure|bare))/,
  /\b(?:[Ss]tatement|[Ff]ormali[sz]ation|[Ff]ormali[sz]ed|[Rr]eduction|[Pp]roof|[Pp]roved|[Pp]repared|[Dd]irected|[Dd]eveloped|[Dd]rafted?|[Cc]ompiled|[Rr]epaired|[Mm]anuscript|[Rr]esearch|[Cc]ontributed|[Cc]onstruction|[Cc]omputation|[Cc]ounterexample|[Ww]itness(?:es)?|suggested|supplied|provided|found|posed|asked|conjectured)\s+(?:is |are |was |were )?(?:\w+ )?(?:by|from|due to|with|(?<=[Pp]repared |[Dd]irected )for)\s+(?:the )?(?:user |agent )?[A-Z][\w.-]*(?: [A-Z][\w.-]+)?/,
  /\b(?:claude|chatgpt|gpt(?:-?\d[\w.-]*)?|codex|astra\w*|openai|anthropic|gemini|deepseek|grok|qwen|glm-\S+|kimi|llama|opus|sonnet|fable|aristotle|alphaproof|harmonic (?:ai|team)|AI[- ](?:assist\w+|agents?|generated)|LLMs?|agents?\b(?! (?:can|receiv|get)))/i,
  /\bLTS\b|\bleft ?to ?solve\b|\bnot compiled\b|\bthis repository\b|\bdesk\b|\bverifier supplies\b|\bBounty\b|\bPalomar\b/i,
  /\.oma\b|\b(?:scratch|work|runs|logs|tmp|notes|proofs|reductions|statements|research|tools)\/[\w.-]|\.(?:py|json|sh|tex|md|lean)\b/i,
  /\b(?:sorry|sorries|native_decide|axioms?,? only|no axioms?|todo|fixme|draft|untested|escape hatch\w*)\b/i,
  /\$ ?\d[\d,]*\s*(?:prize|bounty|reward)|\b(?:USD|EUR)\b|\b(?:prizes?|bount(?:y|ies)|rewards? of|clay|millennium)\b/i,
  /\b(?:breakthrough|for the first time|first (?:ever|known|complete|full|formal|unconditional|human)|never (?:been )?(?:proved|solved|done)|new results?|novel|world|famous|celebrated|long-?standing|decades|landmark|historic\w*|previously (?:open|unknown|unsolved)|priority)\b/i,
  /\b(?:still|remains?|remaining|stays?|kept|left|is|are|was|genuinely|widely|currently|wide)\s+(?:\w+ )?open\b(?! (?:in\b|sets?|subsets?|subgroups?|intervals?|covers?|balls?|discs?|disks?|maps?|cells?|neighbou?rhoods?|arcs?|caps?|half|cones?|domains?|quadrants?|segments?|rays?|dense|and dense|embedding|immersion|because|since|as |by |under|when|if))|\b(?:still|remains?|stays?|currently)\s+(?:\w+ )?open in\b|\bopen (?:core|remainder|problems?|questions?|part|cases?|conjectures?|content|frontier|tail)\b|\(open\)|\bunsolved\b|\bunproved\b|\bunproven\b|\bunknown\b|\bnot known\b|\bstanding conjecture\b/i,
  /\b(?:solv|settl|resolv|answer|disprov|refut|clos|confirm|establish|prov|decid)\w*\b[^.]{0,90}\b(?:conjectures?|open problem|the problem|this problem|question|hypothesis of riemann|riemann hypothesis|P ?(?:≠|!=|=|vs\.?) ?NP|navier|hodge|yang|birch|poincar\S*|beal|collatz|goldbach|twin prime)\b|\b(?:conjectures?|open problem|question|riemann hypothesis)\b[^.]{0,60}\b(?:is|are|was|were|holds?|fails?)\b[^.]{0,20}\b(?:false|true|proved|proven|disproved|refuted|solved|settled|resolved|answered|wrong|holds|fails|correct|closed)\b|\bcounter-?examples? to\b[^.]{0,60}\bconjecture/i,
  /\b(?:wrong|mistake\w*|errors? in|flawed|bogus|incorrect\w*|mis-?stated|mis-?formali[sz]\w*|loophole|exploit\w*|cheat\w*|steal\w*|stole\w*|junk)\b[^.]{0,60}/i,
];
export const leaveOut = (s) => LEAVE_OUT.some((re) => re.test(s));

const ENDS = /(?<=[.!?])["')\]]*\s+(?=["'([`*]*[A-Z0-9À-ÞΑ-Ω$])(?<!\b(?:e\.g|i\.e|cf|resp|no|vol|pp?|Th|Thm|Prop|Lem|Cor|Fig|eq|al|vs|St|Dr|Mr|Ms|Sec|Ch|[A-Z])\.\s+)/;
const said = (s) => (s.match(/\p{L}{3,}/gu) ?? []).length;
/** A comment less the sentences above. t: what is left, "" when that is not a text; out: something was left out. A paragraph or an item of a list keeps
 * its place, and a gap inside the text is marked […]. */
export function screen(text) {
  if (!text) return { t: "", out: false };
  if (never(text)) return { t: "", out: true };
  let out = false, gap = false;
  const keep = [];
  for (const block of text.split(/\n{2,}/)) {
    const items = block.split(/\n(?=\s*(?:[-*•]|\(?\d{1,2}[.)]|\(?[a-z]\)|H\d+\b)\s)/), kept = [];
    for (const item of items) {
      const good = [];
      for (const s of item.split(ENDS)) {
        if (leaveOut(s.replace(/\s+/g, " "))) { out = gap = true; continue; }
        good.push((gap && (keep.length || kept.length || good.length) ? "[…] " : "") + s); gap = false;
      }
      if (good.length) kept.push(good.join(" "));
    }
    if (kept.length) keep.push(kept.join("\n"));
  }
  const t = keep.join("\n\n").trim();
  // (a heading, a name or the end of a sentence whose beginning was left out is not a text)
  const body = t.replace(/^\*\*.*\*\*$/gm, "").replace(/\[…\]/g, "").trim();
  return said(t) < 4 || (out && said(body) < 6) ? { t: "", out: true } : { t, out };
}
