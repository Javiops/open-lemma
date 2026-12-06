// Explanatory retrieval signals only. An overlap is never a proof.
export const RESULT_KINDS = new Set(["proof", "refutation", "partial", "lemma", "prior_work", "equivalence"]);
const STOP = new Set(
  "for the and but with without by do at as if in on to is it its be an or not then have show exact apply refine simp rfl trivial assume let fun intro intros cases constructor obtain rcases aesop ring decide about after again against along also always among another based because before being between both bounded case cases certain claim conjecture consider constant contains corresponding could defined denotes does during each either equation equivalent establish exactly example exists find following form from function given greater have hence holds implies includes integer integers into known least length lemma less math mathematical every most must natural necessary number numbers only open original other paper positive possible previous problem proof prove proved question real result sequence show shows some statement such suppose than that their them then there these they this those through under unknown using value values where which while with within write closedmath http https arxiv mathlib theorem true false import namespace problems solution statement forall exists given each partial formal source algebras".split(
    " ",
  ),
);
const SYMBOLS = [
  ["ℤ", /ℤ|\\mathbb\s*\{Z\}|\bZMod\b/g],
  ["ℕ", /ℕ|\\mathbb\s*\{N\}|\bNat\b/g],
  ["ℝ", /ℝ|\\mathbb\s*\{R\}|\bReal\b/g],
  ["ℚ", /ℚ|\\mathbb\s*\{Q\}|\bRat\b/g],
  ["∑", /∑|\\sum\b|\bFinset\.sum\b/g],
  ["∏", /∏|\\prod\b/g],
  ["≡", /≡|\\equiv\b|\bModEq\b/g],
  ["∩", /∩|\\cap\b/g],
  ["∪", /∪|\\cup\b/g],
  ["⊆", /⊆|\\subseteq\b/g],
  ["∣", /∣|\\mid\b/g],
  ["≤", /≤|\\leq?\b|<=/g],
  ["≥", /≥|\\geq?\b|>=/g],
];
const unique = (items) => [...new Set(items)];
function cleanReference(url) {
  try {
    const parsed = new URL(url);
    if (!["https:", "http:"].includes(parsed.protocol) || parsed.pathname === "/") return null;
    return (parsed.hostname.toLowerCase() + parsed.pathname)
      .replace(/\/+$/, "")
      .replace(/(arxiv\.org\/abs\/\d{4}\.\d{4,5})v\d+$/, "$1");
  } catch {
    return null;
  }
}

export function signals(text, sourceUrl = "", neighbors = []) {
  const clean = text.normalize("NFKD").replace(/\p{M}/gu, "").toLowerCase();
  const counts = new Map();
  for (let word of clean.match(/[a-z][a-z]{2,36}/g) || []) {
    if (word.endsWith("s") && !word.endsWith("ss") && word.length > 4) word = word.slice(0, -1);
    if (!STOP.has(word)) counts.set(word, (counts.get(word) || 0) + 1);
  }
  const terms = [...counts.keys()]
    .sort((a, b) => counts.get(b) - counts.get(a) || b.length - a.length || a.localeCompare(b))
    .slice(0, 40);
  const references = (text.match(/\b(?:[Aa]\d{6}|\d{4}\.\d{4,5}(?:v\d+)?|10\.\d{4,9}\/[\w./-]+)\b/g) || []).map(
    (x) => x.toLowerCase().replace(/v\d+$/, ""),
  );
  const link = cleanReference(sourceUrl);
  if (link) references.push(link);
  for (const match of text.matchAll(
    /\b(?:Finset|Nat|Int|Real|Set|SimpleGraph|Polynomial|Matrix|ZMod)\.(?:[A-Za-z_][\w']*\.)*[A-Za-z_][\w']*/g,
  ))
    references.push(match[0]);
  return {
    terms,
    symbols: SYMBOLS.filter(([, re]) => text.search(re) >= 0).map(([s]) => s),
    references: unique(references).slice(0, 24),
    neighbors: unique(neighbors).sort().slice(0, 32),
  };
}

const weights = { terms: 3, symbols: 1, references: 8, neighbors: 6 };
export function signalKeys(doc) {
  return Object.keys(weights).flatMap((kind) => doc[kind].map((value) => [kind + ":" + value, weights[kind]]));
}
export function compareSignals(a, b) {
  if (a.role === b.role || a.id === b.id || a.problemId === b.problemId) return null;
  const reasons = [];
  let score = 0,
    terms = 0,
    references = 0,
    neighbors = 0;
  for (const [kind, weight] of Object.entries(weights)) {
    const values = a[kind]
      .filter((value) => b[kind].includes(value))
      .sort()
      .slice(0, 8);
    if (kind === "neighbors" && (a.neighbors.includes(b.problemId) || b.neighbors.includes(a.problemId))) {
      values.push([a.problemId, b.problemId].sort().join(" ↔ "));
    }
    if (!values.length) continue;
    if (kind === "terms") terms = values.length;
    if (kind === "references") references = values.length;
    if (kind === "neighbors") neighbors = values.length;
    score += weight * values.length;
    reasons.push({ kind, values });
  }
  return terms >= 2 || references || (neighbors && terms) ? { score, reasons } : null;
}

export function shardFor(key, count = 32) {
  let n = 2166136261;
  for (let i = 0; i < key.length; i++) n = Math.imul(n ^ key.charCodeAt(i), 16777619);
  return (n >>> 0) % count;
}

export function descriptor(doc) {
  const { id, version, kind, role, origin, problemId, title } = doc;
  return { id, version, kind, role, origin, problemId, title };
}
