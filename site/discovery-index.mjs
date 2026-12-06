import { createHash } from "node:crypto";
import { signals, signalKeys, shardFor, compareSignals, descriptor } from "../shared/discovery.mjs";

const hash = (text) => createHash("sha256").update(text).digest("hex");
export function writeDiscoveryIndex(write, problems, declarations = []) {
  const documents = new Map(),
    index = new Map();
  function addCatalog(q, kind, role) {
    const paper = q.paper,
      id = role === "question" ? q.id : "catalog-result-" + q.id;
    const title = q.name || q.attribution || paper.title || q.id;
    const summary = role === "result" ? q.outcome || q.blurb || q.statement || "" : q.statement || "";
    const quote = q.source_tex || "",
      url = paper.url || "";
    const version = hash(
      JSON.stringify([id, kind, title, summary, quote, url, q.module || "", q.lean_url || ""]),
    );
    documents.set(id, {
      id,
      kind,
      role,
      version,
      title,
      summary: summary.slice(0, 2000),
      origin: "catalog",
      problemId: q.id,
      ...signals(title + " " + summary + " " + quote, url),
    });
  }
  for (const q of problems) {
    if (!["verified", "confirmed", "solved", "elsewhere"].includes(q.status))
      addCatalog(q, "problem", "question");
    const kind = { proved: "proof", disproved: "refutation", partial: "partial" }[q.kind];
    if (kind && (q.outcome || q.lean_url || q.result_url)) addCatalog(q, kind, "result");
  }
  for (const d of declarations) {
    if (!["theorem", "lemma"].includes(d.kind)) continue;
    const extracted = signals(d.qualifiedName + " " + d.typeText);
    extracted.references = [...new Set([d.qualifiedName, ...extracted.references])];
    documents.set(d.id, {
      id: d.id,
      kind: "lemma",
      role: "result",
      origin: "library",
      version: d.version,
      problemId: d.id,
      title: d.qualifiedName,
      summary: d.typeText.slice(0, 2000),
      ...extracted,
    });
  }
  const sorted = [...documents.values()].sort((a, b) => a.id.localeCompare(b.id, "en"));
  const parts = Math.max(32, Math.ceil(sorted.length / 400));
  const chunks = () => Array.from({ length: parts }, () => Object.create(null));
  const docs = chunks(),
    posts = chunks(),
    results = [];
  for (const d of sorted) {
    docs[shardFor(d.id, parts)][d.id] = d;
    if (d.role === "result") results.push(d);
    for (const [key] of signalKeys(d)) {
      const term = d.role + "|" + key;
      if (!index.has(term)) index.set(term, []);
      const bucket = index.get(term);
      if (bucket.length <= 256) bucket.push(d.id);
    }
  }
  for (const [key, items] of index) if (items.length <= 256) posts[shardFor(key, parts)][key] = items;
  const version = hash(JSON.stringify(["bilateral-v3", sorted]));
  const prefix = "/api/discovery/" + version.slice(0, 16) + "/";
  const save = (name, value) => {
    write((prefix + name).slice(1), JSON.stringify(value));
    return prefix + name;
  };
  const entities = docs.map((v, i) => save("entities-" + i + ".json", v));
  const postings = posts.map((v, i) => save("postings-" + i + ".json", v));
  const baselines = [];
  let batch = [];
  function flush() {
    if (batch.length) {
      baselines.push(save("baseline-" + baselines.length + ".json", batch));
      batch = [];
    }
  }
  for (const result of results) {
    const rank = new Map();
    for (const [key, weight] of signalKeys(result)) {
      const ids = index.get("question|" + key);
      if (!ids || ids.length > 256) continue;
      for (const id of ids) rank.set(id, (rank.get(id) || 0) + weight);
    }
    const best = [...rank]
      .sort((a, b) => b[1] - a[1] || a[0].localeCompare(b[0], "en"))
      .slice(0, 48)
      .map(([id]) => ({ q: documents.get(id), hit: compareSignals(documents.get(id), result) }))
      .filter((x) => x.hit)
      .sort((a, b) => b.hit.score - a.hit.score || a.q.id.localeCompare(b.q.id, "en"))
      .slice(0, 12);
    for (const { q, hit } of best) {
      batch.push({ question: descriptor(q), result: descriptor(result), ...hit });
      if (batch.length >= 32) flush();
    }
  }
  flush();
  const compactResults = results.length <= 256 ? save("results.json", results) : undefined;
  write(
    "api/discovery/manifest.json",
    JSON.stringify({
      version,
      format: 2,
      entities,
      postings,
      baselines,
      results: compactResults,
      count: sorted.length,
      questions: sorted.length - results.length,
      resultCount: results.length,
    }),
  );
  return results.filter(doc => doc.origin === "catalog");
}
