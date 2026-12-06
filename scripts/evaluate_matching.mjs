// Usage: node scripts/evaluate_matching.mjs <compiled-declaration-export.json>
import { createHash } from 'node:crypto';
import { readFile } from 'node:fs/promises';
import { performance } from 'node:perf_hooks';
import { latentRankings, rankCandidates } from './matching.mjs';

const file = process.argv[2];
if (!file) throw new Error('Provide a declaration export from MatchingBenchmark.lean or the math corpus.');
const hash = data => createHash('sha256').update(data).digest('hex');
const bytes = await readFile(file);
const source = JSON.parse(bytes);
const allTheorems = source.declarations.filter(d => ['theorem','thm','lemma'].includes(d.kind));
const allNames = new Set(allTheorems.map(d=>d.name));
// Generated private helpers can duplicate the surrounding theorem's type. Restrict
// retrieval and labels to named public theorems to avoid easy implementation-detail hits.
const rows = allTheorems.filter(d=>!/(?:^|\.)(?:_[^.]*|eq_\d+|eq_def)(?:\.|$)/.test(d.name));
const names = new Set(rows.map(r => r.name));
if (names.size !== rows.length) throw new Error('Duplicate theorem names in the corpus.');
const id = name => hash('closedmath-retrieval-v1:' + name);
const typeOnly = namesInType => (namesInType || []).filter(symbol => {
  const parts = symbol.split('.');
  return !parts.some((_,i)=>allNames.has(parts.slice(0,i+1).join('.')));
});
const docs = rows.map(row => {
  // Neither declaration names, statements with identifiers, proof terms, neighbor IDs nor
  // source order enter model input. IDs are hashed and used solely for exclusions and ties.
  const symbols = typeOnly(row.typeRefs);
  const hypotheses = (row.hypotheses || []).map(domain => typeOnly(domain).sort().join(' ')).filter(Boolean);
  return {id:id(row.name),version:hash(JSON.stringify([symbols,hypotheses])),role:'result',
    title:'',summary:symbols.join(' ').replace(/[._]/g,' '),symbols,hypotheses,problemId:id(row.name)};
}).sort((a,b) => a.id.localeCompare(b.id));
const byId = new Map(docs.map(doc => [doc.id,doc]));
const labels = new Map();
for (const row of rows) {
  const edges = new Set((row.valueRefs || []).filter(ref => ref !== row.name && names.has(ref)).map(id));
  if (edges.size) labels.set(id(row.name),edges);
}
const queries = [...labels.keys()].sort().map(key=>({...byId.get(key),role:'question'}));
if (!queries.length || docs.length < 6) throw new Error('Need at least six theorem candidates and one observed in-corpus body reference.');
const fixedBaseline = doc => docs.filter(d=>d.id!==doc.id).slice(0,5).map(d=>d.id);
function metrics(items) {
  let recovered=0, hitQueries=0, known=0, returned=0;
  for (const [i,hits] of items.entries()) {
    const truth = labels.get(queries[i].id);
    const found = hits.filter(key=>truth.has(key)).length;
    recovered+=found; if (found) hitQueries++; known+=truth.size; returned+=hits.length;
  }
  return {queries:items.length,knownEdges:known,returned,recovered,hitQueries,
    hitAt5:hitQueries/items.length,microRecallAt5:recovered/known};
}
// Each eligible candidate is equally likely to appear in an unbiased random top five.
const pool = docs.length-1;
const randomRecall = 5/pool;
const randomHit = [...labels.values()].reduce((sum,edges)=>{
  let miss = 1;
  for (let n=0;n<5;n++) miss *= Math.max(0,pool-edges.size-n)/(pool-n);
  return sum + 1-miss;
},0)/queries.length;
const t = performance.now();
const baseline = queries.map(q=>rankCandidates(q,docs,5).map(hit=>hit.candidate.id));
const overlapMs = performance.now()-t;
const l = performance.now();
const latent = await latentRankings(queries,docs,5);
const latentMs=performance.now()-l;
console.log(JSON.stringify({protocol:'closedmath.masked-direct-body.v1',corpusSha256:hash(bytes),toolchain:source.toolchain,
  scope:source.scope,rawTheorems:allTheorems.length,candidateCount:docs.length,maskedInputs:'Only non-theorem constants in compiled types and optional grouped binder domains; private/underscore helpers and eq_N/eq_def theorems excluded. No theorem names, bodies, outgoing or incoming edges, source order, imports or raw statements.',
  labels:'Direct in-corpus theorem occurrences in proof bodies. Other relevant lemmas can be unlabelled.',
  limit:5,uniformRandomExpectation:{hitAt5:randomHit,microRecallAt5:randomRecall},opaqueIdBaseline:metrics(queries.map(fixedBaseline)),
  overlap:{...metrics(baseline),elapsedMs:Math.round(overlapMs)},lsa:{...metrics(latent.items.map(row=>row.map(hit=>hit.id))),
    elapsedMs:Math.round(latentMs),model:latent.model}},null,2));
