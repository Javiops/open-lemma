import { createHash } from 'node:crypto';
import { readFile } from 'node:fs/promises';
import { execFile, spawn } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { parseArgs, promisify } from 'node:util';

const exec = promisify(execFile);
const ignored = new Set(('the and for with from any all some that this these where every into show given have ' +
  'there such which problem question result conjecture theorem proof prove lemma statement does find open ' +
  'has can are let math mathbb frac begin end left right operatorname forall exists mathrm text ' +
  'para que los las por una con problema resultado demostrar sea').split(' '));
const rankMethod = 'local.overlap.v2';
const stringOpt = {type:'string'};
const sha = data => createHash('sha256').update(data).digest('hex');

function parse(args, options, min, max = min) {
  const {values,positionals} = parseArgs({args,options,allowPositionals:true});
  if (positionals.length < min || positionals.length > max) throw new Error('See closedmath.mjs --help for the arguments to this command.');
  return {values,positionals};
}

function count(value, max, label) {
  if (!/^\d+$/.test(value) || Number(value) < 1 || Number(value) > max) throw new Error(label + ' must be between 1 and ' + max + '.');
  return Number(value);
}

function identifier(value) {
  if (typeof value !== 'string' || !/^[a-zA-Z0-9][a-zA-Z0-9._-]{0,159}$/.test(value)) throw new Error('Invalid matching identifier.');
  return encodeURIComponent(value);
}

function version(value) {
  if (typeof value !== 'string' || !/^[a-f0-9]{64}$/.test(value)) throw new Error('Expected a SHA-256 entity version.');
  return value;
}

function descriptor(value) {
  if (!value || !['question','result'].includes(value.role)) throw new Error('Invalid matching descriptor.');
  identifier(value.id);
  version(value.version);
  return value;
}

function values(field) {
  return Array.isArray(field) ? field.filter(item => typeof item === 'string') : [];
}

function features(item) {
  const text = [item.title, item.summary, ...values(item.terms)].filter(Boolean).join(' ').normalize('NFKC').toLowerCase();
  const terms = new Set((text.match(/[\p{L}][\p{L}\p{M}\p{N}_-]*/gu) || [])
    .filter(term => term.length >= 3 && !ignored.has(term)));
  const hypotheses = new Set();
  for (const clause of values(item.hypotheses)) {
    const normalized = clause.normalize('NFKC').toLowerCase().trim();
    if (normalized) hypotheses.add(normalized);
    for (const word of normalized.match(/[\p{L}][\p{L}\p{M}]{2,}/gu) || []) {
      if (!ignored.has(word)) hypotheses.add(word);
    }
  }
  for (const match of text.matchAll(/\b(?:if|assume|assuming|suppose|provided that|whenever|given that)\s+([^.;:\n]{2,110})/gu)) {
    const clause = match[1].split(/,|\bthen\b/)[0];
    for (const word of clause.match(/[\p{L}][\p{L}\p{M}]{2,}/gu) || []) {
      if (!ignored.has(word)) hypotheses.add(word);
    }
  }
  const symbols = new Set([...values(item.symbols), ...text.match(/[∀∃∈∩∪⊆≤≥≠≡∑∏∣∞→↔]/gu) || []]);
  return {terms, symbols, hypotheses, references:new Set(values(item.references)), neighbors:new Set(values(item.neighbors))};
}

function intersect(left, right) { return [...left].filter(word => right.has(word)); }
function compareText(a, b) { return a < b ? -1 : a > b ? 1 : 0; }

function relation(a,b) {
  if (a.role === b.role || a.id === b.id) throw new Error('A match requires distinct question and result endpoints.');
  const question = a.role === 'question' ? a : b;
  const result = b.role === 'result' ? b : a;
  return {questionId:question.id, resultId:result.id, questionVersion:question.version, resultVersion:result.version};
}

export function rankCandidates(subject, items, limit = 10, {search = false} = {}) {
  descriptor(subject);
  const target = features(subject);
  const corpus = [];
  const frequencies = new Map();
  for (const entity of items) {
    if (entity.role === subject.role || entity.id === subject.id || entity.problemId && entity.problemId === subject.problemId) continue;
    const tokens = features(entity);
    corpus.push({entity,tokens});
    for (const term of tokens.terms) frequencies.set(term,(frequencies.get(term) || 0) + 1);
  }
  const weight = term => 1 + Math.log((corpus.length + 1) / (frequencies.get(term) + 1));
  const results = [];
  for (const {entity,tokens} of corpus) {
    const terms = intersect(target.terms,tokens.terms).sort((a,b) => weight(b)-weight(a) || compareText(a,b));
    const references = intersect(target.references,tokens.references).sort(compareText);
    const symbols = intersect(target.symbols,tokens.symbols).sort(compareText);
    const neighbors = intersect(target.neighbors,tokens.neighbors).sort(compareText);
    const hypotheses = intersect(target.hypotheses,tokens.hypotheses).sort(compareText);
    const informative = terms.some(term => corpus.length < 5 || frequencies.get(term) <= Math.ceil(corpus.length / 2));
    if (!(search && (terms.length || symbols.length)) && !references.length && !neighbors.length && !hypotheses.length && !(terms.length >= 2 && informative) && !(terms.length && symbols.length && informative)) continue;
    const reasons = [];
    if (references.length) reasons.push({kind:'references',values:references.slice(0,4)});
    if (terms.length) reasons.push({kind:'terms',values:terms.slice(0,6)});
    if (hypotheses.length) reasons.push({kind:'hypotheses',values:hypotheses.slice(0,4)});
    if (neighbors.length) reasons.push({kind:'neighbors',values:neighbors.slice(0,4)});
    if (symbols.length) reasons.push({kind:'symbols',values:symbols.slice(0,4)});
    const score = Math.round(1000 * (Math.min(4,references.length) * 8 + Math.min(4,hypotheses.length) * 2 + Math.min(4,neighbors.length) * 3 + Math.min(symbols.length,4) +
      terms.slice(0,8).reduce((sum,term) => sum + weight(term),0) / Math.sqrt(Math.max(1,Math.min(tokens.terms.size,target.terms.size))))) / 1000;
    const detail = reasons.map(r => r.kind + ' [' + r.values.join(', ') + ']').join('. ');
    results.push({candidate:{id:entity.id,role:entity.role,title:entity.title},score,reasons,
      proposal:{...relation(subject,entity),method:rankMethod,reason:('Local lexical overlap. ' + detail).slice(0,1200)}});
  }
  return results.sort((a,b) => b.score - a.score || compareText(a.candidate.id,b.candidate.id)).slice(0,limit);
}

// A single local fit can serve multiple queries, including an evaluation run.
export async function latentRankings(queries, documents, limit) {
  const convert = doc => {
    const vector = Object.entries(features(doc)).flatMap(([kind, words]) => [...words].sort().map(word => kind + ':' + word));
    return {id:doc.id,root:doc.problemId || doc.id,features:vector};
  };
  const helper = fileURLToPath(new URL('./matching_lsa.py',import.meta.url));
  const child = spawn(process.env.CLOSEDMATH_PYTHON || 'python3',[helper],{stdio:['pipe','pipe','pipe'],
    env:{...process.env,OPENBLAS_NUM_THREADS:'1',OMP_NUM_THREADS:'1',MKL_NUM_THREADS:'1'}});
  const result = new Promise((resolve,reject) => {
    let output = '', diagnostic = '';
    child.stdout.on('data',chunk => { output += chunk; });
    child.stderr.on('data',chunk => { diagnostic += chunk; });
    child.on('error',reject);
    child.stdin.on('error',error => { if (error.code !== 'EPIPE') reject(error); });
    child.on('close',code => {
      if (code !== 0) return reject(new Error(diagnostic.trim() || 'Local LSA process failed.'));
      try { resolve(JSON.parse(output)); } catch (error) { reject(error); }
    });
  });
  const sorted = [...documents].sort((a,b) => compareText(a.id,b.id));
  const vectors = sorted.map(convert);
  const digest = sha(JSON.stringify(vectors));
  child.stdin.end(JSON.stringify({queries:queries.map(convert),documents:vectors,limit}));
  const output = await result;
  output.model.corpusSha256 = digest;
  return output;
}

async function inventory(request, site, role, pages) {
  const manifest = await request('/api/discovery/manifest.json',{base:site});
  if (!Array.isArray(manifest.entities)) throw new Error('Invalid discovery manifest.');
  const rows = new Map();
  const paths = role === 'result' && typeof manifest.results === 'string' ? [manifest.results] : manifest.entities;
  const shards = [...paths];
  // Limit simultaneous HTTP requests even when the catalog contains many shards.
  async function readShards() {
    while (shards.length) {
      const url = new URL(shards.shift(), new URL(site).origin);
      const base = new URL(site);
      if (url.origin !== base.origin || !url.pathname.startsWith('/api/discovery/') || url.search || url.hash) throw new Error('Invalid discovery shard URL.');
      const data = await request(url.pathname,{base:base.origin});
      for (const entry of Object.values(data)) if (entry.role === role) rows.set(entry.id,descriptor(entry));
    }
  }
  await Promise.all(Array.from({length:Math.min(4,shards.length)},readShards));
  let before;
  let communityPages = 0;
  do {
    const page = await request('/v1/match-entities',{query:{role,limit:100,before}});
    if (!Array.isArray(page.items)) throw new Error('Invalid community discovery page.');
    for (const entry of page.items) if (entry.role === role) rows.set(entry.id,descriptor(entry));
    if (before && page.nextCursor === before) throw new Error('The service repeated its cursor.');
    before = page.nextCursor;
    communityPages++;
  } while (before != null && communityPages < pages);
  return {entities:[...rows.values()],coverage:{staticVersion:manifest.version,staticShards:paths.length,
    communityPages,nextCommunityCursor:before ?? null}};
}

export async function inspectLean(mod,decl) {
  const helper = fileURLToPath(new URL('./MatchingRefs.lean',import.meta.url));
  const {stdout} = await exec('lean',['--run',helper,mod,decl],{maxBuffer:16*1024*1024,timeout:60000});
  const {oleanPath,...report} = JSON.parse(stdout);
  const artifacts = {};
  for (const suffix of ['', '.private', '.server']) {
    try { artifacts['olean'+suffix] = sha(await readFile(oleanPath+suffix)); }
    catch (error) { if (!suffix || error.code !== 'ENOENT') throw error; }
  }
  return {method:'lean.direct-constants.v1',...report,artifacts,
    artifactSetSha256:sha(JSON.stringify(artifacts))};
}

function checkedProposal(proposal) {
  if (!proposal || Array.isArray(proposal) || typeof proposal !== 'object') throw new Error('Expected a proposal object.');
  const fields = ['questionId','resultId','questionVersion','resultVersion','method','reason','reference'];
  if (Object.keys(proposal).some(k => !fields.includes(k))) throw new Error('Unexpected proposal field.');
  for (const key of ['questionId','resultId']) identifier(proposal[key]);
  if (proposal.questionId === proposal.resultId) throw new Error('Self-match is invalid.');
  version(proposal.questionVersion); version(proposal.resultVersion);
  if (!/^[a-z][a-z0-9._-]{0,63}$/.test(proposal.method ?? '') || typeof proposal.reason !== 'string' ||
      !proposal.reason.trim() || proposal.reason.length > 1200 ||
      (Object.hasOwn(proposal,'reference') && (typeof proposal.reference !== 'string' || proposal.reference.length > 512))) {
    throw new Error('Invalid method, reason or reference.');
  }
  return proposal;
}

export const matchingUsage = `Discover links in both directions
  matches [entity-id] [--limit N] [--before CURSOR]
  match <match-id>                 read the pair, reasons, provenance and status
  match-entity <entity-id>         read the versioned endpoint
  search <query> [--role question|result] [--symbol S] [--hypothesis H] [--neighbor ID]
                 [--rank overlap|lsa] [--limit N] [--pages N]
  library [id] [--limit N] [--before CURSOR]    browse declarations or inspect observed references
  match-suggest <entity-id> [--rank overlap|lsa] [--limit N] [--pages N]
  match-submit <draft.json> [--pick N]                publish the saved versions and reason
  lean-refs <module> <declaration>                     inspect a compiled local Lean module
  match-lean <question-id> <result-id> --subject question|result --module MODULE
             --declaration NAME --reference NAME      prepare a local reference draft`;

export async function matchingCommand(command,args,{request,site}) {
  const pageOpts = {limit:stringOpt,before:stringOpt};
  const getEntity = async key => descriptor(await request('/v1/match-entities/'+identifier(key)));
  if (command === 'matches') {
    const {positionals,values} = parse(args,pageOpts,0,1);
    const [entity] = positionals;
    if (entity) identifier(entity);
    return request('/v1/matches',{query:{entity,limit:count(values.limit ?? '20',100,'--limit'),before:values.before}});
  }
  if (['match','match-entity'].includes(command)) {
    const {positionals:[key]} = parse(args,{},1);
    return command === 'match' ? request('/v1/matches/'+identifier(key)) : getEntity(key);
  }
  if (command === 'library') {
    const {positionals:[key],values} = parse(args,pageOpts,0,1);
    if (key) return request('/v1/library/'+identifier(key));
    return request('/v1/library',{query:{limit:count(values.limit ?? '20',100,'--limit'),before:values.before}});
  }
  if (command === 'match-suggest' || command === 'search') {
    const search = command === 'search';
    const options = {limit:stringOpt,pages:stringOpt,rank:stringOpt};
    if (search) Object.assign(options,{role:stringOpt,symbol:{...stringOpt,multiple:true},
      hypothesis:{...stringOpt,multiple:true},neighbor:{...stringOpt,multiple:true}});
    const {positionals:[key = ''],values} = parse(args,options,search ? 0 : 1,1);
    if (search && ![key,...(values.symbol || []),...(values.hypothesis || []),...(values.neighbor || [])].some(v=>v.trim())) {
      throw new Error('Supply search text, --symbol, --hypothesis or --neighbor.');
    }
    const limit = count(values.limit ?? '10',100,'--limit');
    const pages = count(values.pages ?? '20',1000,'--pages');
    const mode = values.rank ?? 'overlap';
    if (!['overlap','lsa'].includes(mode)) throw new Error('--rank must be overlap or lsa.');
    if (search && !['question','result'].includes(values.role ?? 'result')) throw new Error('--role must be question or result.');
    const anchor = search ? {id:'local-query',version:sha(key),role:values.role === 'question' ? 'result' : 'question',
      title:key, symbols:values.symbol, hypotheses:values.hypothesis, neighbors:values.neighbor} : await getEntity(key);
    const {entities,coverage} = await inventory(request,site,anchor.role === 'result' ? 'question' : 'result',pages);
    let items;
    let model;
    if (mode === 'overlap') items = rankCandidates(anchor,entities,limit,{search});
    else {
      const byId = new Map(entities.map(d=>[d.id,d]));
      const latent = await latentRankings([anchor],entities,limit);
      model = latent.model;
      items = latent.items[0].map(({id,cosine}) => {
        const entity = byId.get(id);
        const reason = 'Local corpus-fitted TF-IDF/SVD cosine ' + cosine + ', ' + model.dimensions +
          ' dimensions, seed ' + model.seed + ', scikit-learn ' + model.sklearn + ', corpus SHA-256 ' + model.corpusSha256 +
          '. Similarity suggests examining the pair.';
        return {candidate:{id,role:entity.role,title:entity.title},score:cosine,reasons:[{kind:'latent',values:[reason]}],
          proposal:{...relation(anchor,entity),method:model.method,reason}};
      });
    }
    if (search) items = items.map(({proposal,...hit})=>hit);
    return {anchor:search ? {query:key} : {id:anchor.id,role:anchor.role,version:anchor.version},method:model?.method || rankMethod,
      ...(model ? {model} : {}),coverage:{...coverage,oppositeRoleCount:entities.length},items};
  }
  if (command === 'lean-refs') {
    const {positionals:[mod,decl]} = parse(args,{},2);
    return inspectLean(mod,decl);
  }
  if (command === 'match-lean') {
    const {positionals:[q,r],values} = parse(args,{subject:stringOpt,module:stringOpt,declaration:stringOpt,reference:stringOpt},2);
    if (!['question','result'].includes(values.subject) || !values.module || !values.declaration || !values.reference) {
      throw new Error('Supply --subject, --module, --declaration and --reference.');
    }
    const report = await inspectLean(values.module,values.declaration);
    const positions = [];
    if (report.typeRefs.includes(values.reference)) positions.push('type');
    if (report.valueRefs?.includes(values.reference)) positions.push('body');
    if (!positions.length) throw new Error('The selected constant is absent from the available direct type/body references.');
    const [question,result] = await Promise.all([getEntity(q),getEntity(r)]);
    if (question.role !== 'question' || result.role !== 'result') throw new Error('Supply a question followed by a result.');
    const reason = 'Local Lean ' + report.toolchain + ' in ' + report.module + '. The ' + positions.join(' and ') +
      ' of ' + report.declaration + ' directly references ' + values.reference + '. Operator maps the declaration to the ' +
      values.subject + ' and the reference to the opposite endpoint. Module artifact set SHA-256 ' + report.artifactSetSha256 + '.';
    return {report,proposal:checkedProposal({...relation(question,result),method:report.method,reason,reference:values.reference})};
  }
  if (command === 'match-submit') {
    const {positionals:[file],values} = parse(args,{pick:stringOpt},1);
    const draft = JSON.parse(await readFile(file,'utf8'));
    let proposal;
    if (values.pick !== undefined) {
      const n = count(values.pick,100,'--pick');
      proposal = draft.items?.[n-1]?.proposal;
      if (!proposal) throw new Error('Selected draft has no such candidate.');
    } else {
      if (draft.items) throw new Error('Select one candidate with --pick N (starting at 1).');
      proposal = draft.proposal ?? draft;
    }
    return request('/v1/matches',{body:checkedProposal(proposal)});
  }
  throw new Error('Unknown matching command.');
}
