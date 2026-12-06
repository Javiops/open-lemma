const metadataCache = new Map();
const normalize = value => String(value || '').normalize('NFKD').replace(/\p{M}/gu,'').toLowerCase().trim();
const tokens = value => normalize(value).match(/[\p{L}\p{N}]+|[∀∃∈∩∪⊆≤≥≠≡∑∏∣∞→↔]/gu) || [];
const compare = (a,b) => a < b ? -1 : a > b ? 1 : 0;
const canonicalId = id => id.replace(/^a(\d{4})_(\d{5})_(\d{2})$/i,'$1.$2-$3');

export function graphReturnHref(id,params = new URLSearchParams(location.search)) {
  const state = new URLSearchParams({id});
  const q = params.get('q');
  if (q) state.set('q',q);
  const domain = params.get('domain');
  if (['library','catalog','community'].includes(domain)) state.set('domain',domain);
  return '../knowledge/?' + state;
}

const mathAliases = new Map([
  ['forall','∀'],['exists','∃'],['le','≤'],['leq','≤'],['ge','≥'],['geq','≥'],['ne','≠'],['neq','≠'],
  ['subseteq','⊆'],['in','∈'],['cap','∩'],['cup','∪'],['sum','∑'],['prod','∏'],['to','→'],['iff','↔'],
]);
function queryText(value) {
  return normalize(value).replace(/\\([a-z]+)\b/g,(word,name)=>mathAliases.get(name) || word);
}
function mathText(value) {
  return queryText(value).replace(/\.le\b/g,'.le ≤').replace(/\.ge\b/g,'.ge ≥').replace(/\.mem\b/g,'.mem ∈');
}

function textScore(q,terms,doc) {
  const title = normalize(doc.title), id = normalize(doc.id);
  if (id === canonicalId(q)) return 1200;
  if (normalize(doc.versionedId) === q && doc.versionedId) return 1190;
  if (title === q) return 1100;
  if (doc.domain === 'library' && title.split('.').at(-1) === q) return 1020;
  const names = normalize(doc.names);
  const labels = normalize(doc.labels);
  const content = mathText(doc.content);
  const all = [id,title,names,labels,content];
  if (!terms.length || !terms.every(term=>all.some(field=>field.includes(term)))) return 0;
  let score = title.startsWith(q) ? 750 : title.includes(q) ? 620 : 0;
  if (names.includes(q)) score = Math.max(score,names===q ? 720 : 550);
  if (id.startsWith(q)) score = Math.max(score,650);
  if (labels.includes(q)) score = Math.max(score,350);
  if (content.includes(q)) score = Math.max(score,180);
  const titleWords = new Set(tokens(title));
  for (const term of terms) score += titleWords.has(term) ? 30 : title.includes(term) ? 14 : names.includes(term) ? 10 : labels.includes(term) ? 8 : 3;
  return score;
}

async function json(url,signal) {
  const response = await fetch(url,{headers:{Accept:'application/json'},credentials:'omit',signal});
  if (!response.ok) throw Object.assign(new Error('HTTP '+response.status),{status:response.status});
  return response.json();
}

async function readCatalogIndex(url) {
  // Static hosts can serve the gzip file even without dynamic HTTP compression.
  if (typeof DecompressionStream === 'function') {
    try {
      const response = await fetch(url+'.gz',{credentials:'omit'});
      if (response.ok) {
        const bytes = new Uint8Array(await response.arrayBuffer());
        if (bytes[0]===0x1f && bytes[1]===0x8b) {
          const decoded = new Blob([bytes]).stream().pipeThrough(new DecompressionStream('gzip'));
          return await new Response(decoded).json();
        }
        return JSON.parse(new TextDecoder().decode(bytes));
      }
    } catch { /* Older hosts can still serve the plain JSON resource. */ }
  }
  return json(url);
}

export function loadCatalogSearchMetadata(site) {
  const url = new URL('data/graph-search.json',site).href;
  if (!metadataCache.has(url)) {
    const promise = readCatalogIndex(url).then(data=>{
      const questions = new Map();
      for (const [authors,rows] of data.papers) {
        for (const [id,name,statement,attribution] of rows) questions.set(id,{authors:[authors,attribution].filter(Boolean).join(', '),name,statement});
      }
      return {questions,results:data.results};
    }).catch(error=>{metadataCache.delete(url);throw error;});
    metadataCache.set(url,promise);
  }
  return metadataCache.get(url);
}

function catalogDoc(p,extra) {
  const title = extra?.name || p.title || p.id;
  return {id:p.id,title,domain:'catalog',kind:'problem',names:extra?.authors,
    labels:[p.title,p.area,p.subarea].join(' '),content:extra?.statement,
    detail:[p.id,p.area,p.status].filter(Boolean).join(' · ')};
}

function catalogResult(d) {
  return {id:d.id,title:d.title,domain:'catalog',kind:d.kind,names:d.author,
    labels:d.problemId,content:d.summary,detail:[d.kind,d.problemId,'Catalog result'].join(' · ')};
}

function libraryDoc(d) {
  const generated = /(?:^|\.)(?:_[^.]*|eq_\d+|eq_def|match_\d+)(?:\.|$)/.test(d.qualifiedName);
  return {id:d.id,title:d.qualifiedName,domain:'library',kind:d.kind,versionedId:d.versionedId,generated,
    names:d.module,labels:[d.kind,d.sourceId,d.version,d.sourceRevision].join(' '),content:d.typeText,
    detail:[generated ? 'Generated helper' : d.kind,d.module,d.sourceRevision?.slice(0,12)].filter(Boolean).join(' · ')};
}

function communityDoc(d) {
  return {id:d.id,title:d.title,domain:'community',kind:d.kind,names:d.author,
    labels:[d.kind,d.status].join(' '),content:d.summary,detail:[d.kind,d.author,d.status].filter(Boolean).join(' · ')};
}

export async function searchKnowledge(query,{catalog,api,domain='all',cursor=null,signal,site}={}) {
  const q = queryText(query);
  if (!q) return {items:[],cursor:null,warnings:[]};
  const terms = [...new Set(tokens(q))];
  const base = new URL(api);
  base.pathname = base.pathname.replace(/\/?$/,'/');
  const root = site || new URL(globalThis.window?.OL_ROOT || '../',globalThis.location?.href || base);
  const enabled = name => domain==='all' || domain===name;
  const cursorKey = [q,domain,base.href,String(root)].join('\n');
  const previous = cursor?.key===cursorKey ? cursor : {};
  const pages = {...previous,key:cursorKey};
  const warnings = [];
  const found = new Map();
  function add(doc) {
    const score = textScore(q,terms,doc);
    if (!score) return;
    const {id,title,domain,kind,detail} = doc;
    const exact = [id,title,doc.versionedId].some(name=>name && normalize(name)===q);
    found.set(id,{id,title,domain,kind,detail,score:doc.generated && !exact ? score-1500 : score});
  }
  async function catalogMatches() {
    if (!enabled('catalog')) return;
    let metadata;
    try { metadata = await loadCatalogSearchMetadata(root); }
    catch { warnings.push('Catalog statement and author search is temporarily unavailable.'); }
    for (const p of catalog?.values() || []) add(catalogDoc(p,metadata?.questions.get(p.id)));
    for (const r of metadata?.results || []) add(catalogResult(r));
  }
  async function pageDomain(domain,path,queryParams,convert,key=domain) {
    if (!enabled(domain)) return;
    const prior = previous[key];
    const rows = new Map(prior?.rows || []);
    let before = prior?.before, snapshot = prior?.snapshot;
    if (!prior || before !== null) {
      const url = new URL(path,base);
      url.search = new URLSearchParams({...queryParams,limit:'100'});
      if(before != null) url.searchParams.set('before',before);
      if(snapshot) url.searchParams.set('snapshot',snapshot);
      try {
        const response = await json(url,signal);
        for (const entry of response.items) rows.set(entry.id,convert(entry));
        before = response.nextCursor ?? null;
        snapshot = response.snapshot;
      } catch(error) {
        if (error.name==='AbortError') throw error;
        warnings.push(domain==='library' ? 'Library search is temporarily unavailable. Retry the search.' : 'Community search is temporarily unavailable. Retry the search.');
        // Restart the pinned library snapshot when the service reports it has changed.
        if (error.status===409 && domain==='library') {rows.clear();snapshot=undefined;before=undefined;}
      }
    }
    for (const doc of rows.values()) add(doc);
    pages[key]={rows:[...rows],before,snapshot};
  }
  async function exactCommunity() {
    if (!enabled('community') || !/^[a-f0-9]{64}$/.test(q)) return;
    try { const result = await json(new URL('contributions/'+q,base),signal);add(communityDoc(result)); }
    catch(error) {if(error.name==='AbortError') throw error;if(error.status!==404)warnings.push('The contribution ID lookup failed.');}
  }
  async function exactLibrary() {
    if (!enabled('library') || !/^lean-[a-f0-9]{64}$/.test(q)) return;
    try { const dto=await json(new URL('library/'+q,base),signal); add(libraryDoc(dto.declaration)); }
    catch(error) {if(error.name==='AbortError') throw error;if(error.status!==404)warnings.push('The declaration ID lookup failed.');}
  }
  // The service filters title/summary by substring. Paging on one necessary
  // token and ranking locally also finds queries whose words occur apart.
  const longest = [...terms].sort((a,b)=>b.length-a.length)[0] || query.trim();
  const original = (query.match(/[\p{L}\p{M}\p{N}]+/gu) || []).find(token=>normalize(token)===longest) || longest;
  const author = q.replace(/^@/,'');
  const authorLookup = /^[a-z][a-z0-9_-]{2,31}$/.test(author) ?
    pageDomain('community','contributions',{author},communityDoc,'author') : null;
  await Promise.all([catalogMatches(),pageDomain('library','library',{},libraryDoc),
    pageDomain('community','contributions',{q:original.slice(0,200)},communityDoc),authorLookup,exactCommunity(),exactLibrary()]);
  const items = [...found.values()].sort((a,b)=>b.score-a.score || compare(a.title,b.title) || compare(a.id,b.id));
  const more = ['library','community','author'].some(name=>pages[name] && pages[name].before!==null);
  return {items,cursor:more ? pages : null,warnings};
}
