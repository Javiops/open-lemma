import { applicationStyle, applicationLabel, applicationGraphEdge, applicationHref, loadApplications, loadMatchEntity } from './application-links.js';
const $ = id => document.getElementById(id);
const local = ['localhost','127.0.0.1','[::1]'].includes(location.hostname);
const api = new URL('/v1/', local ? location.origin : window.OL_CFG.api || location.origin);
const catalog = new Map(), areas = new Map(), subareas = new Map(), events = new Map(), titles = new Map();
const childPages = new Map(), hydrated = new Set(), searches = new Map();
const applicationEntities = new Map(), applicationPages = new Map();
const libraryNodes = new Map(), libraryEdges = new Map(), libraryDetails = new Map(); let libraryCursor, libraryMeta;
const limit = 8;
let cursor = null, loading = false, graphError = '', applicationError = '', generation = 0;
const read = async url => {
  const r = await fetch(url, {cache:'no-store'});
  if (!r.ok) throw Error('Could not load ' + new URL(url, location).pathname + ' (HTTP ' + r.status + ').');
  return r.json();
};
const url = state => '?' + new URLSearchParams(state);
const canonical = id => id.replace(/^A(\d{4})_(\d{5})_(\d{2})$/, '$1.$2-$3');
const label = id => catalog.get(id)?.title || titles.get(id) || id;
const text = (tag, value) => {const e=document.createElement(tag);e.textContent=value;return e;};
function link(title, href) { const a=text('a',title); a.href=href; return a; }
function addTo(map,key,value) { if(!map.has(key)) map.set(key,[]); map.get(key).push(value); }
function entry(name, state, detail='', community=false, inbound=false) {return {name,href:url(state),detail,community,inbound,id:state.id};}
function remember(event) {
  event = {...event, from:event.from ? canonical(event.from) : null, to:event.to ? canonical(event.to) : null};
  (event.library?libraryEdges:events).set(event.id,event);
  if(event.title && event.from) titles.set(event.from,event.title);
  if(event.toTitle && event.to) titles.set(event.to,event.toTitle);
}
async function hydrate(ids) {
  // Resolve only the visible page, including historical receipt IDs absent from the latest feed.
  await Promise.all([...new Set(ids)].filter(id => id && !catalog.has(id) && !titles.has(id) && !hydrated.has(id) && /^[a-f0-9]{64}$/.test(id)).map(async id => {
    try {const record=await read(new URL('contributions/'+id,api));titles.set(id,record.title);hydrated.add(id);}
    catch { /* Keep the exact, navigable ID if a receipt is unavailable. */ }
  }));
}
async function loadGraph(reset=false) {
  if(loading) return;
  loading=true;
  try {
    const endpoint=new URL('graph',api);endpoint.searchParams.set('limit','100');
    if(cursor && !reset) endpoint.searchParams.set('before',cursor);
    const page=await read(endpoint);
    if(reset) events.clear();
    page.items.forEach(remember);cursor=page.nextCursor;graphError='';
  } catch(e) {graphError=e.message;} finally {loading=false;}
}
async function loadApplicationGraph(id) {
  const key=id||'*';
  try {
    const page=await loadApplications({id,cursor:applicationPages.get(key),limit:100});
    for(const item of page.items) {
      applicationEntities.set(item.result.id,item.result);applicationEntities.set(item.question.id,item.question);
      remember(applicationGraphEdge(item));
    }
    applicationPages.set(key,page.nextCursor);applicationError='';
  }catch(e){applicationError=e.message;}
}
async function loadLibraryList() {
  const endpoint=new URL('library',api);endpoint.searchParams.set('limit','100');
  if(libraryCursor)endpoint.searchParams.set('before',libraryCursor);
  if(libraryMeta?.snapshot)endpoint.searchParams.set('snapshot',libraryMeta.snapshot);
  const page=await read(endpoint);libraryCursor=page.nextCursor;libraryMeta=page;
  for(const d of page.items){libraryNodes.set(d.id,d);titles.set(d.id,d.qualifiedName);}
}
async function loadLibraryNode(id, more=false) {
  const cached=libraryDetails.get(id);
  if(cached&&!more)return cached.declaration;
  const endpoint=new URL('library/'+id,api);
  if(cached){
    endpoint.searchParams.set('snapshot',cached.snapshot);
    endpoint.searchParams.set('incomingOffset',cached.nextIncoming??cached.incomingCount);
    endpoint.searchParams.set('outgoingOffset',cached.nextOutgoing??cached.outgoingCount);
  }
  const dto=await read(endpoint),d=dto.declaration;
  libraryDetails.set(id,dto);libraryNodes.set(id,d);titles.set(id,d.qualifiedName);
  for(const e of [...dto.outgoing,...dto.incoming]){
    titles.set(e.from,e.fromName);titles.set(e.to,e.toName);
    remember({...e,id:'library:'+e.from+':'+e.type+':'+e.to,type:'library_'+e.type,library:e});
  }
  return d;
}

function svgTag(name,attrs={}) {
  const e=document.createElementNS('http://www.w3.org/2000/svg',name);
  for(const [k,v] of Object.entries(attrs)) e.setAttribute(k,v);
  return e;
}
function wrapTitle(value, width) {
  const words=String(value).split(/\s+/); let line='', lines=[];
  for(const word of words) {if((line+' '+word).trim().length>width && line){lines.push(line);line='';}line+=(line?' ':'')+word;}
  if(line) lines.push(line);
  return lines.slice(0,2).map((v,i)=>v.length>width || (i===1 && lines.length>2) ? v.slice(0,width-1)+'…' : v);
}
function scene(title) {
  const s=svgTag('svg',{viewBox:'0 0 720 470',role:'group','aria-label':title});
  const defs=svgTag('defs');
  for(const [id,color] of [['declared','#b04459'],['checked','#207453'],['application-open','#805824'],['application-filled','#215841'],['observed','#325f96']]) {
    const marker=svgTag('marker',{id:'kg-'+id,viewBox:'0 0 10 10',refX:'9',refY:'5',markerWidth:'7',markerHeight:'7',orient:'auto-start-reverse'});
    marker.append(svgTag('path',{d:'M0 0L10 5L0 10Z',fill:id==='application-open'?'white':color,stroke:color,'stroke-width':id==='application-open'?1.5:0}));defs.append(marker);
  }
  s.append(defs);return s;
}
function card(s,name,pos,n,selected=false) {
  const g=n?svgTag('a',{href:n.href,'aria-label':name+(n.detail?', '+n.detail:'')}):svgTag('g');
  const w=190;
  g.append(svgTag('rect',{x:pos.x-w/2,y:pos.y-28,width:w,height:56,rx:11,fill:selected?'#17171b':'#fff',stroke:n?.community?'#c44458':'#c6c8cf'}));
  const lines=wrapTitle(name,24);
  for(const [i,line] of lines.entries()) {
    const t=svgTag('text',{x:pos.x,y:pos.y+(lines.length===1?4:-3)+i*15,'text-anchor':'middle',fill:selected?'white':'#242429','font-size':'12','font-family':'Inter,system-ui,sans-serif'});
    t.textContent=line;g.append(t);
  }
  const tooltip=svgTag('title');tooltip.textContent=name+(n?.detail?' · '+n.detail:'');g.append(tooltip);s.append(g);
}
function drawClassification(title,neighbors) {
  const s=scene('Catalog classification: '+title), mid={x:360,y:232};
  const cards=[];
  neighbors.forEach((n,i)=>{
    const right=i%2===1, pos={x:right?605:115,y:55+Math.floor(i/2)*118};
    // Catalog hierarchy is an undirected classification, never mathematical implication.
    s.append(svgTag('line',{x1:mid.x+(right?95:-95),y1:mid.y,x2:pos.x+(right?-95:95),y2:pos.y,stroke:'#c6c8cf','stroke-width':1.4}));cards.push([n,pos]);
  });
  cards.forEach(([n,pos])=>card(s,n.name,pos,n));card(s,title,mid,null,true);$('kg-drawing').replaceChildren(s);
}
function edgeDescription(e) {
  if(e.application)return applicationLabel(e.application);
  if(e.library)return 'Observed '+(e.library.type==='type_ref'?'type':'body')+' reference · '+e.library.sourceId+' @ '+e.library.sourceRevision+' · direct compiled reference, not implication';
  return (e.status==='checked'?'Formal receipt · ':'Declared · ')+e.type.replaceAll('_',' ')+' · '+(e.status||'unknown');
}
function drawTopology(nodes, focus) {
  const s=scene('Actual directed community connections'), positions=new Map();
  // Each rectangle is an actual node. No synthetic community hub.
  nodes.forEach((n,i)=>positions.set(n.id,{x:125+(i%3)*235,y:75+Math.floor(i/3)*153}));
  const shown=[];
  for(const e of [...events.values(),...libraryEdges.values()]) {
    const a=positions.get(e.from), b=positions.get(e.to);
    if(!a || !b || e.from===e.to)continue;
    const dx=b.x-a.x,dy=b.y-a.y, scale=Math.min(95/(Math.abs(dx)||1),28/(Math.abs(dy)||1));
    const sx=a.x+dx*scale,sy=a.y+dy*scale,tx=b.x-dx*scale,ty=b.y-dy*scale;
    const checked=e.status==='checked', app=e.application?applicationStyle(e.application):null, color=app?.color||(e.library?'#325f96':checked?'#207453':'#b04459');
    const path=svgTag('path',{d:`M${sx} ${sy} Q${(sx+tx)/2+dy*.12} ${(sy+ty)/2-dx*.12} ${tx} ${ty}`,fill:'none',stroke:color,'stroke-width':1.8,'stroke-dasharray':app?.dasharray||((checked||e.library)?'':'5 3'),'marker-end':`url(#kg-${app?('application-'+(app.marker==='open'?'open':'filled')):e.library?'observed':checked?'checked':'declared'})`,'data-from':e.from,'data-to':e.to,'data-status':e.status,'data-kind':e.type});
    if(e.type==='related_to')path.removeAttribute('marker-end');
    if(e.type==='equivalent_to')path.setAttribute('marker-start',`url(#kg-${checked?'checked':'declared'})`);
    const tip=svgTag('title');tip.textContent=label(e.from)+' → '+label(e.to)+' · '+edgeDescription(e);path.append(tip);s.append(path);shown.push(e);
  }
  nodes.forEach(n=>card(s,label(n.id),positions.get(n.id),n,n.id===focus));
  $('kg-drawing').replaceChildren(s);
  $('kg-edges').replaceChildren(...shown.map(e=>{
    const li=text('li','');li.append(link(label(e.from),url({id:e.from})),document.createTextNode(e.type==='related_to'?' — ':e.type==='equivalent_to'?' ↔ ':' → '),link(label(e.to),url({id:e.to})),text('small',edgeDescription(e)));return li;
  }));
  if(!shown.length)$('kg-edges').append(text('li','No edges between the nodes on this page. Isolated nodes remain visible. Inspect a node to see its complete neighborhood.'));
}
function pagerButton(name, fn) { const b=text('button',name);b.type='button';b.onclick=async()=>{b.disabled=true;try{await fn();}finally{b.disabled=false;}};$('kg-pager').append(b); }
function setPage(n) {const u=new URL(location);u.searchParams.set('page',n);history.pushState(null,'',u);return render();}
async function show(title, info, entries, actions, crumbs, state, more, topology=false, focus=null) {
  const max=Math.max(0,Math.ceil(entries.length/limit)-1), page=Math.min(max,Math.max(0,Number(state.get('page'))||0));
  const visible=entries.slice(page*limit,(page+1)*limit);
  if(topology)await hydrate(visible.map(n=>n.id));
  if(topology)await Promise.all(visible.filter(n=>n.id?.startsWith('lean-')).map(n=>loadLibraryNode(n.id))).catch(e=>{$('kg-feedback').textContent=e.message;});
  $('kg-heading').textContent=title;$('kg-context').textContent=info;
  $('kg-path').replaceChildren(...crumbs.map(([name,params])=>link(name,url(params))));
  $('kg-actions').replaceChildren(...actions.map(([name,href])=>link(name,href)));
  $('kg-list').replaceChildren(...visible.map(item=>{
    const li=document.createElement('li');li.append(link(item.id?label(item.id):item.name,item.href)); if(item.detail)li.append(text('small',item.detail));return li;
  }));
  $('kg-pager').replaceChildren();
  if(page>0)pagerButton('Previous',()=>setPage(page-1));
  if(page<max)pagerButton('Next',()=>setPage(page+1));
  if(more && page>=max)pagerButton('Load more connections',async()=>{await more();await render();});
  $('kg-edges').replaceChildren();
  if(topology)drawTopology(focus?[entry(label(focus),{id:focus},'',true),...visible.filter(n=>n.id!==focus)]:visible,focus);
  else drawClassification(title,visible);
}
function edgesFor(id) {
  const out=[],seen=new Set();
  const ordered=[...events.values(),...libraryEdges.values()].sort((a,b)=>(a.application?1:0)-(b.application?1:0) || (b.application?.score||0)-(a.application?.score||0));
  for(const e of ordered) {
    if(!e.to || (e.from!==id && e.to!==id))continue;
    const inbound=e.to===id, other=inbound?e.from:e.to;
    if(seen.has(other))continue;seen.add(other);
    out.push(entry(label(other),{id:other},(inbound?'Incoming · ':'Outgoing · ')+edgeDescription(e),true,inbound));
  }
  return out;
}
async function loadChildren(id) {
  const endpoint=new URL('contributions',api);endpoint.searchParams.set('target',id);endpoint.searchParams.set('limit','100');
  const before=childPages.get(id);if(before)endpoint.searchParams.set('before',before);
  const children=await read(endpoint);
  for(const c of children.items)remember({id:c.id,from:c.id,to:id,type:c.kind==='problem'?'subproblem_of':c.kind,status:c.status,title:c.title});
  childPages.set(id,children.nextCursor);
}
const slug = value => String(value).normalize('NFKD').toLowerCase().replace(/[^a-z0-9]+/g,'-').replace(/^-|-$/g,'');
async function render(){
  const stamp=++generation, state=new URLSearchParams(location.search);
  $('kg-evidence').replaceChildren();
  const id=canonical(state.get('id')||''), query=state.get('q')?.trim()||'', live=state.get('view')==='community';
  let area=state.get('area'),sub=state.get('sub');
  if(area&&!areas.has(area))area=[...areas.keys()].find(a=>slug(a)===area)||area;
  if(area&&sub&&!subareas.has(JSON.stringify([area,sub])))sub=(areas.get(area)||[]).find(s=>slug(s)===sub)||sub;
  const base=[['All indexed areas',{}]], community=[['Community',{view:'community'}]];
  $('kg-query').value=query;
  $('mode-catalog').setAttribute('aria-current',String(!live&&!id&&state.get('view')!=='library'));$('mode-community').setAttribute('aria-current',String(live));$('mode-library').setAttribute('aria-current',String(state.get('view')==='library'));
  $('kg-feedback').textContent=[graphError?'Community connections unavailable. Browse the catalog or reload to retry.':'',applicationError?'Application suggestions unavailable: '+applicationError:''].filter(Boolean).join(' ');
  if(id){
    if(!/^[\w.-]{1,128}$/.test(id))return show('Unknown identifier','Choose a catalog or community node.',[],[],base,state,false);
    let node=catalog.get(id), receipt=null, entity=applicationEntities.get(id);
    if(id.startsWith('lean-')){
      try{const d=await loadLibraryNode(id);entity={...d,title:d.qualifiedName,origin:'library',role:'result'};}catch(e){$('kg-feedback').textContent=e.message;}
    }
    if(!node && !entity && id.startsWith('catalog-result-')){
      try{entity=await loadMatchEntity(id);applicationEntities.set(id,entity);titles.set(id,entity.title);}catch(e){$('kg-feedback').textContent=e.message;}
    }
    try {
      if(!node&&!entity&&!/^[a-f0-9]{64}$/.test(id)&&!id.startsWith('catalog-result-')&&!id.startsWith('lean-')){node=await read(new URL('problems/'+id,api));titles.set(id,node.title);}
      if(/^[a-f0-9]{64}$/.test(id)){
        receipt=await read(new URL('contributions/'+id,api));titles.set(id,receipt.title);
        remember({id,from:id,to:receipt.target?canonical(receipt.target):null,type:receipt.kind==='problem'&&receipt.target?'subproblem_of':receipt.kind,status:receipt.status,title:receipt.title});
      }
      if(node || receipt?.kind==='problem') {
        const dossier=await read(new URL('problems/'+id,api));
        for(const rel of dossier.relations||[]) if(rel.from && rel.to)remember({...rel,id:rel.id||'rel:'+rel.from+':'+rel.type+':'+rel.to,status:rel.status||'declared'});
      }
      if((!entity || !['catalog','library'].includes(entity.origin)) || node)if(!childPages.has(id))await loadChildren(id);
      if(!applicationPages.has(id))await loadApplicationGraph(id);
    } catch(e) {if(stamp===generation)$('kg-feedback').textContent=e.message;}
    if(stamp!==generation)return;
    const rows=edgesFor(id),problem=node || receipt?.kind==='problem';
    const lib=libraryDetails.get(id),moreLibrary=lib&&(lib.nextIncoming!=null||lib.nextOutgoing!=null);
    const actions=problem?[['Open workspace','../problems/?id='+encodeURIComponent(id)],['Branch from this question','../contribute/?kind=problem&target='+encodeURIComponent(id)]]:receipt?[['Inspect contribution','../contribute/?id='+id]]:[];
    if(node?.area)actions.push(['Catalog field',url({area:node.area,sub:node.subarea||'General'})]);
    if(receipt)actions.push(['Validation for '+receipt.kind,'../validation/#'+encodeURIComponent(receipt.kind)]);
    if(entity?.role==='result'&&entity.origin!=='library')actions.push(['Inspect result',applicationHref(entity,'result')]);
    if(entity?.origin==='library'){
      try{const source=new URL(entity.source?.url);if(['http:','https:'].includes(source.protocol)&&!source.username&&!source.password)actions.push(['Inspect Lean source',source.href]);}catch{}
      const details=text('details','');details.append(text('summary','Declaration, revision and coverage'),text('p',(entity.external?'External endpoint outside the sampled declarations. ':'')+(entity.sourceId||entity.environmentProject||'Unknown project')+' @ '+(entity.sourceRevision||entity.environmentRevision||'Unknown revision')+' · '+(entity.toolchain||'')+(entity.external?' · Scope is the compiled environment; the external declaration revision is unknown.':'')),text('pre',entity.typeText||'No elaborated type is included for this external endpoint.'));$('kg-evidence').append(details);
      actions.push(['Library sample',url({view:'library'})]);
    }
    return show(label(id),(node?.status||node?.catalogStatus||receipt?.status||(entity?.origin==='library'?'Observed Lean declaration':entity?'Indexed result':'Unknown node'))+' · '+id,rows,actions,node?.area?[...base,[node.area,{area:node.area}]]:entity?.origin==='library'?[['Library sample',{view:'library'}]]:community,state,(childPages.get(id)||applicationPages.get(id)||moreLibrary)?async()=>{if(childPages.get(id))await loadChildren(id);if(applicationPages.get(id))await loadApplicationGraph(id);if(moreLibrary)await loadLibraryNode(id,true);}:false,true,id);
  }
  if(state.get('view')==='library'){
    try{if(libraryCursor===undefined)await loadLibraryList();}catch(e){$('kg-feedback').textContent=e.message;}
    return show('Lean library sample',(libraryMeta?.count||libraryNodes.size)+' indexed declarations · '+(libraryMeta?.edgeCount||0)+' observed direct references. A versioned sample, not all of Mathlib. External endpoints are preserved.',[...libraryNodes.values()].map(d=>entry(d.qualifiedName,{id:d.id},d.kind+' · '+d.module)),[],[['Library sample',{view:'library'}]],state,libraryCursor?loadLibraryList:false,true);
  }
  if(query){
    const needle=query.toLowerCase(),rows=[];
    try{if(libraryCursor===undefined)await loadLibraryList();}catch{}
    for(const d of libraryNodes.values())if([d.qualifiedName,d.module,d.typeText].some(v=>v?.toLowerCase().includes(needle)))rows.push(entry(d.qualifiedName,{id:d.id},'Lean library sample · '+d.kind));
    for(const p of catalog.values())if([p.id,p.title,p.area,p.subarea].some(v=>v?.toLowerCase().includes(needle)))rows.push(entry(p.title,{id:p.id},p.id+' · '+p.status));
    if(!searches.has(query))searches.set(query,{items:[],cursor:null,loaded:false});
    const search=searches.get(query);
    async function moreSearch(){
      const endpoint=new URL('contributions',api);endpoint.searchParams.set('q',query);endpoint.searchParams.set('limit','100');
      if(search.cursor)endpoint.searchParams.set('before',search.cursor);
      try{const data=await read(endpoint);search.items.push(...data.items);search.cursor=data.nextCursor;search.loaded=true;
        for(const c of data.items)remember({id:c.id,from:c.id,to:c.target?canonical(c.target):null,type:c.kind,status:c.status,title:c.title});
      }catch(e){$('kg-feedback').textContent=e.message;}
    }
    if(!search.loaded)await moreSearch();
    for(const c of search.items)rows.unshift(entry(c.title,{id:c.id},c.kind+' · '+c.status,true));
    return show('Search results',rows.length+' loaded matches in the catalog, community and library sample.',rows,[],base,state,search.cursor?moreSearch:false,true);
  }
  if(live){
    const byId=new Map();
    for(const e of events.values())for(const id of [e.from,e.to].filter(Boolean))if(!byId.has(id))byId.set(id,entry(label(id),{id},id===e.from?edgeDescription(e):'Connected node',true));
    return show('Community nodes',byId.size+' loaded nodes. Arrows run from source to destination. Only actual edges among the current nodes are drawn; inspect a node for all its connections.',[...byId.values()],[['Open a question','../contribute/?kind=problem']],community,state,(cursor!=null||applicationPages.get('*')!=null)?async()=>{if(cursor!=null)await loadGraph();if(applicationPages.get('*')!=null)await loadApplicationGraph();}:false,true);
  }
  if(area && sub){
    const group=subareas.get(JSON.stringify([area,sub]))||[];
    return show(sub,group.length+' catalog questions. Classification is not a mathematical implication.',group.map(p=>entry(p.title,{id:p.id},p.id+' · '+p.status)),[],[...base,[area,{area:slug(area)}]],state,false);
  }
  if(area){
    const group=areas.get(area)||[];
    return show(area,group.length+' fields in the current catalog.',group.map(s=>entry(s,{area:slug(area),sub:slug(s)},subareas.get(JSON.stringify([area,s])).length+' questions')),[],base,state,false);
  }
  return show('Indexed mathematics','Catalog classification by area and field. Coverage is the indexed collection, not all mathematical knowledge.',[...areas].map(([a,children])=>entry(a,{area:slug(a)},children.length+' fields')),[],base,state,false);
}
$('mode-library').onclick=()=>location.assign('?view=library');
$('mode-catalog').onclick=()=>location.assign('?');$('mode-community').onclick=()=>location.assign('?view=community');
$('kg-search').onsubmit=e=>{e.preventDefault();location.assign(url({q:$('kg-query').value.trim()}));};
window.addEventListener('popstate',()=>render());
try {
  const [data]=await Promise.all([read('../api/problems.json'),loadGraph(),loadApplicationGraph()]);
  for(const p of data.problems){catalog.set(p.id,p);const a=p.area||'Unclassified',s=p.subarea||'General';if(!areas.has(a))areas.set(a,[]);const key=JSON.stringify([a,s]);if(!subareas.has(key))areas.get(a).push(s);addTo(subareas,key,p);}
  $('kg-coverage').textContent=data.problems.length.toLocaleString('en')+' indexed catalog questions across '+areas.size+' areas, alongside community contributions. This is not a map of all mathematics.';
  await render();
} catch(e) {$('kg-feedback').textContent=e.message;}
