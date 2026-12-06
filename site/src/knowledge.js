import { applicationStyle, applicationLabel, applicationGraphEdge, applicationHref, loadApplications, loadMatchEntity } from './application-links.js';
const $ = id => document.getElementById(id);
const local = ['localhost','127.0.0.1','[::1]'].includes(location.hostname);
const api = new URL('/v1/', local ? location.origin : window.OL_CFG.api || location.origin);
const catalog = new Map(), areas = new Map(), subareas = new Map(), events = new Map(), titles = new Map();
const childPages = new Map(), hydrated = new Set(), searches = new Map();
const applicationEntities = new Map(), applicationPages = new Map();
const libraryNodes = new Map(), libraryEdges = new Map(), libraryDetails = new Map(); let libraryCursor, libraryMeta;
const limit = 8;
const relationGroup=e=>e.library?e.library.type:e.application?(e.application.status==='verified'?'verified':'suggested'):e.status==='checked'?'verified':'recorded';
const groupNames={all:'All relations',type_ref:'Type references',value_ref:'Body references',body_ref:'Body references',suggested:'Suggested',verified:'Checked',recorded:'Recorded'};
let cursor = null, loading = false, graphError = '', applicationError = '', generation = 0;
const read = async url => {
  const endpoint=new URL(url,location.href);
  const r = await fetch(endpoint,{cache:endpoint.pathname.includes('/v1/')?'no-store':'default'});
  if (!r.ok) throw Error('Could not load ' + new URL(url, location).pathname + ' (HTTP ' + r.status + ').');
  return r.json();
};
const url = state => '?' + new URLSearchParams(state);
const canonical = id => id.replace(/^A(\d{4})_(\d{5})_(\d{2})$/, '$1.$2-$3');
const label = id => catalog.get(id)?.title || titles.get(id) || id;
const text = (tag, value) => {const e=document.createElement(tag);e.textContent=value;return e;};
function typeset(node) {
  if(!/\$|\\\(|\\\[/.test(node.textContent))return;
  window.renderMathInElement?.(node,{delimiters:[{left:'$$',right:'$$',display:true},{left:'$',right:'$',display:false},{left:'\\(',right:'\\)',display:false},{left:'\\[',right:'\\]',display:true}],throwOnError:false,trust:false,maxExpand:300,maxSize:10});
}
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
  const shape=document.createElementNS('http://www.w3.org/2000/svg',name);
  for(const [key,value] of Object.entries(attrs))shape.setAttribute(key,value);
  return shape;
}
function edgeKind(e) {
  if(e.application)return e.application.status==='verified'?'Checked application':'Suggested application';
  if(e.library)return e.library.type==='type_ref'?'Reference in theorem type':'Reference in declaration body';
  if(e.type==='subproblem_of')return 'Branch of question';
  if(e.status==='checked')return 'Checked formal result';
  return e.type.replaceAll('_',' ')+' · recorded';
}
function edgeDescription(e) {
  if(e.application)return applicationLabel(e.application);
  if(e.library)return 'The compiled '+(e.library.type==='type_ref'?'type':'body')+' directly mentions this declaration.';
  return (e.status==='checked'?'Formal checker record':'Recorded contribution or relation')+' · '+e.type.replaceAll('_',' ')+(e.author?' · '+e.author:'');
}
function edgeInk(e) {
  if(!e)return {color:'#989689',dash:'',end:false};
  if(e.application)return {color:e.application.status==='verified'?'#216347':'#9b481d',dash:e.application.status==='verified'?'':'4 4',end:true};
  return {color:e.library?'#282e73':e.status==='checked'?'#216347':'#665d51',dash:e.library||e.status==='checked'?'':'3 3',end:e.type!=='related_to'};
}
function wordLines(value,width) {
  const chunks=String(value).replace(/([._])/g,'$1\u200b').split(/\s+|(?<=\u200b)/).filter(Boolean);
  const lines=[];let line='';
  for(const chunk of chunks){
    const word=chunk.replaceAll('\u200b','');
    const space=line&&!/[._]$/.test(line)?' ':'';
    if(line && (line+space+word).length>width){lines.push(line);line='';}
    line+=line&&!/[._]$/.test(line)?' '+word:word;
  }
  if(line)lines.push(line);
  return lines.slice(0,2).map((v,i)=>v.length>width||i===1&&lines.length>2?v.slice(0,width-1)+'…':v);
}
function graphNode(svg,x,y,node,selected,width) {
  const g=node.href?svgTag('a',{href:node.href,'aria-label':node.name}):svgTag('g');
  const tip=svgTag('title');tip.textContent=node.name;g.append(tip);
  g.append(svgTag('rect',{x:x-3.5,y:y-3.5,width:7,height:7,fill:selected?'#b64925':'#282e73'}));
  const label=svgTag('text',{x:x+2,y:y+17,'font-size':12.5,'font-weight':selected?'700':'550',fill:'#211f19','font-family':'system-ui,sans-serif'});
  for(const [i,t] of wordLines(node.name,width).entries()){
    const span=svgTag('tspan',{x:x+2,dy:i?15:0});span.textContent=t;label.append(span);
  }
  g.append(label);svg.append(g);
}
function renderMap(anchor,neighbors,classification=false) {
  const root=$('kg-drawing');root.replaceChildren();
  $('kg-plot-count').textContent=neighbors.length+' shown';
  if(!neighbors.length){root.append(Object.assign(text('p',classification?'No subdivisions in this view.':'No directly connected nodes on this page.'),{className:'kg-map-empty'}));$('kg-legend').textContent='';return;}
  const narrow=window.innerWidth<900,W=narrow?346:460,H=neighbors.length*66+53;
  const x1=14,x2=narrow?173:225,y1=21+Math.floor((neighbors.length-1)*33);
  const svg=svgTag('svg',{viewBox:'0 0 '+W+' '+H,role:'group','aria-label':(classification?'Classification of ':'Connections of ')+anchor.name});
  const defs=svgTag('defs');svg.append(defs);
  neighbors.forEach((neighbor,index)=>{
    const y=20+index*66,e=neighbor.edge,style=edgeInk(e),trunk=x2-24-(index%3)*7;
    const points='M'+(x1+6)+' '+y1+' H'+trunk+' V'+y+' H'+(x2-7);
    const line=svgTag('path',{d:points,fill:'none',stroke:style.color,'stroke-width':1.5,'stroke-dasharray':style.dash});
    if(e){
      for(const [k,v] of Object.entries({from:e.from,to:e.to,status:e.status||'observed',kind:e.type}))line.setAttribute('data-'+k,v);
      const marker=svgTag('marker',{id:'kg-marker-'+index,viewBox:'0 0 8 8',refX:'7',refY:'4',markerWidth:'6',markerHeight:'6',orient:'auto-start-reverse'});
      marker.append(svgTag('path',{d:'M1 1L7 4L1 7',fill:'none',stroke:style.color,'stroke-width':1.7}));defs.append(marker);
      const end=e.from===anchor.id?'marker-end':'marker-start';
      if(style.end)line.setAttribute(end,'url(#kg-marker-'+index+')');
      if(e.type==='equivalent_to')line.setAttribute(end==='marker-end'?'marker-start':'marker-end','url(#kg-marker-'+index+')');
      const tip=svgTag('title');tip.textContent=label(e.from)+' → '+label(e.to)+' · '+edgeKind(e);line.append(tip);
    }
    if(e){
      const a=svgTag('a',{href:'#kg-edge-'+e.id,'aria-label':'Inspect '+edgeKind(e)+' from '+label(e.from)+' to '+label(e.to)});
      const hit=line.cloneNode(false);hit.removeAttribute('marker-end');hit.removeAttribute('marker-start');hit.removeAttribute('data-from');hit.removeAttribute('data-to');hit.setAttribute('stroke','transparent');hit.setAttribute('stroke-width','12');a.append(hit,line);svg.append(a);
    }else svg.append(line);
  });
  graphNode(svg,x1,y1,anchor,true,narrow?18:24);
  neighbors.forEach((n,i)=>graphNode(svg,x2,20+i*66,n,false,narrow?22:29));
  root.append(svg);
  const legend=$('kg-legend');legend.replaceChildren();
  if(classification){legend.textContent='Lines group catalog entries by area or field.';return;}
  const labels={observed:'Observed Lean reference',suggested:'Suggested application',checked:'Checked relation or result',recorded:'Recorded relationship'};
  const categories=new Set(neighbors.map(({edge})=>edge.library?'observed':edge.application?(edge.application.status==='verified'?'checked':'suggested'):edge.status==='checked'?'checked':'recorded'));
  for(const category of categories){const item=text('span',labels[category]);item.dataset.ink=category;legend.append(item);}
  legend.append(text('span','Arrowheads point to the referenced record.'));
}
function drawClassification(title,neighbors) {
  renderMap({name:title},neighbors.slice(0,5),true);
}
function evidenceRow(e) {
  const li=text('li',''),box=text('details',''),summary=text('summary','');
  summary.append(text('span',edgeKind(e)+' · '),text('span',label(e.from)+(e.type==='related_to'?' — ':e.type==='equivalent_to'?' ↔ ':' → ')+label(e.to)));
  box.id='kg-edge-'+e.id;
  typeset(summary);box.append(summary,text('p',edgeDescription(e)));
  if(e.application){
    for(const [which,entity] of [['Result',e.application.result],['Question',e.application.question]])box.append(text('p',which+' edition · '+entity.version));
    for(const ev of e.application.evidence||[])if(ev.certificateSha256)box.append(text('p','Certificate SHA-256 · '+ev.certificateSha256));
    box.append(link('Read result evidence',applicationHref(e.application.result,'result')));
  }else if(e.library){box.append(text('p','Source · '+e.library.sourceId+' @ '+e.library.sourceRevision));
    if(e.library.fromVersion)box.append(text('p','Referencing declaration edition · '+e.library.fromVersion));
    if(e.library.toVersion)box.append(text('p','Referenced declaration edition · '+e.library.toVersion));}
  else if(e.author)box.append(text('p','Recorded by '+e.author));
  const peers=text('p','');peers.append(link('Open source node',nodeHref(e.from)),document.createTextNode(' · '),link('Open target node',nodeHref(e.to)));box.append(peers);
  li.append(box);return li;
}
function nodeHref(id) {
  const current=new URLSearchParams(location.search),next={id};
  for(const k of ['q','domain'])if(current.get(k))next[k]=current.get(k);
  return url(next);
}
function drawTopology(nodes, focus,group='all') {
  const ids=new Set(nodes.map(n=>n.id));
  const within=[...events.values(),...libraryEdges.values()].filter(e=>e.from!==e.to && ids.has(e.from)&&ids.has(e.to) && (!focus||e.from===focus||e.to===focus) && (group==='all'||relationGroup(e)===group));
  const center=focus || within[0]?.from || nodes[0]?.id;
  const adjacent=within.filter(e=>e.from===center||e.to===center);
  const seen=new Set(),neighbors=[];
  for(const e of adjacent){
    const other=e.from===center?e.to:e.from;
    if(seen.has(other))continue;
    seen.add(other);neighbors.push({id:other,name:label(other),href:nodeHref(other),edge:e});
  }
  renderMap({id:center,name:label(center)||'Index'},neighbors.slice(0,5));
  const ledger=$('kg-edges');ledger.replaceChildren(...within.map(evidenceRow));
  document.querySelector('.kg-edge-section').hidden=!within.length;
}
function pagerButton(name, fn) { const b=text('button',name);b.type='button';b.onclick=async()=>{b.disabled=true;try{await fn();}finally{b.disabled=false;}};$('kg-pager').append(b); }
function setPage(n) {const u=new URL(location);u.searchParams.set('page',n);history.pushState(null,'',u);return render();}
function resultRow(item) {
  const li=text('li',''),a=link('',item.id?nodeHref(item.id):item.href);
  const title=text('span',item.name||label(item.id));title.className='kg-item-title';typeset(title);
  const kind=text('span',item.kind || (item.id?'Indexed node':'Classification'));kind.className='kg-kind';
  const meta=text('span',item.detail || '');meta.className='kg-row-meta';
  const go=text('span','↗');go.setAttribute('aria-hidden','true');go.className='kg-go';
  a.append(kind,title);if(item.detail)a.append(meta);a.append(go);li.append(a);
  if(item.edge){
    const inspect=link('Inspect relation','#kg-edge-'+item.edge.id);
    inspect.className='kg-row-inspect';inspect.setAttribute('aria-label','Inspect relationship with '+item.name);
    li.append(inspect);
  }
  return li;
}
function filters(state) {
  const bar=$('kg-filters');bar.replaceChildren();
  for(const [key,name] of [['all','Everything'],['library','Lean declarations'],['catalog','Catalog questions'],['community','Community']]){
    const a=link(name,url({q:state.get('q'),...(key==='all'?{}:{domain:key})}));
    a.setAttribute('aria-current',String(key===(state.get('domain')||'all')));bar.append(a);
  }
}
async function show(title, info, entries, actions, crumbs, state, more, topology=false, focus=null) {
  const stamp=generation,search=Boolean(state.get('q')&&!focus),libraryIndex=!search&&!focus&&state.get('view')==='library',mode=search?'search':focus?'node':libraryIndex?'index':'browse';
  const group=focus?(state.get('relation')||'all'):'all';
  const allEntries=entries;
  if(focus && group!=='all')entries=entries.filter(item=>item.edge && relationGroup(item.edge)===group);
  const max=Math.max(0,Math.ceil(entries.length/limit)-1),page=Math.min(max,Math.max(0,Math.floor(Number(state.get('page'))||0)));
  const visible=entries.slice(page*limit,(page+1)*limit);
  if(topology)await hydrate(visible.map(n=>n.id));
  if(stamp!==generation)return;
  const work=document.querySelector('.kg-work');work.dataset.mode=mode;work.setAttribute('aria-busy','false');
  $('kg-heading').textContent=title;typeset($('kg-heading'));$('kg-context').textContent=info;
  $('kg-record-kind').textContent=search?'Search index':focus?'Selected node':state.get('view')==='library'?'Formal library':state.get('view')==='community'?'Community index':'Catalog classification';
  if(focus && state.get('q'))crumbs=[['Search: '+state.get('q'),{q:state.get('q'),...(state.get('domain')?{domain:state.get('domain')}:{})}],...crumbs];
  $('kg-path').replaceChildren(...crumbs.map(([name,params])=>link(name,url(params))));
  $('kg-actions').replaceChildren(...actions.map(([name,href])=>{
    if(state.get('q') && (href.startsWith('../problems/?') || href.startsWith('../contribute/?'))){
      const contextual=new URL(href,location.href);
      contextual.searchParams.set('q',state.get('q'));if(state.get('domain'))contextual.searchParams.set('domain',state.get('domain'));
      return link(name,contextual.href);
    }
    return link(name,href);
  }));
  const bar=$('kg-filters');bar.hidden=true;bar.replaceChildren();
  if(search){bar.hidden=false;filters(state);}
  else if(focus && allEntries.length){
    const counts=new Map();
    for(const item of allEntries)if(item.edge){const type=relationGroup(item.edge);counts.set(type,1+(counts.get(type)||0));}
    if(counts.size>1 || group!=='all'){
      bar.hidden=false;
      for(const [type,count] of [['all',allEntries.length],...counts]){
        const next=new URLSearchParams(state);next.delete('page');if(type==='all')next.delete('relation');else next.set('relation',type);
        const a=link((groupNames[type]||type)+' · '+count,'?'+next);
        a.setAttribute('aria-current',String(type===group));bar.append(a);
      }
    }
  }
  $('kg-register-heading').textContent=search?'Search results':focus?'Connected records':state.get('view')==='library'?'Declarations':state.get('view')==='community'?'Community records':state.get('sub')?'Questions':state.get('area')?'Fields':'Mathematical areas';
  $('kg-plot-heading').textContent=focus?'Neighborhood':topology?'Connected on this page':'Classification map';
  $('kg-counter').textContent=entries.length?(page*limit+1)+'–'+(page*limit+visible.length)+' of '+entries.length+(more?' +':''):'0 records';
  $('kg-list').replaceChildren(...visible.map(resultRow));
  if(!visible.length)$('kg-list').append(Object.assign(text('li',search?'No matches in this index. Try a shorter name or another domain.':focus?'No connected records indexed for this node.':'No records in this view.'),{className:'kg-empty'}));
  $('kg-pager').replaceChildren();
  if(page>0)pagerButton('Previous',()=>setPage(page-1));
  if(page<max)pagerButton('Next',()=>setPage(page+1));
  if(more && page>=max)pagerButton(search?'Load more matches':'Load more connections',async()=>{await more();await render();});
  $('kg-edges').replaceChildren();document.querySelector('.kg-edge-section').hidden=true;
  if(search || libraryIndex)return;
  if(topology)drawTopology(focus?[entry(label(focus),{id:focus}),...visible.filter(n=>n.id!==focus)]:visible,focus,group);
  else drawClassification(title,visible);
}
function edgesFor(id) {
  const out=[],seen=new Set();
  const ordered=[...events.values(),...libraryEdges.values()].sort((a,b)=>(a.application?1:0)-(b.application?1:0) || (b.application?.score||0)-(a.application?.score||0));
  for(const e of ordered) {
    if(!e.to || (e.from!==id && e.to!==id))continue;
    const inbound=e.to===id, other=inbound?e.from:e.to;
    const key=other+'#'+relationGroup(e);if(seen.has(key))continue;seen.add(key);
    out.push({...entry(label(other),{id:other},inbound?'Points to this node':'Referenced by this node',true,inbound),kind:edgeKind(e),edge:e});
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
  $('kg-evidence').replaceChildren();document.querySelector('.kg-work').setAttribute('aria-busy','true');
  const id=canonical(state.get('id')||''), query=state.get('q')?.trim()||'', live=state.get('view')==='community';
  let area=state.get('area'),sub=state.get('sub');
  if(area&&!areas.has(area))area=[...areas.keys()].find(a=>slug(a)===area)||area;
  if(area&&sub&&!subareas.has(JSON.stringify([area,sub])))sub=(areas.get(area)||[]).find(s=>slug(s)===sub)||sub;
  const base=[['All indexed areas',{}]], community=[['Community',{view:'community'}]];
  $('kg-query').value=query;
  if ((live || (id && !id.startsWith('lean-'))) && !events.size && cursor===null)await loadGraph();
  if(live && !applicationPages.has('*'))await loadApplicationGraph();
  if(stamp!==generation)return;
  $('mode-catalog').setAttribute('aria-current',String(!query&&!live&&!id&&state.get('view')!=='library'));$('mode-community').setAttribute('aria-current',String(live));$('mode-library').setAttribute('aria-current',String(state.get('view')==='library'));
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
      const t=text('div','');t.className='kg-evidence-type';t.append(Object.assign(text('span','Elaborated type'),{className:'kg-evidence-kind'}),text('pre',entity.typeText||'The external declaration’s type is outside this sample.'));$('kg-evidence').append(t);
      const details=text('details','');details.append(text('summary','Source revision and node ID'),text('p',(entity.external?'External endpoint outside the sampled declarations. ':'')+(entity.sourceId||entity.environmentProject||'Unknown project')+' @ '+(entity.sourceRevision||entity.environmentRevision||'Unknown revision')+' · '+(entity.toolchain||'')+(entity.external?' · Scope is the compiled environment; the external declaration revision is unknown.':'')),text('pre','Node '+id+'\n'+(entity.source?.path||entity.module||'')));$('kg-evidence').append(details);
      actions.push(['Library sample',url({view:'library'})]);
    }
    const indexed=node?.area?[node.area,node.subarea,node.status||node.catalogStatus].filter(Boolean).join(' / '):receipt?[receipt.kind,receipt.status,receipt.author].filter(Boolean).join(' · '):entity?.origin==='library'?[entity.kind,entity.module].filter(Boolean).join(' · '):entity?'Indexed catalog result':'No record was found for this identifier.';
    if(entity?.origin!=='library'){const ident=text('details','');ident.append(text('summary','Node identifier'),text('pre',id));$('kg-evidence').append(ident);}
    return show(label(id),indexed,rows,actions,node?.area?[...base,[node.area,{area:node.area}]]:entity?.origin==='library'?[['Library sample',{view:'library'}]]:community,state,(childPages.get(id)||applicationPages.get(id)||moreLibrary)?async()=>{if(childPages.get(id))await loadChildren(id);if(applicationPages.get(id))await loadApplicationGraph(id);if(moreLibrary)await loadLibraryNode(id,true);}:false,true,id);
  }
  if(state.get('view')==='library'){
    try{if(libraryCursor===undefined)await loadLibraryList();}catch(e){$('kg-feedback').textContent=e.message;}
    const declarations=[...libraryNodes.values()].filter(d=>!d.external).sort((a,b)=>a.qualifiedName.localeCompare(b.qualifiedName));
    const entries=declarations.map(d=>({...entry(d.qualifiedName,{id:d.id},d.module),kind:d.kind}));
    return show('Lean declarations',(libraryMeta?.count||declarations.length)+' indexed declarations · '+(libraryMeta?.edgeCount||0)+' observed direct references in this library sample.',entries,[],[['Knowledge graph',{}]],state,libraryCursor?loadLibraryList:false);

  }
  if(query){
    const domain=['catalog','community','library'].includes(state.get('domain'))?state.get('domain'):'all';
    const key=JSON.stringify([query,domain]);
    const search=async next=>{
      const {searchKnowledge}=await import('./knowledge-search.js');
      const results=await searchKnowledge(query,{catalog,api,domain,cursor:next});
      searches.set(key,results);
      return results;
    };
    let results;
    try{results=searches.get(key)||await search(null);}catch(error){if(stamp===generation)$('kg-feedback').textContent=error.message;results={items:[],warnings:[]};}
    if(stamp!==generation)return;
    $('kg-feedback').textContent=(results.warnings||[]).join(' ');
    const labels={catalog:'Catalog',community:'Community',library:'Lean'};
    const rows=results.items.map(hit=>{
      const kind=hit.kind==='problem'?'Question':hit.kind;
      return {...entry(hit.title,{id:hit.id},hit.detail),kind:[labels[hit.domain],kind].filter(Boolean).join(' · ')};
    });
    return show('“'+query+'”',rows.length+' '+(rows.length===1?'match':'matches')+' in the selected index'+(results.cursor?' so far.':'.'),rows,[],[['Knowledge graph',{}]],state,results.cursor?()=>search(results.cursor):false);
  }
  if(live){
    const byId=new Map();
    for(const e of events.values())for(const id of [e.from,e.to].filter(Boolean))if(!byId.has(id))byId.set(id,entry(label(id),{id},id===e.from?edgeDescription(e):'Connected node',true));
    return show('Community work',byId.size+' loaded questions and contributions. Select a record to inspect its direct relationships.',[...byId.values()],[['Open a question','../contribute/?kind=problem']],community,state,(cursor!=null||applicationPages.get('*')!=null)?async()=>{if(cursor!=null)await loadGraph();if(applicationPages.get('*')!=null)await loadApplicationGraph();}:false,true);
  }
  if(area && sub){
    const group=subareas.get(JSON.stringify([area,sub]))||[];
    return show(sub,group.length+' questions indexed in this field.',group.map(p=>entry(p.title,{id:p.id},p.id+' · '+p.status)),[],[...base,[area,{area:slug(area)}]],state,false);
  }
  if(area){
    const group=areas.get(area)||[];
    return show(area,group.length+' fields in the current catalog.',group.map(s=>entry(s,{area:slug(area),sub:slug(s)},subareas.get(JSON.stringify([area,s])).length+' questions')),[],base,state,false);
  }
  return show('Explore by area','Choose a field to reach its indexed questions.',[...areas].sort(([a],[b])=>a.localeCompare(b)).map(([a,children])=>({...entry(a,{area:slug(a)},children.length+' fields'),kind:'Area'})),[],base,state,false);
}
function navigate(next){
  const destination=new URL(next,location.href);
  history.pushState(null,'',destination);
  $('kg-feedback').textContent='Loading…';
  render().catch(error=>{$('kg-feedback').textContent=error.message;document.querySelector('.kg-work').setAttribute('aria-busy','false');});
}
$('atlas').addEventListener('click',event=>{
  const a=event.target.closest('a');
  if(!a || event.defaultPrevented || event.metaKey || event.ctrlKey || event.shiftKey || event.altKey || event.button!==0)return;
  const href=a.getAttribute('href');
  if(href?.startsWith('#kg-edge-')){
    const box=document.getElementById(href.slice(1));if(!box)return;
    event.preventDefault();box.open=true;box.scrollIntoView({block:'center'});box.querySelector('summary')?.focus({preventScroll:true});return;
  }
  if(!href?.startsWith('?'))return;
  event.preventDefault();navigate(href);
});
$('kg-search').onsubmit=e=>{e.preventDefault();const q=$('kg-query').value.trim();navigate(q?url({q}):'?');};
window.addEventListener('popstate',()=>render());
try {
  const data=await read('../api/problems.json');
  for(const p of data.problems){catalog.set(p.id,p);const a=p.area||'Unclassified',s=p.subarea||'General';if(!areas.has(a))areas.set(a,[]);const key=JSON.stringify([a,s]);if(!subareas.has(key))areas.get(a).push(s);addTo(subareas,key,p);}
  $('kg-coverage').textContent=data.problems.length.toLocaleString('en')+' catalog questions · '+areas.size+' areas';
  await render();
} catch(e) {$('kg-feedback').textContent=e.message;}
