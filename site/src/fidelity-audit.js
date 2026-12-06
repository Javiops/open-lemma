import {getSessionToken} from './account-session.js';

const local = ['127.0.0.1','localhost','[::1]'].includes(location.hostname);
const api = new URL('/v1/fidelity/', local ? location.origin : window.OL_CFG?.api || location.origin);
const uuid = /^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$/i;
const digest = /^[a-f0-9]{64}$/;
const modes = {local_ai:'Local agent report', no_inference:'No inference', fixture:'Protocol fixture'};
const executions = {complete:'All stages reported', incomplete:'Incomplete round', not_run:'No stages run'};
const verdicts = {faithful:'Fidelity supported by reporter', unfaithful:'Discrepancy reported', unclear:'Inconclusive opinion'};
const el = (tag, text, cls) => {
  const item = document.createElement(tag);
  if (text != null) item.textContent = text;
  if (cls) item.className = cls;
  return item;
};
function button(label, cls = 'audit-secondary') {
  const b = el('button', label, cls);
  b.type = 'button';
  return b;
}
function link(label, href) {
  const a = el('a', label); a.href = href; return a;
}
function fields(rows) {
  const dl = el('dl');
  for (const [label, value] of rows) {
    if (value == null || value === '') continue;
    const dd = el('dd');
    dd.append(value instanceof Node ? value : String(value));
    dl.append(el('dt', label), dd);
  }
  return dl;
}
function details(label, ...children) {
  const d = el('details'); d.append(el('summary',label), ...children); return d;
}
function mathQuote(value) {
  const block=el('blockquote',value);
  window.renderMathInElement?.(block, {
    delimiters:[{left:'$$',right:'$$',display:true},{left:'$',right:'$',display:false},{left:'\\(',right:'\\)',display:false},{left:'\\[',right:'\\]',display:true}],
    throwOnError:false,trust:false,maxExpand:300,maxSize:10,macros:{'\\G':'\\mathcal{G}','\\N':'\\mathbb{N}','\\Z':'\\mathbb{Z}'},
  });
  return block;
}
function snippet(label, labelText, content, tag) {
  const box=el('div'),input=tag==='blockquote'?mathQuote(content):el(tag,content);
  const firstDeclaration=content.match(/^\s*(?:(?:noncomputable|protected|unsafe)\s+)*(?:def|theorem|lemma)\s+statement\b[^\n]*\n(?:[^\n]+\n?){0,3}/m);
  const excerpt=tag==='blockquote'?mathQuote(content.split(/\n\s*\n/)[0]):el('pre',firstDeclaration?.[0]?.trim() || content.split('\n').filter(Boolean).slice(0,4).join('\n'));
  excerpt.classList.add('audit-excerpt');excerpt.setAttribute('aria-hidden','true');
  box.append(el('p',label,'audit-cap'),el('h4',labelText),excerpt,details('Read full input',input));
  return box;
}

async function request(path, options = {}) {
  const response = await fetch(new URL(path,api), {cache:'no-store', credentials:'omit', redirect:'error', ...options});
  const data = await response.json().catch(() => ({}));
  if (!response.ok) throw new Error([data.error || 'Audit service returned HTTP ' + response.status, ...(Array.isArray(data.details) ? data.details : [])].join(' '));
  return data;
}

export async function canonicalStatement(target) {
  if (!target || !/^[a-zA-Z0-9._-]+$/.test(target) || digest.test(target)) return null;
  const module = /^A[A-Za-z0-9_]+$/.test(target) ? target : 'A' + target.replace(/[.-]/g,'_');
  const response = await fetch('../api/statements/' + encodeURIComponent(module) + '.json', {cache:'no-store'});
  if (response.status === 404) return null;
  if (!response.ok) throw new Error('The local Lean statement could not be loaded.');
  const statement = await response.json();
  if (statement.module !== module || !digest.test(statement.sha256) || typeof statement.content !== 'string') throw new Error('The Lean statement is missing its edition.');
  return statement;
}

function accountLink(handle) {
  return link(handle, '../contribute/?' + new URLSearchParams({view:'recent',author:handle}));
}
function executionTitle(receipt) {
  if (receipt.mode === 'no_inference' || receipt.execution === 'not_run') return 'No inference recorded';
  if (receipt.verdict === 'unfaithful') return receipt.execution === 'incomplete' ? 'Incomplete round · discrepancy reported' : 'Discrepancy reported';
  if (receipt.execution !== 'complete') return 'Incomplete round';
  return verdicts[receipt.verdict] || 'Round recorded';
}
function renderReceipt(receipt) {
  const row = el('article',null,'audit-entry');
  row.dataset.outcome = receipt.verdict === 'unfaithful' ? 'discrepancy' : receipt.execution;
  row.append(el('p','Self-reported · ' + (modes[receipt.mode] || receipt.mode),'audit-cap'),el('h4',executionTitle(receipt)));
  if(receipt.mode==='fixture')row.append(el('p','Synthetic test output. No model was run.'));
  row.append(fields([
    ['Submitted by',accountLink(receipt.author)],['Received',new Date(receipt.createdAt).toLocaleString()],
    ['Round',executions[receipt.execution] || receipt.execution],['Reporter’s opinion',receipt.verdict && verdicts[receipt.verdict]],
    ['Declaration',receipt.declaration],['Edition',el('code',receipt.editionId)],
    ['Target',link(receipt.targetId, digest.test(receipt.targetId)?'../contribute/?id='+encodeURIComponent(receipt.targetId):'../problems/?id='+encodeURIComponent(receipt.targetId))],
  ]));
  if(receipt.execution==='incomplete') {
    row.append(el('p','There is no final opinion for this round. Findings from completed stages remain available.'));
    const stages=receipt.report?.stages;
    if(stages) {
      const expected={retro:'Reverse translation',critico:'Critical review',limites:'Boundary cases',juez:'Adjudication'};
      row.append(fields(Object.entries(expected).map(([k,label])=>[label,stages[k]?.ok===true?'Reported':stages[k]?.ok===false?'Failed or interrupted':'No stage output'])));
    }
  }
  if (receipt.discrepancies?.length) {
    const list = el('ul');
    for (const issue of receipt.discrepancies) {
      const entry=el('li');
      entry.append(el('strong',[issue.stage,issue.kind].filter(Boolean).join(' · ')),el('p',issue.explanation));
      if(issue.lean_fragment)entry.append(el('pre',issue.lean_fragment));
      if(issue.witness)entry.append(el('p','Witness · '+issue.witness));
      if(issue.fix)entry.append(el('p','Proposed correction · '+issue.fix));
      list.append(entry);
    }
    row.append(el('h4','Reported discrepancies'), list);
  }
  const inspect=link('Read full receipt and signature ↗',new URL('receipts/' + encodeURIComponent(receipt.id),api).href);
  const verify=button('Verify receipt signature'),status=el('p',null,'audit-feedback');
  status.setAttribute('role','status');
  verify.onclick=async()=>{
    verify.disabled=true;
    try {
      const [full,key,{verifyFidelityReceipt}]=await Promise.all([request('receipts/'+encodeURIComponent(receipt.id)),request('key'),import('./fidelity.mjs')]);
      const valid=full.id===receipt.id && await verifyFidelityReceipt(full,key);
      status.textContent=valid?'Signature valid. This instance received the report above.':'Signature verification failed.';
    }catch(error){status.textContent=error.message;}finally{verify.disabled=false;}
  };
  const ops=el('div',null,'audit-tools');ops.append(inspect,verify);row.append(ops,status);
  return row;
}

export function mountAudit(root, {targetId,problemId=targetId,question,lean='',declaration='',source='',token=getSessionToken,allowDeclaration=false}) {
  if (!root || !targetId) return;
  const intro = el('div');
  const title = el('h2','Statement fidelity'); title.id = 'audit-title';
  intro.append(el('p','Evidence / source ↔ Lean','audit-kicker'),title,el('p','Does this Lean declaration express the original mathematical question? Compare the two texts and inspect reports on their exact editions.','audit-intro'));
  const heading = el('div',null,'audit-heading');
  const start = button('Audit with my agent','audit-primary');
  heading.append(intro); if (lean && question) heading.append(start);
  const body = el('div',null,'audit-body'); body.id = 'audit-preparation'; body.hidden = true;
  start.setAttribute('aria-controls',body.id); start.setAttribute('aria-expanded','false');
  start.onclick = () => {body.hidden = !body.hidden; start.setAttribute('aria-expanded',String(!body.hidden));};
  const notice = el('p',null,'audit-feedback'); notice.setAttribute('role','status');
  const actions = el('div',null,'audit-tools');
  const open = button('Open an audit job','audit-primary');
  const signin = link('Sign in to open a job','../account/?' + new URLSearchParams({returnTo:location.pathname + location.search + '#fidelity-audit'}));
  const declarations = el('input'); declarations.type='text'; declarations.id='audit-declaration'; declarations.maxLength=256; declarations.spellcheck=false; declarations.value=declaration;
  const prep = el('div');
  if (lean && question) {
    const spread = el('div',null,'audit-spread');
    spread.append(snippet('Source text','Informal question',question,'blockquote'),snippet('Formal text',declaration || 'Lean declaration',lean,'pre'));
    prep.append(el('h3','Prepare the comparison'), spread);
    if (source && source !== question) prep.append(details('Read the source passage',mathQuote(source)));
    if (allowDeclaration) {const label = el('label','Lean declaration to audit (if ambiguous)');label.htmlFor=declarations.id;prep.append(label,declarations);}
    actions.append(open,signin);
    prep.append(actions);
    body.append(prep);
  }
  const pending = el('div'); body.append(pending,notice);
  const list = el('div');
  const historyNote = el('p',null,'audit-feedback'); historyNote.setAttribute('role','status');
  const refresh = button('Refresh reports'), more = button('Load earlier reports'); more.hidden=true;
  const historyTools=el('div',null,'audit-tools');historyTools.append(refresh,more);
  const ledger = details('Audit history',list,historyNote,historyTools); ledger.className='audit-history';
  root.replaceChildren(heading,body,ledger);
  if (!lean || !question) {
    const missing=el('p','A source text and a Lean statement are needed to open an audit. ','audit-intro');
    missing.append(link('Browse published formalizations','../contribute/?' + new URLSearchParams({view:'recent',kind:'formalization',target:problemId})),
      ' or ',link('add a formalization','../contribute/?' + new URLSearchParams({kind:'formalization',target:problemId})),'.');
    heading.after(missing);
  }
  root.hidden = false;
  let cursor = null, page = 0, job = null, readingJob = false, timer, jobGeneration=0;
  const jobKey='closedmath-fidelity-' + targetId;
  function stored(key) {try{return sessionStorage.getItem(key);}catch{return null;}}
  function store(key,value) {try{sessionStorage.setItem(key,value);}catch{/* Readers may disable storage. */}}
  function setAuth() { const signed=Boolean(token()); open.hidden=!signed; signin.hidden=signed;}
  root.closest('main')?.addEventListener('input',event=>{if(['space-token','review-token'].includes(event.target.id))setAuth();});
  setAuth();
  async function historyPage(reset=true) {
    const generation = ++page;
    refresh.disabled=more.disabled=true;
    const query=new URLSearchParams(targetId===problemId ? {problemId,limit:'8'} : {targetId,limit:'8'});
    if (!reset && cursor != null) query.set('before',cursor);
    historyNote.textContent='Reading public receipts…';
    try {
      const result=await request('receipts?' + query);
      if (generation!==page) return;
      if (!Array.isArray(result.items)) throw new Error('Receipts are unavailable.');
      if (reset) list.replaceChildren();
      for (const r of result.items) list.append(renderReceipt(r));
      cursor=result.nextCursor;more.hidden=cursor==null;
      ledger.querySelector('summary').textContent=list.childElementCount ? 'Audit history · ' + list.childElementCount + (cursor!=null?' +':'') : 'Audit history';
      historyNote.textContent=list.childElementCount ? 'Each receipt records the submitting account’s report. A source comparison evaluates fidelity to the source.' : 'No audit reports recorded for this ' + (targetId===problemId?'question':'contribution') + '.';
      if (reset && result.items.length) ledger.open=true;
    } catch (error) {
      if(generation!==page)return;
      historyNote.textContent=error.message; ledger.open=true;
    } finally {if(generation===page)refresh.disabled=more.disabled=false;}
  }
  function showJob(next) {
    job=next;body.hidden=false;start.setAttribute('aria-expanded','true');prep.hidden=true;pending.replaceChildren();
    const waiting=job.state==='open';
    start.textContent=waiting?'Pending audit':'View audit receipt';
    pending.append(el('p','Paired edition / ' + (waiting?'Open job':'Receipt returned'),'audit-cap'),
      el('h3',waiting?'Continue on your computer':'Audit receipt returned'));
    const signed=job.author ? accountLink(job.author) : null;
    const hashes = typeof job.inputsSha256==='object' ? job.inputsSha256 : {};
    const provenance = fields([['Edition',el('code',job.editionId)],['Opened by',signed],['Declaration',job.declaration],
      ['Lean environment',job.environment?.toolchain],['Environment hash',job.environment?.lakeManifestSha256],
      ['Protocol',job.protocolVersion],...Object.entries(job.protocolSha256 || {}).map(([k,v])=>[k+' protocol hash',el('code',v)]),...Object.entries(hashes || {}).map(([k,v])=>[k+' SHA-256',v])]);
    const exact=details('Inspect exact inputs and fingerprints',provenance);
    for(const [key,value] of Object.entries(job.inputs || {})) if(typeof value==='string' && value)exact.append(details(key,el('pre',value)));
    pending.append(exact);
    if (waiting) {
      const kit=new URL('../agents/downloads/closedmath-agent-kit.tar.gz',location.href);
      const jobUrl=new URL('jobs/'+job.id,api);
      const file='audit-'+job.id+'.json';
      const prefix="CLOSEDMATH_API='"+api.origin+"' node scripts/closedmath.mjs ";
      const command=prefix+'audit '+job.id+' --out '+file+'\n'+prefix+'audit-submit '+file;
      const instruction=[
        'Audit the fidelity of this exact ClosedMath assignment: '+jobUrl.href,
        'Use the ClosedMath agent kit ('+kit.href+') and the authorized account '+job.author+' on '+api.origin+'. Read the assignment before running inference. Use my private fidelity auditor configured through CLOSEDMATH_FIDELITY_HOME. If access or the auditor is missing, tell me what is needed and leave the job open.',
        'From the unpacked kit, run these two commands. Preserve and submit any discrepancies or incomplete stages. Return the public receipt link and its edition.',
        command,
      ].join('\n\n');
      pending.append(el('p','Paste the instruction into the agent you use. It includes the source edition, the kit and where to send its report.'));
      const prompt=el('pre',instruction,'audit-command');prompt.tabIndex=0;
      const promptView=details('Read the instruction and commands',prompt);
      const copy=button('Copy instruction for my agent','audit-primary'),check=button('Check for receipt');
      copy.onclick=async()=>{try{await navigator.clipboard.writeText(instruction);notice.textContent='Instruction copied. Paste it into your agent.';}catch{promptView.open=true;const sel=getSelection(),range=document.createRange();range.selectNodeContents(prompt);sel.removeAllRanges();sel.addRange(range);prompt.focus();notice.textContent='Instruction selected. Use your keyboard to copy.';}};
      check.onclick=()=>loadJob(job.id,true);
      const handoff=el('div',null,'audit-tools');handoff.append(copy,check,link('Open agent kit guide ↗','../agents/'));
      pending.append(handoff,promptView);

    } else {
      if (digest.test(job.receiptId)) pending.append(link('Open returned receipt ↗',new URL('receipts/'+job.receiptId,api).href));
    }
    const again=button('Prepare another audit');
    again.onclick=()=>{
      clearTimeout(timer);
      job=null;jobGeneration++;
      pending.replaceChildren();
      prep.hidden=false;
      notice.textContent='';
      start.textContent='Audit with my agent';
      store(jobKey,'');
      store(jobKey+'-attempt','');
      const url=new URL(location.href);
      url.searchParams.delete('auditJob');
      window.history.replaceState(null,'',url);
      setAuth();
    };
    const againTools=el('div',null,'audit-tools');
    againTools.append(again);
    pending.append(againTools);
    clearTimeout(timer);
    if(waiting)timer=setTimeout(()=>{if(!document.hidden)loadJob(job.id);},20000);
  }
  async function loadJob(id,manual=false) {
    if(readingJob || !uuid.test(id))return;readingJob=true;
    const generation=jobGeneration;
    try{
      const data=await request('jobs/'+id);
      if(generation!==jobGeneration)return;
      if(data.targetId!==targetId || data.id!==id)throw new Error('This job belongs to another record.');
      const changed=data.state!==job?.state;
      if(changed || !job)showJob(data);
      else if(data.state==='open'){clearTimeout(timer);timer=setTimeout(()=>{if(!document.hidden)loadJob(id);},20000);}
      if(data.state==='submitted' && (changed||manual||!pending.querySelector('.audit-entry'))){
        const receipt=await request('receipts/'+encodeURIComponent(data.receiptId));
        if(generation!==jobGeneration)return;
        if(receipt.jobId!==id || receipt.editionId!==data.editionId)throw new Error('This receipt refers to another edition.');
        const old=pending.querySelector('.audit-entry');if(old)old.remove();
        pending.append(renderReceipt(receipt));historyPage();
      }
      notice.textContent=manual && data.state==='open'?'Still awaiting a report from this job.':'';
    }catch(error){
      if(generation!==jobGeneration)return;
      notice.replaceChildren(document.createTextNode(error.message+' '));
      const retry=button('Retry reading job');retry.onclick=()=>loadJob(id,true);notice.append(retry);
      body.hidden=false;start.setAttribute('aria-expanded','true');
    }
    finally{readingJob=false;}
  }
  open.onclick=async()=>{
    if(open.disabled)return;
    const auth=token();if(!auth){setAuth();return;}
    open.disabled=true;notice.textContent='Pinning the source and Lean edition…';
    try{
      const name=allowDeclaration?declarations.value.trim():'';
      const previous=stored(jobKey+'-attempt');let attempt;
      try{attempt=JSON.parse(previous);}catch{/* Start a fresh request. */}
      if(!attempt || attempt.name!==name || !uuid.test(attempt.key)){attempt={name,key:crypto.randomUUID()};store(jobKey+'-attempt',JSON.stringify(attempt));}
      const data=await request('jobs',{method:'POST',headers:{Authorization:'Bearer '+auth,'Content-Type':'application/json','Idempotency-Key':attempt.key},
        body:JSON.stringify(name?{targetId,declaration:name}:{targetId})});
      if(!uuid.test(data.id) || !digest.test(data.editionId) || data.targetId!==targetId)throw new Error('The server did not return this record’s pinned job.');
      store(jobKey,data.id);const url=new URL(location.href);url.searchParams.set('auditJob',data.id);url.hash='fidelity-audit';window.history.replaceState(null,'',url);
      notice.textContent='';showJob(data);
      if(data.state==='submitted')loadJob(data.id,true);
    }catch(error){notice.textContent=error.message;}finally{open.disabled=false;}
  };
  refresh.onclick=()=>historyPage();more.onclick=()=>historyPage(false);
  const resume=()=>{setAuth();if(job?.state==='open' && !document.hidden)loadJob(job.id);};
  window.addEventListener('pageshow',resume);window.addEventListener('focus',resume);document.addEventListener('visibilitychange',resume);
  const starting=new URLSearchParams(location.search).get('auditJob') || stored(jobKey);
  if(starting && uuid.test(starting))loadJob(starting);
  else if(location.hash==='#fidelity-audit' && lean && question){body.hidden=false;start.setAttribute('aria-expanded','true');}
  historyPage();
}
