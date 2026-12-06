import {graphReturnHref} from './knowledge-search.js';
import {canonicalStatement, mountAudit} from './fidelity-audit.js';
import { applicationHref, isApplicationResult, loadMatchEntity, mountApplications } from './application-links.js';
import { CONTRIBUTION_KINDS, MAX_MANIFEST_BYTES, validateManifest } from './contributions.mjs';
import { describeEdition, describeTrust } from './trust.mjs';
import { getValidationPolicy } from './validation-policy.mjs';
import { mountReader, renderSource, reviewableKinds } from './review-result.js';

const $ = (id) => document.getElementById(id);
const esc = window.OL.esc;
const local = ['localhost', '127.0.0.1', '[::1]'].includes(location.hostname);
const api = new URL('/v1/contributions', local ? location.origin : window.OL_CFG.api || location.origin);
const params = new URLSearchParams(location.search);
const session = await import('./account-session.js').catch(() => null);
if (session?.getSessionToken()) {
  for (const [field, group] of [['review-token', 'review-account']]) {
    $(field).value = session.getSessionToken();
    $(group).open = false;
    $(group).querySelector('summary').textContent = 'Publishing as ' + session.getSessionHandle();
  }
}
const typeLabels = {
  problem: 'Open problem', prior_work: 'Prior work', attempt: 'Research attempt',
  formalization: 'Formalization', equivalence: 'Equivalence', proof: 'Proof',
  refutation: 'Refutation', partial: 'Partial result', lemma: 'Lemma', edge: 'Relation',
  definition: 'Definition', review: 'Reviewer assessment', challenge: 'Challenge',
  comment: 'Comment', vote: 'Interest vote',
};
const summaryLabels = {
  problem: 'Question or conjecture', prior_work: 'Earlier result and its relevance',
  attempt: 'Method, inputs and outcome', formalization: 'Scope of the formal statement',
  equivalence: 'Statements being compared', proof: 'Claim proved', refutation: 'Claim refuted and witness',
  partial: 'Subcase and remaining question', lemma: 'Lemma and its use', edge: 'Relationship and endpoints',
  definition: 'Meaning and dependencies', review: 'Review and reasoning', challenge: 'Discrepancy and evidence',
  comment: 'Comment', vote: 'Reason for prioritizing this problem',
};
const fileNames = { formalization: 'Statement.lean', equivalence: 'Equivalence.lean', proof: 'Solution.lean', refutation: 'Solution.lean' };
const statusLabels = {pending: 'Awaiting Lean check', declared: 'Declared', checked: 'Formal result checked', failed: 'Lean check failed'};
const sourceKinds = ['problem', 'prior_work', 'formalization'];
const formalKinds = ['partial', 'lemma', 'edge', 'definition'];
const detailHref = (id) => '?id=' + encodeURIComponent(id);
const feedHref = (filter, value) => '?view=recent&' + filter + '=' + encodeURIComponent(value);
const authorLink = (author) => '<a href="' + feedHref('author', author) + '">' + esc(author) + '</a>';
const targetLink = (target) => '<a href="' + feedHref('target', target) + '">' + esc(target) + '</a>';

function publishedTime(timestamp) {
  const date = new Date(timestamp);
  if (!Number.isFinite(date.getTime())) return '';
  const label = date.toLocaleString('en', {dateStyle: 'medium', timeStyle: 'short'});
  return '<time datetime="' + esc(timestamp) + '">' + esc(label) + '</time>';
}

async function request(url, options = {}) {
  const response = await fetch(url, { cache: 'no-store', credentials: 'omit', redirect: 'error', ...options });
  const result = await response.json().catch(() => ({}));
  if (!response.ok) {
    const err = new Error(result.error || 'The service returned HTTP ' + response.status + '.');
    err.status = response.status;
    err.details = Array.isArray(result.details) ? result.details : [];
    err.recordId = result.id;
    throw err;
  }
  return result;
}

function readManifest() {
  return {
    schemaVersion: 1, kind: $('kind').value, title: $('title').value.trim(), summary: $('summary').value.trim(),
    source: { url: $('source-url').value.trim(), quote: $('quote').value.trim() },
    target: $('target').dataset.selected ?? $('target').value.trim(),
    ...($('kind').value === 'problem' && $('problem-origin').value === 'original' ? {origin:'original'} : {}),
    files: [...$('file-editors').children].map((row) => ({
      name: row.querySelector('input').value.trim(), content: row.querySelector('textarea').value,
    })),
  };
}

function fileList(files) {
  return files.map((file) => '<details class="source"><summary>' + esc(file.name || 'Unnamed file') +
    '</summary><pre>' + esc(file.content) + '</pre></details>').join('');
}

function evidence(manifest, linkTarget = false) {
  let link = '';
  try {
    const url = new URL(manifest.source.url);
    if (['https:', 'http:'].includes(url.protocol) && !url.username && !url.password) link = '<a href="' + esc(url.href) + '" rel="noopener noreferrer" target="_blank">Open source ↗</a>';
  } catch { /* An incomplete draft can contain a partial URL. */ }
  return '<p class="meta">' + esc(typeLabels[manifest.kind]) + (manifest.target ? ' · ' + (linkTarget ? targetLink(manifest.target) : esc(manifest.target)) : '') +
    '</p><h3>' + esc(manifest.title || 'Untitled contribution') + '</h3><p class="submission-summary">' +
    esc(manifest.summary) + '</p>' + (manifest.source.quote ? '<blockquote>' + esc(manifest.source.quote) + '</blockquote>' : '') +
    link + fileList(manifest.files);
}

function preview() {
  if ($('draft-preview').open) $('preview').innerHTML = evidence(readManifest(), true);
}

function showError(el, error) {
  el.replaceChildren();
  [error.message, ...(error.details || [])].forEach(message => {
    const p = document.createElement('span'); p.textContent = message; el.append(p, document.createElement('br'));
  });
  if (error.recordId) {
    const link = document.createElement('a'); link.href = detailHref(error.recordId); link.textContent = 'Open the saved submission'; el.append(link);
  }
}

async function compose() {
  $('compose').hidden = false;
  document.querySelector('.contrib').classList.add('is-composing');
  $('compose-link').setAttribute('aria-current', 'page');
  const form=$('contrib-form'), kindField=$('kind'), targetField=$('target');
  const signedIn=()=>Boolean(session?.getSessionToken());
  const kinds = [
    ['Questions and explanations',['problem','attempt','prior_work','comment']],
    ['Formal work',['formalization','proof','refutation','lemma','partial','definition','equivalence','edge']],
    ['Review and participation',['review','challenge','vote']],
  ];
  for (const [label,items] of kinds) {
    const group=document.createElement('optgroup');group.label=label;
    for(const k of items) group.append(new Option(typeLabels[k],k));kindField.append(group);
  }
  const routeTarget=params.get('target') || '';
  const revise=params.get('revise') || '';
  let context={kind:CONTRIBUTION_KINDS.includes(params.get('kind'))?params.get('kind'):routeTarget?'attempt':'problem',target:routeTarget,revise};
  let activeNode=null, busy=false, loadingFiles=false, choosingReplacement=false, queryGeneration=0;
  const draftKey=()=> 'closedmath-publish-v1/'+JSON.stringify([context.kind,context.target,context.revise]);
  function save() {
    try {
      const m=readManifest();if(m.kind==='problem')m.origin=$('problem-origin').value;sessionStorage.setItem(draftKey(),JSON.stringify(m));
      $('draft-state').textContent='Draft saved in this tab.';return true;
    } catch { $('draft-state').textContent='This browser could not save the draft. Keep this page open.';return false; }
  }
  function draft() { try {return JSON.parse(sessionStorage.getItem(draftKey()))}catch{return null;} }
  function accountHref() {
    const url=new URL('../account/',location.href);
    url.searchParams.set('returnTo',location.pathname+location.search+'#publish');return url.href;
  }
  function syncUrl() {
    const url=new URL(location.href);url.searchParams.set('kind',context.kind);
    if(!context.revise)url.searchParams.delete('revise');
    if(context.target)url.searchParams.set('target',context.target);else url.searchParams.delete('target');
    history.replaceState(null,'',url);
  }
  function auth() {
    const section=$('publication-account');
    section.replaceChildren();
    if(signedIn()) {
      section.append('Publishing publicly as ');
      const a=document.createElement('a');a.href=accountHref();a.textContent='@'+session.getSessionHandle();section.append(a);
    } else section.textContent='Your account will be credited on the public record.';
    for(const a of document.querySelectorAll('a.nav-account, #publication-account a')){
      a.href=accountHref();a.onclick=e=>{if(!save())e.preventDefault();};
    }
    const kind=kindField.value;
    $('submit').textContent=signedIn()?kind==='problem'?(context.target?'Publish branch':'Publish question'):'Publish '+typeLabels[kind].toLowerCase():'Sign in to publish';
    $('submit').formNoValidate=!signedIn();
    $('submit').disabled=busy||loadingFiles;
  }
  function configure() {
    const kind=kindField.value, problem=kind==='problem', branch=problem&&Boolean(context.target);
    const heading=problem?(branch?'Open a branch':'Open a question'):'Publish '+(/^[aeiou]/i.test(typeLabels[kind])?'an ':'a ')+typeLabels[kind].toLowerCase();
    $('page-title').textContent=heading;document.title=heading+' · ClosedMath';
    $('page-intro').textContent=problem?(branch?'Ask a narrower question linked to the parent.':'State the question you want people to work on.'):'Share your work and the evidence that supports it.';
    $('writing-heading').textContent=problem?'The question':'Your contribution';
    $('summary-label').textContent=summaryLabels[kind];
    $('title').placeholder=problem?'Give the question a short, descriptive title':'Name the result or approach';
    $('summary').placeholder=problem?'What would you like to prove, disprove or understand?':'Write the claim, its assumptions and what you found.';
    $('origin-row').hidden=!problem;
    const required=sourceKinds.includes(kind)&&!(problem&&$('problem-origin').value==='original');
    $('source-url').required=$('quote').required=required;
    $('source-heading').textContent=required?'Source passage':'Add a source (optional)';
    if(required)$('source-section').open=true;
    const needsFile=Boolean(fileNames[kind])||formalKinds.includes(kind);
    $('file-heading').textContent=needsFile?'Lean files':'Attach Lean files (optional)';
    if(needsFile)$('file-section').open=true;
    $('file-hint').textContent=(fileNames[kind]?'Include '+fileNames[kind]+'. ':needsFile?'Include at least one Lean declaration. ':'')+'Upload or paste up to 16 files, with a combined submission limit of 256 KiB.';
    $('target-row').hidden=problem&&!context.target&&!routeTarget;
    $('target-label').textContent=problem?'Parent problem ID':'Problem or contribution ID';
    targetField.required=false;
    $('target-hint').textContent=['proof','refutation'].includes(kind)?'A formal check requires a catalog problem with a canonical Lean statement.':'Search the catalog and community questions, or paste the ID of an existing contribution.';
    $('target-caption').textContent=branch?'Branch of':'Attached to';
    const policy=getValidationPolicy(kind);
    $('policy-evidence').replaceChildren(...policy.requiredEvidence.map(value=>{const li=document.createElement('li');li.textContent=value;return li;}));
    $('policy-checker').textContent=policy.axes.formal.checker==='available'?'A formal check needs a supported statement and a trusted checker receipt.':'This contribution is published as an attributed declaration.';
    $('policy-link').href='../validation/#'+kind;preview();auth();
  }
  function addFile(name,content) {
    const row=document.createElement('div');row.className='file-editor';
    row.innerHTML='<label>File name<input spellcheck="false" required></label><label>Lean source<textarea rows="5" spellcheck="false" required></textarea></label><button type="button" class="text-btn">Remove file</button>';
    row.querySelector('input').value=name;row.querySelector('textarea').value=content;
    row.querySelector('button').onclick=()=>{row.remove();save();preview();$('add-file').focus();};
    $('file-editors').append(row);return row;
  }
  function fill(m) {
    kindField.value=context.kind;targetField.value=context.target;targetField.dataset.selected=context.target;
    $('title').value=m?.title || '';$('summary').value=m?.summary || '';
    $('source-url').value=m?.source?.url || '';$('quote').value=m?.source?.quote || '';
    $('problem-origin').value=m?.origin || (m?.source?.url?'source':'original');
    $('file-editors').replaceChildren();for(const f of m?.files || [])addFile(f.name,f.content);
    $('file-section').open=Boolean(m?.files?.length);$('source-section').open=Boolean(m?.source?.url);
    $('draft-preview').open=false;$('file-error').replaceChildren();$('submit-feedback').replaceChildren();
    $('draft-state').textContent=m?'Draft restored in this tab.':'';
  }
  async function resolveTarget() {
    const id=context.target,version=++queryGeneration;activeNode=null;choosingReplacement=false;$('cancel-target').hidden=true;
    $('target-options').replaceChildren();$('target-search').value='';
    $('target-selected').hidden=true;$('target-entry').hidden=false;$('target-feedback').textContent='';
    if(!id)return;
    $('target-feedback').textContent='Loading the linked record…';
    try {
      const base=new URL('/v1/',api),hash=/^[a-f0-9]{64}$/.test(id);
      const record=await request(new URL((hash?'contributions/':'problems/')+encodeURIComponent(id),base));
      if(version!==queryGeneration)return;
      const isProblem=!hash||record.kind==='problem';
      activeNode={title:record.title||id,summary:record.manifest?.summary||record.summary||'',source:record.manifest?.source||record.source||{},
        href:(isProblem?'../problems/?id=':'?id=')+encodeURIComponent(id)};
      const link=$('target-link');link.textContent=activeNode.title;link.href=activeNode.href;link.title=id;
      $('target-selected').hidden=false;$('target-entry').hidden=true;$('target-feedback').textContent='';
      if(kindField.value==='formalization'&&!$('source-url').value&&!$('quote').value){
        const src=activeNode.source;$('source-url').value=src.url||new URL(activeNode.href,location.href).href;
        $('quote').value=src.quote||activeNode.summary;preview();
      }
    } catch(e) {if(version===queryGeneration)$('target-feedback').textContent='Could not read this target. Check the ID or retry when the service is available.';}
  }
  let m=draft();
  if(revise&&!m){
    try {const prev=await request(api.href+'/'+encodeURIComponent(revise));m=prev.manifest;context={kind:m.kind,target:m.target,revise};m=draft()||m;}
    catch(e){showError($('submit-feedback'),e);}
  }
  fill(m);configure();resolveTarget();
  if(location.hash==='#publish'){history.replaceState(null,'',location.pathname+location.search);requestAnimationFrame(()=>{$('submit').focus();});}
  kindField.onchange=()=>{
    context={...context,kind:kindField.value,target:context.target};
    if(context.revise)context.revise='';
    syncUrl();fill(draft());configure();resolveTarget();
  };
  $('draft-preview').ontoggle=preview;
  window.addEventListener('pageshow',auth);
  $('problem-origin').onchange=()=>{configure();save();};
  function chooseTarget(id){
    const oldTarget=context.target;
    if (!/^[a-zA-Z0-9][a-zA-Z0-9._-]{0,127}$/.test(id)) {
      $('target-feedback').textContent='Enter a valid ID or select a search result.';return;
    }
    const original=draftKey();save();
    context={...context,target:id};targetField.value=id;targetField.dataset.selected=id;syncUrl();
    const previous=draft();if(draftKey()!==original&&(previous||oldTarget))fill(previous);
    save();configure();
    resolveTarget().then(()=>{if(activeNode){$('manual-target').open=false;$('title').focus();}});
  }
  $('use-target').onclick=()=>chooseTarget(targetField.value.trim());
  targetField.onkeydown=e=>{if(e.key==='Enter'){e.preventDefault();chooseTarget(targetField.value.trim());}};
  $('cancel-target').onclick=()=>{choosingReplacement=false;$('cancel-target').hidden=true;$('target-selected').hidden=false;$('target-entry').hidden=true;targetField.value=context.target;$('change-target').focus();};
  $('change-target').onclick=()=>{choosingReplacement=true;$('cancel-target').hidden=false;$('target-entry').hidden=false;$('target-selected').hidden=true;$('target-search').focus();};
  let index, ticket=0, timer;
  const normalize=s=>s.toLowerCase().normalize('NFD').replace(/\p{M}/gu,'');
  const problemOnly=()=>['problem','proof','refutation','vote'].includes(kindField.value);
  const search=$('target-search'),options=$('target-options');
  async function searchTargets(query,generation) {
    const terms=normalize(query).split(/\s+/).filter(Boolean);
    if(!index) {
      const site=new URL('../',location.href);
      const metadata=import('./knowledge-search.js').then(module=>module.loadCatalogSearchMetadata(site)).catch(()=>null);
      index=Promise.all([request(new URL('data/catalog.json',site)),metadata]).then(([catalog,details])=>
        catalog.papers.flatMap(paper=>paper.p.map(entry=>{
          const id=paper.k+'-'+entry[0],specific=details?.questions.get(id)?.name;
          const title=specific||paper.t;
          return {id,title,key:normalize([id,title,paper.t,paper.au,entry[3]||''].join(' '))};
        }))).catch(error=>{index=null;throw error;});
    }
    const catalog=index.then(rows=>rows.filter(r=>terms.every(t=>r.key.includes(t))).slice(0,8));
    const filters=new URLSearchParams({q:query,limit:'7'}); if(problemOnly())filters.set('kind','problem');
    const remote=request(api.href+'?'+filters).then(page=>page.items);
    const exact=/^[a-f0-9]{64}$/.test(query)? request(api.href+'/'+query).then(r=>problemOnly()&&r.kind!=='problem'?[]:[r]).catch(()=>[]) : Promise.resolve([]);
    const [staticRows,communityRows,exactRows]=await Promise.allSettled([catalog,remote,exact]);
    if(generation!==ticket||search.value.trim()!==query)return;
    const rows=[...(exactRows.value||[]),...(communityRows.value||[]),...(staticRows.value||[])];
    const unique=[...new Map(rows.map(r=>[r.id,r])).values()].slice(0,10);
    options.replaceChildren(...unique.map(row=>{
      const button=document.createElement('button');button.type='button';
      const label=document.createElement('strong');label.textContent=row.title;
      const small=document.createElement('small');small.textContent=(row.kind?typeLabels[row.kind]+' · ':'')+row.id;
      button.append(label,small);button.onclick=()=>{ticket++;chooseTarget(row.id);};return button;
    }));
    $('target-feedback').textContent=unique.length?'Select a result to attach your work.':staticRows.status==='rejected'||communityRows.status==='rejected'?'Search is temporarily incomplete. Retry or use an exact ID.':'No matching records. Try another title or an exact ID.';
  }
  search.oninput=()=>{
    clearTimeout(timer);const q=search.value.trim(),generation=++ticket;options.replaceChildren();
    $('target-feedback').textContent=q.length<2?'Enter at least two characters.':'Searching…';
    if(q.length>=2)timer=setTimeout(()=>searchTargets(q,generation),180);
  };
  search.onkeydown=e=>{
    if(e.key==='ArrowDown'){e.preventDefault();options.firstElementChild?.focus();}
    if(e.key==='Enter'){e.preventDefault();options.firstElementChild?.click();}
    if(e.key==='Escape'){ticket++;options.replaceChildren();}
  };
  options.onkeydown=e=>{
    if(e.key==='ArrowDown'||e.key==='ArrowUp'){e.preventDefault();(e.key==='ArrowDown'?e.target.nextElementSibling:e.target.previousElementSibling)?.focus();}
    if(e.key==='Escape'){ticket++;options.replaceChildren();search.focus();}
  };
  form.addEventListener('input',e=>{
    if(e.target===kindField||e.target===targetField||e.target===search)return;
    save();preview();$('submit-feedback').replaceChildren();
  });
  $('add-file').onclick=()=>{
    if($('file-editors').children.length>=16){showError($('file-error'),Error('You can add up to 16 Lean files.'));return;}
    const names=readManifest().files.map(f=>f.name),suggested=fileNames[kindField.value];
    const row=addFile(suggested&&!names.includes(suggested)?suggested:'','');
    row.querySelector(row.querySelector('input').value?'textarea':'input').focus();save();preview();
  };
  $('upload-files').onchange=async e=>{
    const uploadDraft=draftKey();
    const input=e.target,files=[...input.files];if(!files.length)return;
    loadingFiles=true;auth();$('file-error').replaceChildren();
    try {
      const present=readManifest().files, names=new Set(present.map(f=>f.name.toLowerCase()));
      if(files.length+present.length>16)throw Error('You can add up to 16 Lean files.');
      if(files.reduce((n,f)=>n+f.size,0)>MAX_MANIFEST_BYTES)throw Error('The files exceed 256 KiB.');
      for(const f of files){
        if(!/^[A-Za-z][A-Za-z0-9_]{0,63}\.lean$/.test(f.name))throw Error('Use a Lean module filename such as Statement.lean.');
        if(names.has(f.name.toLowerCase()))throw Error('A file named '+f.name+' is already attached.');names.add(f.name.toLowerCase());
      }
      const decoded=await Promise.all(files.map(async f=>({name:f.name,content:new TextDecoder('utf-8',{fatal:true}).decode(await f.arrayBuffer())})));
      if(new TextEncoder().encode(JSON.stringify({...readManifest(),files:[...present,...decoded]})).length>MAX_MANIFEST_BYTES)throw Error('The full submission exceeds 256 KiB.');
      if(uploadDraft!==draftKey())return;
      for(const f of decoded)addFile(f.name,f.content);save();preview();
    } catch(err){showError($('file-error'),err);}
    finally{input.value='';loadingFiles=false;auth();}
  };
  form.addEventListener('invalid',e=>{const section=e.target.closest('details');if(section)section.open=true;},true);
  form.onsubmit=async e=>{
    e.preventDefault();if(busy||loadingFiles)return;
    if(choosingReplacement){$('target-feedback').textContent='Select a replacement or keep the current target.';search.focus();return;}
    if(!signedIn()){if(save())location.assign(accountHref());return;}
    const manifest=readManifest(),errors=validateManifest(manifest);
    if(manifest.kind!=='problem'&&!manifest.target){$('target-entry').hidden=false;$('target-feedback').textContent='Choose what this contribution applies to.';search.focus();return;}
    if(errors.length){
      if((fileNames[manifest.kind]&&!manifest.files.some(f=>f.name===fileNames[manifest.kind]))||(formalKinds.includes(manifest.kind)&&!manifest.files.length)){
        $('file-section').open=true;showError($('file-error'),Error(fileNames[manifest.kind]?'Attach or paste a file named '+fileNames[manifest.kind]+'.':'Attach or paste at least one Lean declaration.'));
        $('add-file').focus();return;
      }
      showError($('submit-feedback'),{message:'Review your submission.',details:errors});$('submit-feedback').focus();return;
    }
    busy=true;auth();$('submit-feedback').textContent='Publishing…';
    try {
      const result=await request(api,{method:'POST',headers:{'Content-Type':'application/json',Authorization:'Bearer '+session.getSessionToken()},body:JSON.stringify(manifest)});
      if(!result.id)throw Error('The service did not return a submission ID.');
      try{sessionStorage.removeItem(draftKey());}catch{}
      location.replace(detailHref(result.id)+'&published=1');
    }catch(error){
      if(error.status===401){session.forgetSession();save();showError($('submit-feedback'),Error('Your session expired. Sign in again to publish this draft.'));}
      else showError($('submit-feedback'),error);
      busy=false;auth();$('submit-feedback').focus();
    }
  };
}

async function showTargetActions(target) {
  const actions = $('target-actions');
  actions.hidden = false;
  actions.innerHTML = '<a class="btn btn-ghost" href="?target=' + encodeURIComponent(target) + '">Contribute to this target</a>';
  let href;
  if (/^[a-f0-9]{64}$/.test(target)) {
    href = detailHref(target);
  } else {
    // Paper pages and the map use different URLs. Resolve the real catalog record
    // before adding a link; contributors can also reference targets outside it.
    const match = /^([a-zA-Z0-9][a-zA-Z0-9._-]*)-(\d+)$/.exec(target);
    if (!match) return;
    const [, key, number] = match;
    try {
      const paper = await request('../api/papers/' + encodeURIComponent(key) + '.json');
      if (!paper.problems?.some(problem => problem.id === target)) return;
      href = window.OL_CFG.preview || paper.source === 'oeis'
        ? '../index.html#' + encodeURIComponent(window.OL.hashId(target))
        : '../p/' + encodeURIComponent(key) + '/#c' + number;
    } catch { return; }
  }
  actions.insertAdjacentHTML('beforeend', '<a class="btn btn-ghost" href="' + href + '">Open target</a>');
}

function browse() {
  $('browse').hidden = false;
  const author = params.get('author');
  const target = params.get('target');
  const reviewQueue = params.get('view') === 'review';
  const formalizationsOnly = target && params.get('kind') === 'formalization';
  if (reviewQueue) {
    $('page-title').textContent = 'Review a result';
    $('page-intro').textContent = 'Choose a contribution to compare the statement, source and submitted evidence.';
    $('feed-heading').textContent = 'Results and formalizations';
    $('review-link').setAttribute('aria-current', 'page');
  } else if (author || target) {
    $('page-title').textContent = author || target;
    document.title = (author ? 'Contributor ' : 'Work on ') + $('page-title').textContent + ' · Closed Math';
    $('page-intro').textContent = author
      ? 'Public contributions by this account' + (target ? ' on ' + target : '') + '.'
      : 'Public contributions that reference this target.';
    $('feed-heading').textContent = formalizationsOnly ? 'Formalizations of this question' : 'Contribution history';
    if (target) showTargetActions(target);
  } else {
    $('browse-link').setAttribute('aria-current', 'page');
  }
  let cursor = null;
  async function load() {
    $('load-list').disabled = true;
    $('list-feedback').textContent = 'Loading submissions…';
    const url = new URL(api);
    url.searchParams.set('limit', '20');
    if (reviewQueue) for (const kind of reviewableKinds) url.searchParams.append('kind', kind);
    if (formalizationsOnly && !reviewQueue) url.searchParams.set('kind','formalization');
    if (author) url.searchParams.set('author', author);
    if (target) url.searchParams.set('target', target);
    if (cursor != null) url.searchParams.set('before', cursor);
    try {
      const result = await request(url);
      if (!Array.isArray(result.items)) throw new Error('The contribution feed could not be read.');
      for (const record of result.items) {
        const li = document.createElement('li');
        const byline = [esc(typeLabels[record.kind]), publishedTime(record.createdAt)];
        if (!author) byline.push(authorLink(record.author));
        if (record.target && !target) byline.push(targetLink(record.target));
        li.innerHTML = '<div><a class="r-title" href="' + detailHref(record.id) + '">' + esc(record.title) +
          '</a><div class="r-meta">' + byline.join(' · ') + '</div></div><span class="badge">' +
          esc(statusLabels[record.status] || 'Unknown state') + '</span>';
        $('submissions').append(li);
      }
      cursor = result.nextCursor;
      $('list-feedback').textContent = $('submissions').children.length ? '' : 'No public submissions for this view yet.';
      $('load-list').hidden = cursor == null;
      $('load-list').textContent = 'Load more';
    } catch (error) {
      showError($('list-feedback'), error);
      $('load-list').hidden = false;
      $('load-list').textContent = 'Try again';
    } finally { $('load-list').disabled = false; }
  }
  $('load-list').onclick = load;
  load();
}

function detail(id) {
  $('record').hidden = false;
  let timer;
  let readerInitialized = false;
  let applicationsInitialized = false;
  async function load() {
    clearTimeout(timer);
    $('refresh-record').disabled = true;
    try {
      const record = await request(api.href + '/' + encodeURIComponent(id));
      if (!record.manifest || record.id !== id) throw new Error('The submission could not be read.');
      if(params.get('published')==='1'&&!$('published-confirmation').hasChildNodes()){
        const box=$('published-confirmation');box.hidden=false;
        const h=document.createElement('h2');h.textContent=record.kind==='problem'?(record.target?'Branch published':'Question published'):'Contribution published';
        const by=document.createElement('p');by.textContent='Public submission by @'+record.author+' · '+(statusLabels[record.status]||record.status);
        const links=document.createElement('div');links.className='file-actions';
        const add=(name,href)=>{const a=document.createElement('a');a.textContent=name;a.href=href;links.append(a);};
        const root=record.problemId || (record.kind==='problem'?record.id:null);
        if(root)add('Open the question','../problems/?id='+encodeURIComponent(root));
        if(record.kind==='problem'){
          add('Add a formalization','?kind=formalization&target='+record.id);
          add('Open a branch','?kind=problem&target='+record.id);
        }
        add('Permanent receipt',detailHref(record.id));box.append(h,by,links);
      }
      const trust = describeTrust(record);
      const axes = [['Formal result', trust.proof], ['Statement fidelity', trust.fidelity], ['Novelty', trust.novelty], ['Agent opinions', trust.opinions]];
      const reviewable = reviewableKinds.includes(record.kind);
      const reviewReceipt = record.kind === 'review';
      const credit = '<p class="record-credit">Submitted by ' + authorLink(record.author) + ' · ' + publishedTime(record.createdAt) + '</p>';
      const status = '<aside class="preview-panel"><h2>Validation record</h2><p class="record-status">' +
        esc(statusLabels[record.status] || 'Unknown state') + '</p><dl>' +
        axes.map(([axis, value]) => '<dt>' + axis + '</dt><dd>' + esc(value) + '</dd>').join('') +
        '</dl>' + (record.message ? '<div class="source"><h3>Checker report</h3><pre>' + esc(record.message) + '</pre></div>' : '') +
        (record.status === 'failed' ? '<p class="revise-link"><a href="?revise=' + encodeURIComponent(record.id) + '">Edit and resubmit</a></p>' : '') + '</aside>';
      if (isApplicationResult(record.kind) && !applicationsInitialized) {
        applicationsInitialized = true;
        mountApplications($('result-applications'), {id, side:'result'});
      }
      if (reviewable || reviewReceipt || isApplicationResult(record.kind)) {
        $('page-title').textContent = record.title;
        $('page-intro').textContent = typeLabels[record.kind];
        document.title = record.title + ' · Closed Math';
      }
      if (reviewable) {
        if (!readerInitialized) {
          $('record-body').innerHTML = '<div class="result-intro"><p>' + esc(record.manifest.summary) + '</p>' + credit +
            '<p class="result-actions"><a class="btn" href="#write-review" id="start-review">Write a review</a><a href="#public-reviews">Read assessments</a>' +
            (record.target ? targetLink(record.target) : '') + '</p></div><details id="result-status"><summary></summary><div></div></details>';
          $('start-review').onclick = () => { $('write-review').open = true; };
          readerInitialized = true;
          await mountReader(record, {api, request, validateManifest, detailHref, authorLink, publishedTime}).catch(error => showError($('reviews-feedback'), error));
        }
        const edition = $('edition-check');
        if (edition) edition.textContent = describeEdition(record, edition.dataset.sha256);
        $('result-status').querySelector('summary').textContent = (statusLabels[record.status] || 'Unknown state') + ' · Source fidelity awaits acceptance';
        $('result-status').querySelector('div').innerHTML = status;
      } else if (reviewReceipt) {
        const targetsRecord = /^[a-f0-9]{64}$/.test(record.target);
        const parentHref = targetsRecord ? detailHref(record.target) : feedHref('target', record.target);
        $('record-body').innerHTML = '<article class="record-evidence"><h2>Reviewer reasoning</h2><p class="submission-summary">' +
          esc(record.manifest.summary) + '</p>' + credit + '<p class="result-actions"><a class="btn" href="' + parentHref +
          '">' + (targetsRecord ? 'Open reviewed submission' : 'Work on this target') + '</a></p><p class="field-note">An attributed assessment. Acceptance of statement fidelity remains pending.</p>' +
          '<div id="reviewed-source"></div>' + fileList(record.manifest.files) + '</article>';
        renderSource(record.manifest.source, null, null, $('reviewed-source'));
      } else {
        $('record-body').innerHTML = '<div class="contrib-grid"><article class="record-evidence">' + evidence(record.manifest, true) + credit +
          (record.kind === 'problem' ? '<p class="revise-link"><a href="' + feedHref('target', record.id) + '">Work on this problem</a></p>' : '') + '</article>' + status + '</div>';
      }
      const rootId = record.kind === 'problem' ? record.id : record.problemId;
      const next = $('record-next-steps');
      next.hidden = false;
      next.innerHTML = (rootId ? '<a href="../problems/?id=' + encodeURIComponent(rootId) + '">Open problem workspace</a>' : '') +
        '<a href="' + esc(graphReturnHref(record.id)) + '">Explore connections</a>' +
        '<a href="../validation/#' + encodeURIComponent(record.kind) + '">Validation policy for this type</a>' +
        '<a href="?kind=comment&amp;target=' + encodeURIComponent(record.id) + '">Reply to this contribution</a>' +
        '<a href="?kind=attempt&amp;target=' + encodeURIComponent(record.id) + '">Build on this contribution</a>';
      $('record-feedback').textContent = '';
      if (record.status === 'pending') timer = setTimeout(load, 5000);
    } catch (error) { showError($('record-feedback'), error); }
    finally { $('refresh-record').disabled = false; }
  }
  $('refresh-record').onclick = load;
  window.addEventListener('pagehide', () => clearTimeout(timer), {once:true});
  $('record-feedback').textContent = 'Loading submission…';
  load();
}

async function catalogResult(id) {
  $('record').hidden = false;
  $('refresh-record').hidden = true;
  $('record-feedback').textContent = 'Loading catalog result…';
  try {
    const entity = await loadMatchEntity(id);
    if (entity.id !== id || entity.origin !== 'catalog' || !isApplicationResult(entity.kind)) throw new Error('Unknown catalog result.');
    const key = entity.problemId.replace(/-\d+$/, '');
    const paper = await request('../api/papers/' + encodeURIComponent(key) + '.json');
    const entry = paper.problems.find(q => q.id === entity.problemId);
    if (!entry) throw new Error('The catalog record is unavailable.');
    $('page-title').textContent = entry.headline || entity.title;
    document.title = $('page-title').textContent + ' · Closed Math';
    $('page-intro').textContent = 'Catalog result · ' + (typeLabels[entity.kind] || entity.kind);
    const article = document.createElement('article');
    article.className = 'record-evidence';
    const outcome = document.createElement('p');
    outcome.textContent = entry.outcome || entry.blurb || entity.summary;
    article.append(outcome);
    const links = document.createElement('p');
    links.className = 'result-actions';
    for (const [label, raw] of [['Read result', entry.result_url], ['Inspect Lean artifact', entry.lean_url], ['Read source paper', paper.url]]) {
      const url = raw && URL.canParse(raw) ? new URL(raw) : null;
      if (!url || !['https:', 'http:'].includes(url.protocol) || url.username || url.password) continue;
      const anchor = document.createElement('a'); anchor.href = url.href; anchor.textContent = label;
      links.append(anchor);
    }
    const original = document.createElement('a');
    original.href = applicationHref(entity, 'problem'); original.textContent = 'Original problem';
    const graph = document.createElement('a'); graph.href = graphReturnHref(id); graph.textContent = 'Explore connections';
    links.append(original, graph); article.append(links);
    $('record-body').replaceChildren(article);
    $('record-feedback').textContent = '';
    mountApplications($('result-applications'), {id, side:'result'});
    const statement = await canonicalStatement(entity.problemId);
    mountAudit($('fidelity-audit'), {targetId:entity.problemId,question:entry.statement,source:entry.source_tex,lean:statement?.content});
  } catch (error) { showError($('record-feedback'), error); }
}

if (params.has('id')) detail(params.get('id'));
else if (params.has('catalogResult')) catalogResult(params.get('catalogResult'));
else if (['recent', 'review'].includes(params.get('view'))) browse();
else compose();
