const local = ['127.0.0.1', 'localhost', '[::1]'].includes(location.hostname);
const api = new URL('/v1/', local ? location.origin : window.OL_CFG?.api || location.origin);
const resultKinds = new Set(['proof', 'refutation', 'partial', 'lemma', 'prior_work', 'equivalence']);
export const isApplicationResult = kind => resultKinds.has(kind);
const origins = {index:'Similarity index', client:'Contributor proposal', checker:'Relation checker'};
const reasonTypes = {terms:'Shared terms', symbols:'Shared mathematical symbols', references:'Shared references', neighbors:'Connected work', client:'Contributor rationale'};
const node = (tag, text) => { const el = document.createElement(tag); if (text) el.textContent = text; return el; };
function external(value) {
  try {
    const url = new URL(value);
    return ['https:', 'http:'].includes(url.protocol) && !url.username && !url.password ? url.href : null;
  } catch { return null; }
}
function link(text, href) { const el = node('a', text); el.href = href; return el; }
export function applicationHref(entity, side) {
  if(entity.origin==='library')return '../knowledge/?id='+encodeURIComponent(entity.id);
  if (side === 'problem') return '../problems/?id=' + encodeURIComponent(entity.problemId || entity.id);
  return '../contribute/?' + new URLSearchParams(entity.origin === 'catalog' ? {catalogResult: entity.id} : {id: entity.id});
}
async function read(path) {
  const response = await fetch(new URL(path, api), {credentials:'omit', cache:'no-store', redirect:'error'});
  if (!response.ok) throw new Error('The connection service returned HTTP ' + response.status + '.');
  return response.json();
}
export const loadMatchEntity = id => read('match-entities/' + encodeURIComponent(id));
export function loadApplications({id, cursor, limit = 12} = {}) {
  const query = new URLSearchParams({limit:String(limit)});
  if (id) query.set('entity', id);
  if (cursor != null) query.set('before', String(cursor));
  return read('matches?' + query);
}
export function applicationStyle(item) {
  return item.status === 'verified'
    ? {label:'Checked application', color:'#215841', dasharray:'none', marker:'filled'}
    : {label:'Suggested application', color:'#805824', dasharray:'5 4', marker:'open'};
}
export function applicationGraphEdge(item) {
  return {id:item.id, from:item.result.id, to:item.question.id, type:'application', status:item.status === 'verified' ? 'checked' : 'suggested', title:item.result.title, toTitle:item.question.title, application:item};
}
const promotion = 'Checking this application requires a relation certificate that identifies the exact result version, question version and mathematical relation.';
function reasons(item) {
  return (item.reasons || []).map(reason => (reasonTypes[reason.kind] || reason.kind) + ': ' + (reason.values || []).join(', '));
}
function provenance(item) {
  return (item.origins || []).map(origin => origins[origin] || origin).join(' · ');
}
function evidenceText(entry) {
  return [entry.relation?.replaceAll?.('_', ' ') || '', entry.method, entry.author, typeof entry.details === 'string' ? entry.details : '', entry.checkerVersion].filter(Boolean).join(' · ');
}
export function applicationLabel(item) {
  return [applicationStyle(item).label, ...reasons(item), provenance(item), ...(item.evidence || []).map(evidenceText), item.status === 'verified' ? 'Certificate applies to this pair of versions.' : promotion].filter(Boolean).join('. ');
}
function applicationRow(item, side) {
  const otherSide = side === 'problem' ? 'result' : 'problem';
  const other = otherSide === 'result' ? item.result : item.question;
  const row = node('li');
  row.className = 'application-row';
  const style = applicationStyle(item);
  const badge = node('span', style.label);
  badge.className = 'application-label ' + (item.status === 'verified' ? 'application-checked' : 'application-suggested');
  row.append(badge);
  const title = node('h3');
  title.append(link(other.title, applicationHref(other, otherSide)));
  row.append(title);
  const details = node('details');
  details.append(node('summary', 'Evidence and versions'));
  for (const entry of item.evidence || []) {
    const description = evidenceText(entry);
    if (description) details.append(node('p', description));
    const ref = external(entry.certificateUrl || entry.reference || entry.url);
    if (ref) details.append(link(entry.certificateUrl ? 'Inspect relation certificate' : 'Inspect evidence', ref));
    const hash = entry.certificateSha256 || entry.sha256;
    if (hash) details.append(node('p', 'Certificate SHA-256 · ' + hash));
  }
  for (const [label, entity] of [['Result', item.result], ['Question', item.question]]) {
    const line = node('p', label + ' version · ');
    line.append(node('code', entity.version));
    details.append(line);
  }
  const why = reasons(item);
  if (why.length) row.append(node('p', why.join(' · ')));
  if (provenance(item)) row.append(node('p', 'Origin · ' + provenance(item)));
  row.append(node('p', item.status === 'verified' ? 'The checker validated the stated relation for these two versions.' : promotion), details);
  return row;
}
export function mountApplications(section, {id, side}) {
  section.classList.add('application-panel');
  section.hidden = false;
  section.replaceChildren(node('h2', side === 'problem' ? 'Results that may apply' : 'Open questions this result may help'));
  section.append(node('p', 'Each connection has its own evidence. A checked proof establishes the claim in its result.'));
  const feedback = node('p');
  feedback.setAttribute('role','status');
  const list = node('ul'); list.className = 'application-list';
  const more = node('button', 'Load more connections'); more.className = 'btn btn-ghost'; more.type = 'button'; more.hidden = true;
  const refresh = node('button', 'Refresh connections'); refresh.className='btn btn-ghost'; refresh.type='button';
  section.append(feedback, list, more, refresh);
  let cursor = null;
  async function load(reset=false) {
    if(reset===true){cursor=null;list.replaceChildren();}
    refresh.disabled=true;
    more.disabled = true; feedback.textContent = 'Looking for connections…';
    try {
      const page = await loadApplications({id, cursor});
      for (const item of page.items) list.append(applicationRow(item, side));
      cursor = page.nextCursor; more.hidden = cursor == null; more.textContent = 'Load more connections';
      feedback.textContent = page.indexing ? 'The index is catching up with recent contributions. Refresh to see new candidates.' : page.catalogAvailable === false ? 'Catalog indexing is temporarily unavailable; the current list may be incomplete.' : list.childElementCount ? '' : 'No applications recorded for this version yet.';
    } catch (error) {
      feedback.textContent = error.message; more.hidden = false; more.textContent = 'Try again';
    } finally { more.disabled = false; refresh.disabled=false; }
  }
  more.onclick = () => load(); refresh.onclick=()=>load(true);
  return load();
}
