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
  for (const [field, group] of [['token', 'posting-account'], ['review-token', 'review-account']]) {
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
    target: $('target').value.trim(),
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
  $('preview').innerHTML = evidence(readManifest());
}

function configureType() {
  const kind = $('kind').value;
  $('origin-row').hidden = kind !== 'problem';
  $('target').labels[0].textContent = kind === 'problem' ? 'Parent problem ID (optional)' : 'Target problem or contribution ID';
  $('target').required = kind !== 'problem';
  $('summary-label').textContent = summaryLabels[kind];
  const formalCheck = kind === 'proof' || kind === 'refutation';
  $('target-hint').textContent = formalCheck ? 'Use the ID of an existing catalog problem with a canonical Lean statement.' : '';
  const required = sourceKinds.includes(kind) && !(kind === 'problem' && $('problem-origin').value === 'original');
  $('source-url').required = $('quote').required = required;
  $('source-url').labels[0].textContent = required ? 'Source URL' : 'Source URL (optional)';
  $('quote').labels[0].textContent = required ? 'Passage from the source' : 'Passage from the source (optional)';
  $('file-hint').textContent = fileNames[kind] ? 'Include ' + fileNames[kind] + ' for this contribution.' :
    formalKinds.includes(kind) ? 'Include the Lean declaration for this contribution.' : 'Attach Lean code if it supports your contribution.';
  const policy = getValidationPolicy(kind);
  $('policy-link').href = '../validation/#' + kind;
  $('policy-evidence').replaceChildren(...policy.requiredEvidence.map(value => {
    const li = document.createElement('li'); li.textContent = value; return li;
  }));
  $('policy-checker').textContent = policy.axes.formal.checker === 'available'
    ? 'A supported check requires a published canonical statement and a trusted CI receipt. Fidelity and novelty remain separate.'
    : 'This class is published as an attributed declaration. Its formal checker is not available.';
  preview();
}

function addFile(name, content) {
  if ($('file-editors').children.length >= 16) throw new Error('You can add up to 16 Lean files.');
  const row = document.createElement('div');
  row.className = 'file-editor';
  row.innerHTML = '<label>File name<input spellcheck="false" required></label><label>Lean source<textarea rows="5" spellcheck="false" required></textarea></label><button type="button" class="text-btn">Remove file</button>';
  row.querySelector('input').value = name;
  row.querySelector('textarea').value = content;
  row.querySelector('button').onclick = () => { row.remove(); preview(); };
  $('file-editors').append(row);
  return row;
}

function showError(el, error) {
  const messages = [error.message, ...(error.details || [])];
  el.innerHTML = messages.map((message) => '<p>' + esc(message) + '</p>').join('');
  if (error.recordId) el.innerHTML += '<p><a href="' + detailHref(error.recordId) + '">Open the saved submission</a></p>';
}

async function compose() {
  $('compose').hidden = false;
  $('compose-link').setAttribute('aria-current', 'page');
  for (const kind of CONTRIBUTION_KINDS) $('kind').add(new Option(typeLabels[kind], kind));
  if (CONTRIBUTION_KINDS.includes(params.get('kind'))) $('kind').value = params.get('kind');
  $('problem-origin').value = 'original';
  if (params.get('target')) {
    if (!CONTRIBUTION_KINDS.includes(params.get('kind'))) $('kind').value = 'attempt';
    $('target').value = params.get('target').slice(0, 128);
  }
  if (params.get('revise')) {
    try {
      $('submit-feedback').textContent = 'Loading the previous submission…';
      const previous = await request(api.href + '/' + encodeURIComponent(params.get('revise')));
      const draft = previous.manifest;
      if (validateManifest(draft).length) throw new Error('The previous submission could not be loaded.');
      $('kind').value = draft.kind;
      $('problem-origin').value = draft.origin || 'source';
      $('title').value = draft.title;
      $('summary').value = draft.summary;
      $('target').value = draft.target;
      $('source-url').value = draft.source.url;
      $('quote').value = draft.source.quote;
      for (const file of draft.files) addFile(file.name, file.content);
      $('submit-feedback').textContent = '';
    } catch (error) { showError($('submit-feedback'), error); }
  }
  let draftKind = $('kind').value;
  const draftKey = () => 'closedmath-publish-v1/' + JSON.stringify([draftKind, params.get('target') || '', params.get('revise') || '']);
  function saveDraft() {
    try { sessionStorage.setItem(draftKey(), JSON.stringify(readManifest())); return true; }
    catch { $('submit-feedback').textContent = 'This browser could not save the draft. Keep this page open.'; return false; }
  }
  function restoreDraft() {
    let saved;
    try { saved = JSON.parse(sessionStorage.getItem(draftKey())); } catch { return; }
    if (!saved) return;
    $('title').value = saved.title; $('summary').value = saved.summary; $('target').value = saved.target;
    $('source-url').value = saved.source.url; $('quote').value = saved.source.quote; $('problem-origin').value = saved.origin || 'source';
    $('file-editors').replaceChildren(); for (const f of saved.files) addFile(f.name,f.content);
    $('submit-feedback').textContent = 'Draft restored in this tab.';
  }
  function accountHref() {
    const here = new URL(location.href); here.searchParams.set('kind', $('kind').value); here.hash='publish';
    const link = new URL('../account/', location.href); link.searchParams.set('returnTo', here.pathname+here.search+here.hash); return link.href;
  }
  function auth() {
    const loggedIn = Boolean($('token').value.trim());
    $('submit').textContent = loggedIn ? 'Publish contribution' : 'Sign in to publish';
    $('submit').formNoValidate = !loggedIn;
    $('token-note').querySelector('a').href = accountHref();
  }
  $('token-note').querySelector('a').onclick = e => { if (!saveDraft()) e.preventDefault(); };
  restoreDraft(); auth();
  if (location.hash === '#publish') requestAnimationFrame(() => $('submit').focus());
  configureType();
  $('kind').onchange = () => { draftKind = $('kind').value; restoreDraft(); configureType(); auth(); };
  $('problem-origin').onchange = configureType;
  $('contrib-form').addEventListener('input', (e) => {
    if (e.target !== $('token') && e.target !== $('kind')) { saveDraft(); preview(); }
    auth();
    $('submit-feedback').replaceChildren();
  });
  $('file-editors').addEventListener('click', () => saveDraft());
  $('add-file').onclick = () => {
    try {
      $('file-error').replaceChildren();
      addFile(fileNames[$('kind').value] || '', '').querySelector('textarea').focus();
      preview();
    } catch (error) { showError($('file-error'), error); }
  };
  $('upload-files').onchange = async (e) => {
    const input = e.target;
    const files = Array.from(input.files);
    try {
      $('file-error').replaceChildren();
      if (files.length + $('file-editors').children.length > 16) throw new Error('You can add up to 16 Lean files.');
      if (files.reduce((sum, file) => sum + file.size, 0) > MAX_MANIFEST_BYTES) throw new Error('The attached files exceed the submission size limit.');
      if (files.some((file) => !file.name.endsWith('.lean'))) throw new Error('Choose files with a .lean extension.');
      const contents = await Promise.all(files.map((file) => file.text()));
      files.forEach((file, i) => addFile(file.name, contents[i])); saveDraft();
      preview();
    } catch (error) { showError($('file-error'), error); }
    finally { input.value = ''; }
  };
  $('submit').disabled = false;
  $('contrib-form').onsubmit = async (e) => {
    e.preventDefault();
    if ($('submit').disabled) return;
    if (!$('token').value.trim()) { if (saveDraft()) location.assign(accountHref()); return; }
    const manifest = readManifest();
    const errors = validateManifest(manifest);
    if (errors.length) {
      showError($('submit-feedback'), {message: 'Check the following fields.', details: errors});
      return;
    }
    $('submit').disabled = true;
    $('submit-feedback').textContent = 'Sending contribution…';
    try {
      const result = await request(api, {
        method: 'POST', headers: { 'Content-Type': 'application/json', Authorization: 'Bearer ' + $('token').value.trim() },
        body: JSON.stringify(manifest),
      });
      if (!result.id) throw new Error('The service did not return a submission ID.');
      try { sessionStorage.removeItem(draftKey()); } catch {}
      $('token').value = '';
      location.assign(manifest.kind === 'problem' ? '../problems/?id=' + encodeURIComponent(result.id) : detailHref(result.id));
    } catch (error) {
      showError($('submit-feedback'), error);
      $('submit').disabled = false;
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
        (isApplicationResult(record.kind) ? '<a href="../knowledge/?id=' + encodeURIComponent(record.id) + '">Explore connections</a>' : '') +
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
    const graph = document.createElement('a'); graph.href = '../knowledge/?id=' + encodeURIComponent(id); graph.textContent = 'Explore connections';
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
