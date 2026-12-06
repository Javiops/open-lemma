import {graphReturnHref} from './knowledge-search.js';
import {canonicalStatement, mountAudit} from './fidelity-audit.js';
import { applicationHref, loadMatchEntity, mountApplications } from './application-links.js';
const $ = id => document.getElementById(id);
const esc = window.OL.esc;
const params = new URLSearchParams(location.search);
const local = ['localhost', '127.0.0.1', '[::1]'].includes(location.hostname);
const api = new URL('/v1/', local ? location.origin : window.OL_CFG.api || location.origin);
const session = await import('./account-session.js').catch(() => null);
const problemHref = id => '?id=' + encodeURIComponent(id);
const receiptHref = id => '../contribute/?id=' + encodeURIComponent(id);
const composeHref = (kind, target = '') => '../contribute/?' + new URLSearchParams({kind, target});
const authorHref = name => '../contribute/?view=recent&author=' + encodeURIComponent(name);
const kinds = {problem:'Problem', proof:'Proof', refutation:'Refutation', formalization:'Formalization', prior_work:'Prior work', attempt:'Attempt', equivalence:'Equivalence', partial:'Partial result', lemma:'Lemma', edge:'Relation', definition:'Definition', review:'Assessment', challenge:'Challenge', comment:'Comment', vote:'Interest'};
const statuses = {declared:'Declared', pending:'Awaiting check', checked:'Formal result checked', failed:'Check failed'};
const relations = {related_to:'is related to', implies:'implies', equivalent_to:'is equivalent to', special_case_of:'is a special case of', reduces_to:'reduces to', uses:'uses'};

function token() {
  return $('space-token')?.value.trim() || session?.getSessionToken() || '';
}

async function call(path, body, personalized = false) {
  const headers = {};
  if (body !== undefined) {
    if (!token()) {
      if ($('account-access')) {
        $('account-access').open = true;
        $('sign-in').focus();
      }
      throw new Error('Sign in or enter a pilot access token to continue.');
    }
    headers['Content-Type'] = 'application/json';
  }
  if ((body !== undefined || personalized) && token()) headers.Authorization = 'Bearer ' + token();
  const response = await fetch(new URL(path, api), {
    method: body === undefined ? 'GET' : 'POST', headers, body: body === undefined ? undefined : JSON.stringify(body),
    redirect: 'error', credentials: 'omit', cache: 'no-store',
  });
  const result = await response.json().catch(() => ({}));
  if (!response.ok) throw new Error([result.error || 'The service returned HTTP ' + response.status, ...(result.details || [])].join(' '));
  return result;
}

function renderMath(root) {
  window.renderMathInElement?.(root, {
    delimiters:[{left:'$$',right:'$$',display:true},{left:'$',right:'$',display:false},{left:'\\(',right:'\\)',display:false},{left:'\\[',right:'\\]',display:true}],
    throwOnError:false, trust:false, maxExpand:300, maxSize:10, macros:{'\\N':'\\mathbb{N}','\\Z':'\\mathbb{Z}'},
  });
}

function activityRow(item) {
  const el = document.createElement('li');
  const isProblem = item.kind === 'problem';
  const date = new Date(item.createdAt);
  const title = '<a class="activity-title" href="' + (isProblem ? problemHref(item.id) : receiptHref(item.id)) + '">' + esc(item.kind === 'comment' ? item.summary || item.title : item.title) + '</a>';
  const type = esc(kinds[item.kind] || item.kind);
  const by = '<a href="' + authorHref(item.author) + '">' + esc(item.author) + '</a>';
  el.innerHTML = '<div class="activity-byline">' + type + ' · ' + by + ' · <time datetime="' + esc(item.createdAt) + '">' +
    esc(date.toLocaleDateString('en', {month:'short',day:'numeric',year:'numeric'})) + '</time></div>' + title +
    (item.summary && item.kind !== 'comment' ? '<p class="activity-excerpt">' + esc(item.summary) + '</p>' : '') +
    '<div class="activity-links"><span>' + esc(statuses[item.status] || '') + '</span>' +
    '<a href="../validation/#' + encodeURIComponent(item.kind) + '">Validation</a>' +
    '<a href="' + composeHref('comment', item.id) + '">Reply</a><a href="' + composeHref('attempt', item.id) + '">Build on this</a></div>';
  if (item.target && item.problemId && item.target !== item.problemId) {
    const link = document.createElement('a');
    link.href = receiptHref(item.target);
    link.textContent = 'Previous contribution';
    el.querySelector('.activity-links').append(link);
  }
  return el;
}

function catalog() {
  $('community-query').value = new URLSearchParams(location.search).get('q') || '';
  let cursor = null, batch = 0, loaded = false;
  async function load(reset) {
    if (reset) { cursor = null; $('community-list').replaceChildren(); }
    const turn = ++batch;
    $('community-status').textContent = 'Loading community problems…';
    $('more-community').disabled = true;
    const search = new URLSearchParams({kind:'problem',limit:'12'});
    if (cursor != null) search.set('before', cursor);
    if ($('community-query').value.trim()) search.set('q', $('community-query').value.trim());
    try {
      const result = await call('contributions?' + search);
      if (turn !== batch) return;
      for (const item of result.items) {
        const row = document.createElement('li');
        row.innerHTML = '<a href="' + problemHref(item.id) + '"><span class="r-title">' + esc(item.title) +
          '</span><span class="r-meta">Opened by ' + esc(item.author) +
          (item.target ? ' · Subproblem' : '') + '</span></a>';
        $('community-list').append(row);
      }
      cursor = result.nextCursor;
      $('community-status').textContent = $('community-list').children.length ? '' : 'No community problems match.';
      $('more-community').hidden = cursor == null;
      $('more-community').textContent = 'Load more';
      loaded = true;
    } catch (error) {
      if (turn !== batch) return;
      $('community-status').textContent = error.message;
      $('more-community').hidden = false;
      $('more-community').textContent = 'Try again';
    } finally { if (turn === batch) $('more-community').disabled = false; }
  }
  function select(community, syncUrl) {
    $('catalog-pane').hidden = community; $('community-pane').hidden = !community;
    $('catalog-tab').setAttribute('aria-pressed', String(!community));
    $('community-tab').setAttribute('aria-pressed', String(community));
    if (syncUrl) {
      const url = new URL(location.href);
      if (community) url.searchParams.set('scope', 'community'); else url.searchParams.delete('scope');
      history.replaceState(null, '', url);
    }
    if (community && !loaded) load(true);
  }
  $('catalog-tab').onclick = () => select(false, true);
  $('community-tab').onclick = () => select(true, true);
  $('more-community').onclick = () => load(false);
  $('community-search').onsubmit = e => { e.preventDefault(); load(true); };
  select(params.get('scope') === 'community', false);
}

function safeSource(links, source) {
  links.replaceChildren();
  if (source?.quote) {
    const details = document.createElement('details');
    details.innerHTML = '<summary>Source passage</summary><blockquote></blockquote>';
    details.querySelector('blockquote').textContent = source.quote;
    links.append(details);
  }
  try {
    const url = new URL(source?.url);
    if (!['https:', 'http:'].includes(url.protocol) || url.username || url.password) return;
    const a = document.createElement('a');
    a.href = url.href; a.rel = 'noopener noreferrer'; a.target = '_blank'; a.textContent = 'Read source ↗';
    links.append(a);
  } catch { /* An original problem can have no external source. */ }
}

async function workspace(id) {
  $('problem-index').hidden = true; $('problem-space').hidden = false;
  const handle = session?.getSessionHandle();
  if (handle) $('account-access').querySelector('summary').textContent = 'Signed in as ' + handle;
  const path = 'problems/' + encodeURIComponent(id);
  const parentLink = node => '<a href="' + problemHref(node.id) + '">' + esc(node.title || node.id) + '</a>';
  let state, cursor = null, discussion = false, batch = 0;
  function show(dto) {
    state = dto;
    document.title = dto.title + ' · Closed Math';
    const origin = dto.origin === 'community' ? (dto.provenance === 'original' ? 'Original community question' : 'Community problem') : 'Research catalog';
    $('space-origin').textContent = origin + (dto.author && dto.origin === 'community' ? ' · ' + dto.author : '');
    $('space-title').textContent = dto.title;
    $('space-id').textContent = dto.id;
    $('space-summary').innerHTML = window.OL.statementHtml(dto.summary || '');
    safeSource($('space-source'), dto.source); renderMath($('space-summary')); renderMath($('space-source')); renderMath($('space-title'));
    $('graph-link').href = graphReturnHref(dto.id);
    for (const action of document.querySelectorAll('[data-add-kind]')) {
      action.href = composeHref(action.dataset.addKind, dto.id);
    }
    $('open-subproblem').href = composeHref('problem', dto.id);
    const active = Boolean(dto.viewer?.participating);
    $('join-form').hidden = active; $('leave').hidden = !active;
    $('interest').textContent = dto.viewer?.voted ? 'Remove interest' : 'Mark as interesting';
    $('follow').textContent = dto.viewer?.following ? 'Unfollow' : 'Follow';
    $('interest').setAttribute('aria-pressed', String(Boolean(dto.viewer?.voted)));
    $('follow').setAttribute('aria-pressed', String(Boolean(dto.viewer?.following)));
    $('interest-count').textContent = dto.interestCount + ' interested · ' + dto.followerCount + ' following';
    $('participants-empty').textContent = dto.participants.length ? '' : 'No one has joined yet.';
    $('participant-list').innerHTML = dto.participants.map(person => '<li><a href="' + authorHref(person.author) + '">' + esc(person.author) +
      '</a>' + (person.task ? '<span>' + esc(person.task) + '</span>' : '') + '</li>').join('');
    const links = [];
    if (dto.parent) links.push('Parent · ' + parentLink(dto.parent));
    for (const child of dto.children) links.push('Subproblem · ' + parentLink(child));
    for (const rel of dto.relations) {
      const outgoing = rel.from === dto.id;
      const other = outgoing ? rel.to : rel.from;
      const otherLink = parentLink({id:other,title:outgoing ? rel.toTitle : rel.fromTitle});
      links.push((outgoing ? 'This problem ' + (relations[rel.type] || '') + ' ' + otherLink : otherLink + ' ' + (relations[rel.type] || '') + ' this problem') +
        '<small>Proposed by ' + esc(rel.author) + '</small>');
    }
    $('space-links').innerHTML = links.length ? '<ul>' + links.map(value => '<li>' + value + '</li>').join('') + '</ul>' : '<p>No connections recorded yet.</p>';
    $('space-contents').hidden = false; $('space-feedback').textContent = '';
  }
  async function work(reset) {
    const turn = ++batch;
    const search = new URLSearchParams({limit:'15'});
    if (reset) { cursor = null; $('space-history').replaceChildren(); }
    if (cursor != null) search.set('before', cursor);
    if (discussion) search.set('kind', 'comment');
    $('history-feedback').textContent = 'Loading contributions…'; $('more-history').disabled = true;
    try {
      const result = await call(path + '/activity?' + search);
      if (turn !== batch) return;
      for (const item of result.items) $('space-history').append(activityRow(item));
      cursor = result.nextCursor;
      $('more-history').hidden = cursor == null; $('more-history').textContent = 'Load more';
      $('history-feedback').textContent = $('space-history').children.length ? '' : discussion ? 'No comments yet.' : 'No contributions yet.';
    } catch (error) {
      if (turn !== batch) return;
      $('history-feedback').textContent = error.message; $('more-history').hidden = false; $('more-history').textContent = 'Try again';
    } finally { if (turn === batch) $('more-history').disabled = false; }
  }
  function setDiscussion(value) {
    discussion = value;
    $('all-work').setAttribute('aria-pressed', String(!value)); $('discussion-only').setAttribute('aria-pressed', String(value));
    work(true);
  }
  async function action(button, feedback, operation) {
    if (button.disabled) return;
    button.disabled = true; feedback.textContent = 'Saving…';
    try { await operation(); feedback.textContent = 'Saved.'; }
    catch (error) { feedback.textContent = error.message; }
    finally { button.disabled = false; }
  }
  const people = $('people-feedback');
  const change = async (endpoint, data) => show(await call(path + '/' + endpoint, data));
  $('join-form').onsubmit = e => { e.preventDefault(); action($('join'), people, () => change('participation', {active:true,task:$('work-task').value.trim()})); };
  $('leave').onclick = () => action($('leave'), people, () => change('participation', {active:false}));
  $('interest').onclick = () => action($('interest'), people, () => change('vote', {active:!state.viewer?.voted}));
  $('follow').onclick = () => action($('follow'), people, () => change('follow', {active:!state.viewer?.following}));
  $('relation-form').onsubmit = e => {
    e.preventDefault();
    action(e.submitter, $('relation-feedback'), async () => {
      await call(path + '/relations', {to:$('relation-to').value.trim(), type:$('relation-type').value});
      show(await call(path, undefined, true)); $('relation-to').value = '';
    });
  };
  $('comment-form').onsubmit = e => {
    e.preventDefault();
    action(e.submitter, $('comment-feedback'), async () => {
      const summary = $('comment-body').value.trim();
      if (!summary) throw new Error('Enter a comment.');
      await call('contributions', {schemaVersion:1, kind:'comment', title:summary.length > 78 ? summary.slice(0,75) + '…' : summary,
        summary, target:id, source:{url:'',quote:''},files:[]});
      $('comment-body').value = ''; await work(true);
    });
  };
  $('all-work').onclick = () => setDiscussion(false);
  $('discussion-only').onclick = () => setDiscussion(true);
  $('more-history').onclick = () => work(false);
  $('apply-token').onclick = () => action($('apply-token'), $('access-feedback'), async () => {
    await call('accounts/me', undefined, true);
    show(await call(path, undefined, true));
  });
  try {
    show(await call(path, undefined, true));
    work(true);
    const auditRoot = $('fidelity-audit');
    const prepareAudit = async () => {
      const statement = state.origin === 'catalog' ? await canonicalStatement(state.id) : null;
      mountAudit(auditRoot, {targetId:state.id, question:state.summary, source:state.source?.quote,
        lean:statement?.content, token});
    };
    prepareAudit().catch(error => { auditRoot.hidden=false; auditRoot.textContent=error.message; });
    if (state.origin !== 'catalog' || !['verified','confirmed','solved'].includes(state.catalogStatus)) {
      mountApplications($('question-applications'), {id:state.id, side:'problem'});
    }
    if (state.origin === 'catalog') {
      loadMatchEntity('catalog-result-' + state.id).then(result => {
        if (result.origin === 'catalog' && result.problemId === state.id) {
          $('catalog-result').href = applicationHref(result, 'result');
          $('catalog-result').hidden = false;
        }
      }).catch(() => {});
    }
  }
  catch (error) { $('space-feedback').textContent = error.message; }
}

if (params.has('id')) workspace(params.get('id'));
else catalog();
