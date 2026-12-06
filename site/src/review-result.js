import {mountAudit} from './fidelity-audit.js';
const $ = id => document.getElementById(id);
const esc = window.OL.esc;
const mathOptions = {
  delimiters: [{left: '$$', right: '$$', display: true}, {left: '$', right: '$', display: false},
    {left: '\\(', right: '\\)', display: false}, {left: '\\[', right: '\\]', display: true}],
  throwOnError: false, trust: false, maxExpand: 300, maxSize: 10,
  macros: {'\\N': '\\mathbb{N}', '\\Z': '\\mathbb{Z}'},
};

export function renderSource(source, label, catalog, root = $('review-source')) {
  root.replaceChildren();
  const passage = source.quote || catalog?.quote || catalog?.statement;
  const submitted = Boolean(source.quote);
  const link = submitted ? source.url : catalog?.url || source.url;
  const caption = document.createElement('p');
  caption.className = 'meta';
  caption.textContent = submitted ? 'Passage supplied by the contributor' :
    catalog?.quote ? 'Source passage from the catalog' : catalog?.statement ? 'Catalog transcription' : 'Source passage unavailable';
  root.append(caption);
  if (passage) {
    const quote = document.createElement('blockquote');
    quote.textContent = passage.replace(/\\label\{[^}]+\}/g, '').trim();
    root.append(quote);
    window.renderMathInElement?.(quote, mathOptions);
  }
  if (label && catalog?.url === link) {
    const location = document.createElement('p');
    location.className = 'meta';
    location.textContent = label;
    root.append(location);
  }
  try {
    const url = new URL(link);
    if (!['http:', 'https:'].includes(url.protocol) || url.username || url.password) return;
    const a = document.createElement('a');
    a.href = url.href; a.target = '_blank'; a.rel = 'noopener noreferrer'; a.textContent = 'Read the original source ↗';
    root.append(a);
  } catch { /* A result may lack a source URL. */ }
}

export const reviewableKinds = ['proof', 'refutation', 'partial', 'formalization', 'equivalence'];

export async function mountReader(record, {api, request, validateManifest, detailHref, authorLink, publishedTime}) {
  const {manifest} = record;
  $('reader').hidden = false;
  renderSource(manifest.source);
  $('review-statement').textContent = 'Loading the current catalog edition…';
  let statement = null;
  let source = manifest.source;
  if (manifest.target && /^[a-zA-Z0-9._-]+$/.test(manifest.target)) {
    const module = /^A[A-Za-z0-9_]+$/.test(manifest.target) ? manifest.target : 'A' + manifest.target.replace(/[.-]/g, '_');
    try {
      const current = await request('../api/statements/' + encodeURIComponent(module) + '.json');
      if (current.module === module && typeof current.content === 'string' && /^[a-f0-9]{64}$/.test(current.sha256)) {
        statement = current;
      }
    } catch { /* Some targets still have only an informal statement. */ }
  }
  if (statement) {
    const declaration = statement.content.split(/\r?\n/);
    const start = declaration.findIndex(line => /^def statement\b/.test(line));
    const visible = start >= 0 ? declaration.slice(start).join('\n').replace(/\nend\b[\s\S]*$/, '').trim() : statement.content;
    $('review-statement').innerHTML = '<p class="meta">Current catalog edition · ' + esc(statement.module) +
      '</p><pre class="statement-code"></pre><details class="source"><summary>Full Statement.lean and fingerprint</summary><p class="field-note" id="edition-check"></p><pre></pre></details>';
    $('edition-check').dataset.sha256 = statement.sha256;
    $('review-statement').querySelector('.statement-code').textContent = visible;
    $('review-statement').querySelector('details pre').textContent = 'SHA-256 ' + statement.sha256 + '\n\n' + statement.content;
    renderSource(manifest.source, statement.source?.label, statement.source);
    if (!source.quote && statement.source?.quote) source = {url: statement.source.url, quote: statement.source.quote};
  } else {
    $('review-statement').textContent = 'This catalog edition has no canonical Lean statement available for this target.';
  }

  if (['formalization','proof','refutation'].includes(record.kind)) {
    const submitted = record.kind === 'formalization';
    const file = submitted ? manifest.files.find(f=>f.name==='Statement.lean') : statement;
    const problemId = record.problemId || manifest.target;
    const prepareAudit = async () => {
      let question = statement?.source?.statement;
      if (!question && problemId) {
        const problem = await request(new URL('/v1/problems/' + encodeURIComponent(problemId), api));
        question = problem.summary;
      }
      mountAudit($('fidelity-audit'), {targetId:record.id,problemId,question,
        lean:file?.content,source:manifest.source?.quote || statement?.source?.quote,allowDeclaration:submitted,
        token:()=> $('review-token').value.trim()});
    };
    prepareAudit().catch(error=>{ const root=$('fidelity-audit'); root.hidden=false; root.textContent=error.message; });
  }

  $('review-evidence').innerHTML = manifest.files.length ? manifest.files.map((file, i) =>
    '<details class="source"' + (i === 0 ? ' open' : '') + '><summary>' + esc(file.name) +
    '</summary><pre>' + esc(file.content) + '</pre></details>').join('') : '<p>No evidence files accompanied this submission.</p>';

  let cursor = null;
  async function reviews() {
    const button = $('more-reviews');
    button.disabled = true;
    const url = new URL(api);
    url.searchParams.set('kind', 'review');
    url.searchParams.set('target', record.id);
    url.searchParams.set('limit', '10');
    if (cursor !== null) url.searchParams.set('before', cursor);
    try {
      const page = await request(url);
      if (!Array.isArray(page.items)) throw new Error('Review history unavailable.');
      for (const review of page.items) {
        const li = document.createElement('li');
        li.innerHTML = '<div><a class="r-title" href="' + detailHref(review.id) + '">' + esc(review.title) +
          '</a><div class="r-meta">' + authorLink(review.author) + ' · ' + publishedTime(review.createdAt) +
          (review.author === record.author ? ' · Submission author' : '') + '</div></div>';
        $('review-list').append(li);
      }
      cursor = page.nextCursor;
      button.hidden = cursor == null;
      button.textContent = 'Load more reviews';
      $('reviews-feedback').textContent = $('review-list').children.length ? '' : 'No assessments on this submission yet.';
    } catch (error) {
      $('reviews-feedback').textContent = error.message;
      button.hidden = false;
      button.textContent = 'Retry loading reviews';
    } finally { button.disabled = false; }
  }
  $('more-reviews').onclick = () => reviews();
  reviews();
  $('post-review').disabled = false;
  $('review-form').onsubmit = async e => {
    e.preventDefault();
    if ($('post-review').disabled) return;
    const reason = $('review-reason').value.trim();
    if (!reason) { $('review-error').textContent = 'Add your reasoning.'; return; }
    const draft = {
      schemaVersion: 1, kind: 'review', title: $('review-scope').value + ' · ' + $('review-verdict').value,
      summary: reason + (statement ? '\n\nReviewed Statement.lean SHA-256 ' + statement.sha256 : '\n\nCanonical statement unavailable at review time.'),
      source, target: record.id, files: statement ? [{name: 'ReviewedStatement.lean', content: statement.content}] : [],
    };
    const errors = validateManifest(draft);
    if (errors.length) { $('review-error').textContent = errors.join(' '); return; }
    $('post-review').disabled = true;
    $('review-error').textContent = 'Publishing assessment…';
    try {
      const receipt = await request(api, {
        method: 'POST', headers: {'Content-Type': 'application/json', Authorization: 'Bearer ' + $('review-token').value.trim()},
        body: JSON.stringify(draft),
      });
      if (!receipt.id) throw new Error('Missing receipt for the review.');
      $('review-token').value = '';
      location.assign(detailHref(receipt.id));
    } catch (error) { $('review-error').textContent = error.message; $('post-review').disabled = false; }
  };
}
