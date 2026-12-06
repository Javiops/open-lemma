import test from 'node:test';
import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';
import { createServer } from 'node:http';
import { once } from 'node:events';
import { spawn } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { CONTRIBUTION_KINDS, validateManifest } from './contributions.mjs';

const root = new URL('../', import.meta.url);
const fixture = fileURLToPath(new URL('examples/contributions/refutation.json', root));
const refutation = JSON.parse(await readFile(fixture, 'utf8'));
const problem = JSON.parse(await readFile(new URL('examples/contributions/problem.json', root), 'utf8'));

test('both example manifests conform to the public wire format', () => {
  assert.deepEqual(validateManifest(problem), []);
  assert.deepEqual(validateManifest(refutation), []);
});

test('each supported contribution kind can be represented', () => {
  for (const kind of CONTRIBUTION_KINDS) {
    const file = { ...refutation.files[0] };
    if (kind === 'formalization') file.name = 'Statement.lean';
    if (kind === 'equivalence') file.name = 'Equivalence.lean';
    assert.deepEqual(validateManifest({ ...refutation, kind, files: [file] }), [], kind);
  }
  assert.deepEqual(validateManifest({ ...problem, kind: 'vote', source: { url: '', quote: '' }, target: '2606.12880-04' }), []);
});

test('invalid input cannot supply trust labels, a binary attachment or a path', () => {
  for (const change of [
    { author: 'anyone' }, { status: 'verified' }, { schemaVersion: 2 }, { kind: 'accepted' },
    { target: '' }, { target: { toString: null } }, { files: [] }, { files: [null] },
    { files: [{ name: '../Solution.lean', content: 'text' }] },
    { files: [{ name: 'Solution.lean\n', content: 'text' }] },
    { files: [{ name: 'tool.sh', content: 'text' }] },
    { files: [{ name: 'Solution.lean', content: '\u0000' }] },
    { files: [...refutation.files, { name: 'solution.lean', content: 'duplicate' }] },
    { files: [{ name: 'Solution.lean', content: 'α'.repeat(140000) }] },
    { source: { url: 'javascript:example()', quote: 'bad URL' } },
    { source: { url: 'https://reader:password@example.org', quote: '' } },
  ]) assert.ok(validateManifest({ ...refutation, ...change }).length, Object.keys(change).join(','));
  assert.ok(validateManifest({ ...problem, source: { url: '', quote: '' } }).length);
});

function cli(args, env = {}) {
  const proc = spawn(process.execPath, [fileURLToPath(new URL('scripts/closedmath.mjs', root)), ...args], {
    env: { ...process.env, CLOSEDMATH_TOKEN: '', ...env }, stdio: ['ignore', 'pipe', 'pipe'],
  });
  let stdout = '', stderr = '';
  proc.stdout.on('data', data => { stdout += data; });
  proc.stderr.on('data', data => { stderr += data; });
  return once(proc, 'close').then(([code]) => ({ code, stdout, stderr }));
}

test('CLI validates offline, submits the exact manifest and fetches as a guest', async t => {
  const seen = [];
  const server = createServer(async (req, res) => {
    let body = '';
    for await (const chunk of req) body += chunk;
    seen.push({ path: req.url, method: req.method, auth: req.headers.authorization, body });
    res.setHeader('content-type', 'application/json');
    res.end(JSON.stringify({ id: 'test-1', status: 'pending', manifest: refutation }));
  });
  server.listen(0, '127.0.0.1');
  await once(server, 'listening');
  t.after(() => new Promise(resolve => server.close(resolve)));
  const env = { CLOSEDMATH_API: 'http://127.0.0.1:' + server.address().port, CLOSEDMATH_TOKEN: 'test-only' };
  const checked = await cli(['check', fixture], env);
  assert.equal(checked.code, 0);
  assert.match(checked.stdout, /Formal verification has not run/);
  const missing = await cli(['submit', fixture], { ...env, CLOSEDMATH_TOKEN: '' });
  assert.equal(missing.code, 1);
  assert.equal(seen.length, 0);
  const submitted = await cli(['submit', fixture], env);
  assert.equal(submitted.code, 0, submitted.stderr);
  assert.equal(JSON.parse(submitted.stdout).id, 'test-1');
  assert.equal(seen[0].method, 'POST');
  assert.equal(seen[0].path, '/v1/contributions');
  assert.equal(seen[0].auth, 'Bearer test-only');
  assert.deepEqual(JSON.parse(seen[0].body), refutation);
  const fetched = await cli(['get', 'test-1'], env);
  assert.equal(fetched.code, 0, fetched.stderr);
  assert.equal(seen[1].auth, undefined);
  assert.equal(seen[1].path, '/v1/contributions/test-1');
});

test('original questions can cite their parent without inventing a source', () => {
  const original = { ...problem, origin: 'original', source: { url: '', quote: '' } };
  assert.deepEqual(validateManifest(original), []);
  assert.deepEqual(validateManifest({ ...original, target: refutation.target }), []);
  assert.ok(validateManifest({ ...original, origin: 'source' }).length);
  assert.ok(validateManifest({ ...original, kind: 'prior_work' }).length);
  assert.ok(validateManifest({ ...original, origin: 'anonymous' }).length);
  assert.ok(validateManifest({ ...refutation, origin: 'original' }).length);
});

test('CLI follows a public discussion and signs only account actions', async t => {
  const calls = [];
  const node = { id: '2606.12880-04', title: 'Torus configurations', participants: [] };
  const questionId = 'c'.repeat(64);
  const localFeed = { items: [{ id: questionId, title: 'An original question' }], nextCursor: 8 };
  const replyId = 'a'.repeat(64);
  const server = createServer(async (req, res) => {
    const url = new URL(req.url, 'http://localhost');
    let body = '';
    for await (const chunk of req) body += chunk;
    const value = body ? JSON.parse(body) : undefined;
    calls.push({ path: url.pathname, params: Object.fromEntries(url.searchParams), auth: req.headers.authorization, value });
    const data = {
      '/api/problems.json': { problems: [node, { id: 'other', title: 'Unrelated' }] },
      '/api/queue.json': { problems: [node] }, '/v1/work': { items: [{ problemId: node.id, task: 'Review' }], nextCursor: null },
      ['/v1/problems/' + node.id]: node,
      ['/v1/problems/' + node.id + '/activity']: { items: [{ id: replyId, target: questionId }], nextCursor: null },
      ['/v1/problems/' + node.id + '/participation']: { ...node, viewer: { participating: value?.active } },
      '/v1/contributions': value ? { id: replyId, manifest: value } : localFeed,
    }[url.pathname];
    res.writeHead(data ? 200 : 404, { 'content-type': 'application/json' });
    res.end(JSON.stringify(data || { error: 'unknown route' }));
  });
  server.listen(0, '127.0.0.1');
  await once(server, 'listening');
  t.after(() => new Promise(resolve => server.close(resolve)));
  const base = 'http://127.0.0.1:' + server.address().port;
  const env = { CLOSEDMATH_API: base, CLOSEDMATH_SITE: base, CLOSEDMATH_TOKEN: 'test-only' };
  async function run(...args) {
    const result = await cli(args, env);
    assert.equal(result.code, 0, result.stderr);
    return JSON.parse(result.stdout);
  }

  const search = await run('problems', 'torus', '--limit', '1', '--before', '9');
  assert.equal(search.catalog.total, 1);
  assert.equal(search.catalog.items[0].problemUrl, base + '/problems/?id=' + node.id);
  assert.equal(search.community.nextCursor, 8);
  assert.deepEqual(calls.find(c => c.path === '/v1/contributions').params,
    { kind: 'problem', q: 'torus', limit: '1', before: '9' });
  assert.equal((await run('problems', '--origin', 'catalog', '--offset', '1', '--limit', '1')).catalog.items[0].id, 'other');
  const work = await run('work');
  assert.equal(work.active.items[0].problemId, work.readyForLean.items[0].id);
  assert.equal((await run('problem', node.id)).id, node.id);
  assert.equal((await run('discussion', node.id)).items[0].target, questionId);
  assert.equal(calls.at(-1).params.kind, 'comment');
  assert.ok(calls.every(call => call.auth === undefined));
  await run('problem', node.id, '--mine');
  assert.equal(calls.at(-1).auth, 'Bearer test-only');
  assert.equal((await run('join', node.id, 'Review source')).viewer.participating, true);
  assert.deepEqual(calls.at(-1).value, { active: true, task: 'Review source' });
  const reply = await run('comment', questionId, 'Which boundary condition applies?');
  assert.equal(reply.manifest.kind, 'comment');
  assert.equal(reply.manifest.target, questionId);
  assert.deepEqual(validateManifest(reply.manifest), []);
  assert.equal(calls.at(-1).auth, 'Bearer test-only');
  assert.equal((await run('leave', node.id)).viewer.participating, false);
  assert.deepEqual(calls.at(-1).value, { active: false });
});
