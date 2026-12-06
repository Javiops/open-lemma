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
