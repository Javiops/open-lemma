#!/usr/bin/env node
import { readFile } from 'node:fs/promises';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { validateManifest } from '../shared/contributions.mjs';

const usage = `Usage:
  node scripts/closedmath.mjs check <manifest.json> [--lean]
  node scripts/closedmath.mjs submit <manifest.json>
  node scripts/closedmath.mjs get <id>

check validates the manifest locally. --lean also runs the repository's formal checker.
CLOSEDMATH_API defaults to http://127.0.0.1:8787. Set CLOSEDMATH_TOKEN to submit.`;

async function request(path, manifest) {
  const api = new URL(process.env.CLOSEDMATH_API || 'http://127.0.0.1:8787');
  if (api.username || api.password || api.search || api.hash ||
      !['http:', 'https:'].includes(api.protocol)) {
    throw new Error('CLOSEDMATH_API must be an HTTP(S) base URL without credentials, query or fragment.');
  }
  const headers = { Accept: 'application/json' };
  const options = { headers, redirect: 'error', signal: AbortSignal.timeout(30000) };
  if (manifest) {
    const token = process.env.CLOSEDMATH_TOKEN;
    if (!token) throw new Error('Set CLOSEDMATH_TOKEN to submit.');
    if (api.protocol !== 'https:' && !['localhost', '127.0.0.1', '[::1]'].includes(api.hostname)) {
      throw new Error('Use HTTPS when submitting outside localhost.');
    }
    options.method = 'POST';
    headers.Authorization = 'Bearer ' + token;
    headers['Content-Type'] = 'application/json';
    options.body = JSON.stringify(manifest);
  }
  api.pathname = api.pathname.replace(/\/$/, '') + '/v1/contributions' + path;
  const response = await fetch(api, options);
  const data = await response.json().catch(() => null);
  if (!response.ok) throw new Error('HTTP ' + response.status + (data ? ': ' + JSON.stringify(data) : ''));
  if (!data || typeof data !== 'object') throw new Error('Invalid JSON response from contributions API.');
  console.log(JSON.stringify(data, null, 2));
}

async function main(args) {
  if (!args.length || (args.length === 1 && ['--help', '-h'].includes(args[0]))) {
    console.log(usage);
    return;
  }
  const [command, argument, flag] = args;
  if (!argument || !['check', 'submit', 'get'].includes(command) ||
      (args.length !== 2 && !(args.length === 3 && command === 'check' && flag === '--lean'))) {
    throw new Error(usage);
  }
  if (command === 'get') {
    if (!/^[A-Za-z0-9][A-Za-z0-9._-]{0,127}$/.test(argument)) throw new Error('Invalid contribution ID.');
    return request('/' + encodeURIComponent(argument));
  }
  const manifest = JSON.parse(await readFile(argument, 'utf8'));
  const errors = validateManifest(manifest);
  if (errors.length) throw new Error(errors.join('\n'));
  if (command === 'submit') return request('', manifest);

  console.log('Manifest structure is valid.');
  if (flag === '--lean') {
    const checker = fileURLToPath(new URL('./check_contribution.py', import.meta.url));
    const result = spawnSync('python3', [checker, argument], { stdio: 'inherit' });
    if (result.error) throw result.error;
    process.exitCode = result.status ?? 1;
  } else {
    console.log('Formal verification has not run. Use check <manifest.json> --lean to run the local checker.');
  }
}

main(process.argv.slice(2)).catch(error => {
  console.error(error.message);
  process.exitCode = 1;
});
