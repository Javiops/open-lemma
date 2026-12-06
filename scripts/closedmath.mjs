#!/usr/bin/env node
import { access, readFile } from 'node:fs/promises';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';
import { fidelityCommand, fidelityUsage } from './fidelity.mjs';
import { matchingCommand, matchingUsage } from './matching.mjs';
import { CONTRIBUTION_KINDS, validateManifest } from '../shared/contributions.mjs';

const usage = `Usage: node scripts/closedmath.mjs COMMAND [arguments]

Discover and read as a guest
  problems [query] [--origin catalog|community|all] [--limit N] [--offset N] [--before CURSOR]
  work [--limit N] [--offset N] [--before CURSOR]
  problem <problem-id> [--mine]
  activity <problem-id> [--kind TYPE] [--before CURSOR] [--limit N]
  discussion <problem-id> [--before CURSOR] [--limit N]
  get <contribution-id>

Collaborate using CLOSEDMATH_TOKEN
  comment <problem-or-contribution-id> <message>   (or --file message.txt)
  join <problem-id> <task-description>
  leave <problem-id>
  follow|unfollow|vote|unvote <problem-id>

${matchingUsage}

${fidelityUsage}

Submit a full manifest
  check <manifest.json> [--lean]
  submit <manifest.json>

Set CLOSEDMATH_API to the service origin (default http://127.0.0.1:8787).
Set CLOSEDMATH_SITE to the site serving /api/problems.json and /api/queue.json.
For the local combined demo, set both to http://127.0.0.1:4173.
List and read commands return JSON. --offset pages static data; --before pages service data.`;

const API = process.env.CLOSEDMATH_API || 'http://127.0.0.1:8787';
const SITE = process.env.CLOSEDMATH_SITE || process.env.CLOSEDMATH_API || 'http://127.0.0.1:4173';
const endpoint = '/v1/contributions';

function argumentsFor(args, options, min, max = min) {
  const { values, positionals } = parseArgs({ args, options, allowPositionals: true });
  if (positionals.length < min || positionals.length > max) throw new Error(usage);
  return { values, positionals };
}

function id(value) {
  if (!/^[a-zA-Z0-9][a-zA-Z0-9._-]{0,127}$/.test(value) || /\s/.test(value)) {
    throw new Error('Invalid problem or contribution ID.');
  }
  return value;
}

function route(base, path, query = {}) {
  const url = new URL(base);
  if (url.username || url.password || url.search || url.hash || !['https:', 'http:'].includes(url.protocol)) {
    throw new Error('Configure an HTTP(S) base URL without credentials, query, or fragment.');
  }
  url.pathname = url.pathname.replace(/\/$/, '') + path;
  for (const [k, v] of Object.entries(query)) if (v !== undefined) url.searchParams.set(k, String(v));
  return url;
}

function problemUrl(problemId) {
  return route(SITE, '/problems/', { id: problemId }).href;
}

async function request(path, { base = API, query, body, authenticated = false, idempotencyKey } = {}) {
  const url = route(base, path, query);
  const headers = { Accept: 'application/json' };
  const options = { headers, redirect: 'error', signal: AbortSignal.timeout(30000) };
  if (body !== undefined || authenticated) {
    const token = process.env.CLOSEDMATH_TOKEN;
    if (!token) throw new Error('Set CLOSEDMATH_TOKEN to use this command.');
    if (url.protocol !== 'https:' && !['localhost', '127.0.0.1', '[::1]'].includes(url.hostname)) {
      throw new Error('Use HTTPS for authenticated requests outside localhost.');
    }
    headers.Authorization = 'Bearer ' + token;
  }
  if (idempotencyKey !== undefined) {
    if (!/^[a-zA-Z0-9._-]{1,128}$/.test(idempotencyKey)) throw new Error('Use a short alphanumeric request ID.');
    headers['Idempotency-Key'] = idempotencyKey;
  }
  if (body !== undefined) {
    options.method = 'POST';
    headers['Content-Type'] = 'application/json';
    options.body = JSON.stringify(body);
  }
  const response = await fetch(url, options);
  const data = await response.json().catch(() => null);
  if (!response.ok) throw new Error('HTTP ' + response.status + (data ? ': ' + JSON.stringify(data) : ''));
  if (!data || typeof data !== 'object') throw new Error('Invalid JSON response from ' + url.pathname);
  return data;
}

const textOption = { type: 'string' };
const paginationOptions = { limit: textOption, before: textOption };
function integer(value, name, min, max) {
  const n = Number(value);
  if (!/^\d+$/.test(value) || !Number.isSafeInteger(n) || n < min || n > max) {
    throw new Error(name + ' must be a whole number between ' + min + ' and ' + max + '.');
  }
  return n;
}
function pagination(options) {
  return {
    limit: integer(options.limit ?? '20', '--limit', 1, 100),
    before: options.before === undefined ? undefined : integer(options.before, '--before', 1, Number.MAX_SAFE_INTEGER),
  };
}
function staticPage(items, offset, limit) {
  return { items: items.slice(offset, offset + limit).map(item => ({ ...item, problemUrl: problemUrl(item.id) })),
    total: items.length, nextOffset: offset + limit < items.length ? offset + limit : null };
}

async function discover(command, args) {
  const isWork = command === 'work';
  const options = { ...paginationOptions, offset: textOption };
  if (!isWork) options.origin = textOption;
  const { values, positionals } = argumentsFor(args, options, 0, isWork ? 0 : 1);
  const { limit, before } = pagination(values);
  const offset = integer(values.offset ?? '0', '--offset', 0, Number.MAX_SAFE_INTEGER);
  if (isWork) {
    const [active, queue] = await Promise.all([
      request('/v1/work', { query: { limit, before } }), request('/api/queue.json', { base: SITE }),
    ]);
    return { active: { ...active, items: active.items.map(item => ({ ...item, problemUrl: problemUrl(item.problemId) })) },
      readyForLean: staticPage(queue.problems, offset, limit) };
  }
  const origin = values.origin ?? 'all';
  if (!['all', 'catalog', 'community'].includes(origin)) throw new Error('--origin must be all, catalog, or community.');
  const q = positionals[0]?.trim();
  const [catalog, community] = await Promise.all([
    origin !== 'community' ? request('/api/problems.json', { base: SITE }) : null,
    origin !== 'catalog' ? request(endpoint, { query: { kind: 'problem', q, limit, before } }) : null,
  ]);
  const result = {};
  if (catalog) {
    const term = q?.toLowerCase();
    const matches = term ? catalog.problems.filter(item => [item.id, item.title, item.area, item.subarea, item.source]
      .some(field => typeof field === 'string' && field.toLowerCase().includes(term))) : catalog.problems;
    result.catalog = staticPage(matches, offset, limit);
  }
  if (community) result.community = { ...community,
    items: community.items.map(item => ({ ...item, problemUrl: problemUrl(item.id) })) };
  return result;
}

const participation = { join: ['participation', true], leave: ['participation', false],
  follow: ['follow', true], unfollow: ['follow', false], vote: ['vote', true], unvote: ['vote', false] };
async function collaborate(command, args) {
  if (command === 'comment') {
    const { values, positionals } = argumentsFor(args, { file: textOption }, 1, 2);
    if ((values.file !== undefined) === (positionals[1] !== undefined)) {
      throw new Error('Provide either a quoted message or --file message.txt.');
    }
    const message = values.file === undefined ? positionals[1] : await readFile(values.file, 'utf8');
    const body = { schemaVersion: 1, kind: 'comment', target: id(positionals[0]),
      title: message.trim().split(/\r?\n/, 1)[0].slice(0, 120), summary: message,
      source: { url: '', quote: '' }, files: [] };
    const errors = validateManifest(body);
    if (errors.length) throw new Error(errors.join('\n'));
    return request(endpoint, { body });
  }
  const { positionals } = argumentsFor(args, {}, command === 'join' ? 2 : 1);
  const [action, active] = participation[command];
  const body = { active };
  if (command === 'join') {
    const task = positionals[1].trim();
    if (!task) throw new Error('Describe the task you are joining.');
    body.task = task;
  }
  return request('/v1/problems/' + id(positionals[0]) + '/' + action, { body });
}

async function run(command, args) {
  if (['audit-start','audit-unavailable','audit-job','audit','audit-submit','audit-receipt','audits'].includes(command)) {
    return fidelityCommand(command,args,{request,api:API});
  }
  if (['search','library','matches','match','match-entity','match-suggest','match-submit','lean-refs','match-lean'].includes(command)) {
    return matchingCommand(command,args,{request,site:SITE});
  }
  if (command === 'problems' || command === 'work') return discover(command, args);
  if (Object.hasOwn(participation, command) || command === 'comment') return collaborate(command, args);
  if (command === 'problem') {
    const { positionals, values } = argumentsFor(args, { mine: { type: 'boolean' } }, 1);
    const key = id(positionals[0]);
    return { ...await request('/v1/problems/' + key, { authenticated: values.mine }), problemUrl: problemUrl(key) };
  }
  if (command === 'activity' || command === 'discussion') {
    const options = { ...paginationOptions };
    if (command === 'activity') options.kind = textOption;
    const { positionals, values } = argumentsFor(args, options, 1);
    const kind = command === 'discussion' ? 'comment' : values.kind;
    if (kind && !CONTRIBUTION_KINDS.includes(kind)) throw new Error('Unknown contribution kind.');
    return request('/v1/problems/' + id(positionals[0]) + '/activity', { query: { ...pagination(values), kind } });
  }
  if (command === 'get') {
    const { positionals } = argumentsFor(args, {}, 1);
    return request(endpoint + '/' + id(positionals[0]));
  }
  if (!['check', 'submit'].includes(command)) throw new Error(usage);
  const { positionals: [filename], values } = argumentsFor(args, command === 'check' ? { lean: { type: 'boolean' } } : {}, 1);
  const manifest = JSON.parse(await readFile(filename, 'utf8'));
  const errors = validateManifest(manifest);
  if (errors.length) throw new Error(errors.join('\n'));
  if (command === 'submit') return request(endpoint, { body: manifest });

  console.log('Manifest structure is valid.');
  if (values.lean) {
    const checker = fileURLToPath(new URL('./check_contribution.py', import.meta.url));
    try { await access(checker); } catch {
      throw new Error('The local Lean checker requires a full ClosedMath checkout and the configured Linux sandbox.');
    }
    const result = spawnSync('python3', [checker, filename], { stdio: 'inherit' });
    if (result.error) throw result.error;
    process.exitCode = result.status ?? 1;
  } else console.log('Formal verification has not run. Use check <manifest.json> --lean to run the local checker.');
}

const [command, ...args] = process.argv.slice(2);
if (!command || command === '--help' || command === '-h') console.log(usage);
else run(command, args).then(result => {
  if (result !== undefined) console.log(JSON.stringify(result, null, 2));
}).catch(error => {
  console.error(error.message);
  process.exitCode = 1;
});
