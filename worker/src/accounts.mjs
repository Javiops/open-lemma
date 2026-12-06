import { authorFor, bearer, configuredAccounts, hashText, jsonBody } from './contributions.mjs';

export class Accounts {
  constructor(storage) {
    this.storage = storage;
    this.sql = storage.sql;
    this.sql.exec('CREATE TABLE IF NOT EXISTS accounts (handle TEXT PRIMARY KEY COLLATE NOCASE, tokenHash TEXT NOT NULL UNIQUE, createdAt TEXT NOT NULL)');
    this.sql.exec('CREATE TABLE IF NOT EXISTS registration_windows (bucket TEXT PRIMARY KEY, expires INTEGER NOT NULL, used INTEGER NOT NULL)');
  }

  owner(digest) {
    return [...this.sql.exec('SELECT handle FROM accounts WHERE tokenHash=?', digest)][0]?.handle ?? null;
  }

  create(handle, digest, bucket, now) {
    return this.storage.transactionSync(() => {
      this.sql.exec('DELETE FROM registration_windows WHERE expires <= ?', now);
      const used = [...this.sql.exec('SELECT used FROM registration_windows WHERE bucket=?', bucket)][0]?.used || 0;
      if (used >= 20) return {error: 'Account creation limit reached. Try again later.', code: 429};
      const historical = [...this.sql.exec('SELECT 1 FROM contributions WHERE author=? COLLATE NOCASE LIMIT 1', handle)];
      if (historical.length || [...this.sql.exec('SELECT 1 FROM accounts WHERE handle=?', handle)].length) {
        return {error: 'This handle is taken.', code: 409};
      }
      this.sql.exec('INSERT INTO accounts VALUES (?, ?, ?)', handle, digest, new Date(now).toISOString());
      this.sql.exec('INSERT INTO registration_windows VALUES (?, ?, 1) ON CONFLICT(bucket) DO UPDATE SET used=used+1', bucket, now + 3600000);
      return {code: 201};
    });
  }

  rotate(oldDigest, newDigest) {
    return [...this.sql.exec('UPDATE accounts SET tokenHash=? WHERE tokenHash=? RETURNING handle', newDigest, oldDigest)][0]?.handle ?? null;
  }
}

function newToken() {
  const bytes = crypto.getRandomValues(new Uint8Array(32));
  return 'cm_' + Array.from(bytes, byte => byte.toString(16).padStart(2, '0')).join('');
}

export async function accountRoute(request, env, desk, path, json) {
  if (request.method === 'POST' && path === '/v1/accounts') {
    const data = await jsonBody(request, 1024);
    if (data.error) return json({error: data.error}, data.code);
    const handle = data.value?.handle;
    if (Object.keys(data.value || {}).length !== 1 || typeof handle !== 'string' || !/^[a-z][a-z0-9_-]{2,31}$/.test(handle)) {
      return json({error: 'Choose a handle of 3–32 lowercase letters, digits, hyphens or underscores, starting with a letter.'}, 422);
    }
    const reserved = ['admin', 'moderator', 'closedmath', 'system', 'support', ...Object.keys(configuredAccounts(env)).map(k => k.toLowerCase())];
    if (reserved.includes(handle)) return json({error: 'This handle is taken.'}, 409);
    const now = Date.now();
    const bucket = await hashText(Math.floor(now / 3600000) + '/' + (request.headers.get('CF-Connecting-IP') || 'local'));
    const token = newToken();
    const result = await desk.registerAccount(handle, await hashText(token), bucket, now);
    return result.error ? json({error: result.error}, result.code) : json({handle, token}, 201);
  }
  if (request.method === 'GET' && path === '/v1/accounts/me') {
    const handle = await authorFor(request, env, desk);
    return handle ? json({handle}) : json({error: 'Invalid account key.'}, 401);
  }
  if (request.method === 'POST' && path === '/v1/accounts/rotate') {
    const current = bearer(request);
    if (!current || !/^cm_[a-f0-9]{64}$/.test(current)) return json({error: 'Use a self-service account key.'}, 401);
    const token = newToken();
    const handle = await desk.rotateAccount(await hashText(current), await hashText(token));
    return handle ? json({handle, token}) : json({error: 'Invalid account key.'}, 401);
  }
  return json({error: 'Not found'}, 404);
}
