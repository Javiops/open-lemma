// Contributions use the existing SQLite-backed Desk. The manifest is immutable;
// only the trusted CI callback can set the formal validation outcome.
import { CONTRIBUTION_KINDS, validateManifest, MAX_MANIFEST_BYTES } from "../../shared/contributions.mjs";

import { Community, NODE_ID, RELATION_TYPES } from "./community.mjs";

const ROOT = "/v1/contributions";
const SUPPORTED_CHECKS = new Set(["proof", "refutation"]);
const PUBLIC_COLUMNS = "id, author, kind, title, target, problemId, json_extract(manifest,'$.summary') AS summary, status, createdAt, dispatchState, runId, message";
// Reposting an unchanged submission can recover a lost dispatch or callback.
const DISPATCH_LEASE = 60 * 1000;
const CALLBACK_LEASE = 60 * 60 * 1000;
const PER_AUTHOR_PER_DAY = 100;

export class Contributions {
  constructor(storage, lookup) {
    this.storage = storage;
    this.sql = storage.sql;
    this.sql.exec(`CREATE TABLE IF NOT EXISTS contributions (
      seq INTEGER PRIMARY KEY, id TEXT NOT NULL UNIQUE, author TEXT NOT NULL,
      kind TEXT NOT NULL, title TEXT NOT NULL, target TEXT NOT NULL, manifest TEXT NOT NULL,
      createdAt TEXT NOT NULL, status TEXT NOT NULL, dispatchState TEXT, retryAt INTEGER,
      runId TEXT, message TEXT
    )`);
    this.sql.exec("CREATE INDEX IF NOT EXISTS submissions_by_author ON contributions(author, createdAt)");
    this.sql.exec("CREATE INDEX IF NOT EXISTS submissions_author_activity ON contributions(author, seq)");
    this.sql.exec("CREATE INDEX IF NOT EXISTS submissions_target_activity ON contributions(target, seq)");
    this.sql.exec("CREATE INDEX IF NOT EXISTS submissions_kind_activity ON contributions(kind, seq)");
    this.sql.exec("CREATE INDEX IF NOT EXISTS submissions_target_kind ON contributions(target, kind, seq)");
    this.sql.exec(`CREATE TABLE IF NOT EXISTS submission_keys (
      author TEXT NOT NULL, key TEXT NOT NULL, id TEXT NOT NULL, PRIMARY KEY(author, key)
    )`);
    this.sql.exec("CREATE INDEX IF NOT EXISTS submission_keys_by_record ON submission_keys(id)");
    this.community = new Community(storage, lookup);
  }

  get(id) {
    const [row] = this.sql.exec(`SELECT ${PUBLIC_COLUMNS}, manifest FROM contributions WHERE id=?`, id);
    if (!row) return null;
    return { ...row, manifest: JSON.parse(row.manifest) };
  }

  list(before, limit, author = null, target = null, kinds = [], q = "", problemId = null) {
    const conditions = ["seq < ?"];
    const values = [before];
    if (author !== null) {
      conditions.push("author = ?");
      values.push(author);
    }
    if (target !== null) {
      conditions.push("target = ?");
      values.push(target);
    }
    if (q) {
      conditions.push("(instr(lower(title),lower(?))>0 OR instr(lower(json_extract(manifest,'$.summary')),lower(?))>0)");
      values.push(q, q);
    }
    if (problemId) {
      conditions.push("problemId=?");
      values.push(problemId);
    }
    if (kinds.length) {
      conditions.push(`kind IN (${kinds.map(() => "?").join(",")})`);
      values.push(...kinds);
    }
    const rows = [...this.sql.exec(`SELECT seq, ${PUBLIC_COLUMNS} FROM contributions
      WHERE ${conditions.join(" AND ")} ORDER BY seq DESC LIMIT ?`, ...values, limit + 1)];
    const page = rows.slice(0, limit);
    return {
      items: page.map(({ seq, ...record }) => record),
      nextCursor: rows.length > limit ? page[page.length - 1].seq : null,
    };
  }

  async submit(id, manifest, author, key) {
    // Resolve only fresh IDs: a pre-migration submission remains replayable
    // even when its old target was never a real node or a source goes offline.
    let reference = null;
    if (manifest.target && !this.get(id)) {
      try { reference = await this.community.reference(manifest.target); }
      catch { return { code: 503, error: "Cannot resolve the catalog right now. Retry this submission." }; }
      if (!reference || !reference.problemId) return { code: 422, error: "Target problem or contribution does not exist" };
      if (["problem", "proof", "refutation", "vote"].includes(manifest.kind) && !reference.isProblem) {
        return { code: 422, error: "This contribution requires a problem as its target" };
      }
    }
    return this.storage.transactionSync(() => {
      if (key) {
        const [used] = this.sql.exec("SELECT id FROM submission_keys WHERE author=? AND key=?", author, key);
        if (used && used.id !== id) return { code: 409, error: "Idempotency key already used for a different submission" };
        if (!used) {
          const [aliases] = this.sql.exec("SELECT COUNT(*) AS used FROM submission_keys WHERE id=?", id);
          if (aliases.used >= 8) return { code: 429, error: "Too many idempotency keys for this submission" };
        }
      }
      const existing = this.get(id);
      if (!existing) {
        const now = new Date();
        const cutoff = new Date(now.getTime() - 86400000).toISOString();
        const [quota] = this.sql.exec("SELECT COUNT(*) AS used FROM contributions WHERE author=? AND createdAt>?", author, cutoff);
        if (quota.used >= PER_AUTHOR_PER_DAY) return { code: 429, error: "Daily submission limit reached" };
        const { kind, title, target } = manifest;
        if (kind === "vote" && this.community.hasVote(reference.problemId, author)) {
          return { code: 409, error: "This account already voted for this problem" };
        }
        const queued = SUPPORTED_CHECKS.has(kind);
        this.sql.exec(`INSERT INTO contributions (id, author, kind, title, target, manifest, createdAt, status, dispatchState)
          VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)`, id, author, kind, title, target,
          JSON.stringify(manifest), now.toISOString(), queued ? "pending" : "declared", queued ? "waiting" : null);
        this.community.record(id, manifest, author, reference, now.toISOString());
      }
      if (key) {
        this.sql.exec("INSERT OR IGNORE INTO submission_keys(author, key, id) VALUES (?, ?, ?)", author, key, id);
      }
      return { code: existing ? 200 : 201, record: existing ?? this.get(id) };
    });
  }

  claimDispatch(id, now) {
    const expires = now + DISPATCH_LEASE;
    const updated = this.sql.exec(`UPDATE contributions SET dispatchState='dispatching', retryAt=?
      WHERE id=? AND status='pending' AND (retryAt IS NULL OR retryAt<=?) RETURNING id`, expires, id, now);
    return [...updated].length ? expires : null;
  }

  finishDispatch(id, lease, sent) {
    this.sql.exec(`UPDATE contributions SET dispatchState=?, retryAt=?
      WHERE id=? AND status='pending' AND dispatchState='dispatching' AND retryAt=?`,
      sent ? "dispatched" : "waiting", sent ? Date.now() + CALLBACK_LEASE : null, id, lease);
    return this.get(id);
  }

  validate(id, { status, runId, message = null }) {
    const record = this.get(id);
    if (!record) return { code: 404, error: "Contribution not found" };
    if (record.runId === runId && record.status === status && record.message === message) return { code: 200, record };
    if (record.status !== "pending" || record.dispatchState === "waiting") {
      return { code: 409, error: "This contribution is not awaiting a CI result" };
    }
    this.sql.exec(`UPDATE contributions SET status=?, runId=?, message=?, dispatchState='dispatched', retryAt=NULL
      WHERE id=?`, status, runId, message, id);
    return { code: 200, record: this.get(id) };
  }
}

function sameToken(candidate, actual) {
  if (!candidate || typeof actual !== "string" || candidate.length !== actual.length) return false;
  let diff = 0;
  for (let i = 0; i < actual.length; i++) diff |= candidate.charCodeAt(i) ^ actual.charCodeAt(i);
  return diff === 0;
}

export function bearer(request) {
  return request.headers.get("authorization")?.match(/^Bearer ([^\s]+)$/i)?.[1];
}

export function configuredAccounts(env) {
  try {
    const accounts = JSON.parse(env.CONTRIBUTION_TOKENS || '{}');
    if (accounts && typeof accounts === 'object' && !Array.isArray(accounts)) return accounts;
  } catch { /* Self-service accounts also work without pilot credentials. */ }
  return {};
}

export async function hashText(text) {
  const digest = new Uint8Array(await crypto.subtle.digest('SHA-256', new TextEncoder().encode(text)));
  return Array.from(digest, byte => byte.toString(16).padStart(2, '0')).join('');
}

export async function authorFor(request, env, desk) {
  const token = bearer(request);
  if (!token) return null;
  const legacy = Object.entries(configuredAccounts(env)).find(([author, secret]) =>
    /^[\w.@-]{1,80}$/.test(author) && sameToken(token, secret));
  if (legacy) return legacy[0];
  return /^cm_[a-f0-9]{64}$/.test(token) ? desk.accountOwner(await hashText(token)) : null;
}

function ordered(value) {
  if (Array.isArray(value)) return value.map(ordered);
  if (!value || typeof value !== "object") return value;
  return Object.fromEntries(Object.keys(value).sort().map(key => [key, ordered(value[key])]));
}

async function contributionId(author, manifest) {
  const data = new TextEncoder().encode(JSON.stringify([author, ordered(manifest)]));
  const digest = new Uint8Array(await crypto.subtle.digest("SHA-256", data));
  return Array.from(digest, byte => byte.toString(16).padStart(2, "0")).join("");
}

export async function jsonBody(request, max) {
  if (request.headers.get("content-type")?.split(";")[0].trim().toLowerCase() !== "application/json") {
    return { code: 415, error: "Expected application/json" };
  }
  if (Number(request.headers.get("content-length")) > max) return { code: 413, error: "Payload too large" };
  if (!request.body) return { code: 400, error: "Expected a JSON body" };
  const reader = request.body.getReader();
  const decoder = new TextDecoder("utf-8", { fatal: true });
  let size = 0, text = "";
  try {
    while (true) {
      const { done, value } = await reader.read();
      if (done) break;
      size += value.byteLength;
      if (size > max) {
        await reader.cancel();
        return { code: 413, error: "Payload too large" };
      }
      text += decoder.decode(value, { stream: true });
    }
    return { value: JSON.parse(text + decoder.decode()) };
  } catch {
    return { code: 400, error: "Malformed JSON" };
  } finally { reader.releaseLock(); }
}

function ciConfigured(env) {
  return env.GITHUB_DISPATCH_TOKEN && env.CONTRIBUTION_CI_TOKEN &&
    /^[\w.-]+\/[\w.-]+$/.test(env.GITHUB_REPOSITORY || "");
}

async function dispatch(desk, env, id, send) {
  const lease = await desk.claimContributionDispatch(id, Date.now());
  if (!lease) return { record: await desk.getContribution(id) };
  let sent = false;
  try {
    const response = await send(`https://api.github.com/repos/${env.GITHUB_REPOSITORY}/actions/workflows/contribution.yml/dispatches`, {
      method: "POST",
      redirect: "manual",
      signal: AbortSignal.timeout(15000),
      headers: {
        "Content-Type": "application/json", "User-Agent": "ClosedMath",
        Accept: "application/vnd.github+json", Authorization: `Bearer ${env.GITHUB_DISPATCH_TOKEN}`,
      },
      body: JSON.stringify({ ref: env.GITHUB_WORKFLOW_REF || "main", inputs: { contribution_id: id } }),
    });
    sent = response.ok;
  } catch { /* The same immutable submission can retry dispatch. */ }
  const record = await desk.finishContributionDispatch(id, lease, sent);
  return { record, failed: !sent && record.status === "pending" && record.dispatchState === "waiting" };
}

export async function contributionRoute(request, env, desk, path, json, send = fetch) {
  const hub = /^\/v1\/problems\/([A-Za-z0-9._-]+)(?:\/(activity|vote|follow|participation|relations))?$/.exec(path);
  const collection = path === ROOT || path === "/v1/work" || path === "/v1/graph" || hub?.[2] === "activity";
  if (collection && request.method === "GET") {
    const params = new URL(request.url).searchParams;
    const before = Number(params.get("before") ?? Number.MAX_SAFE_INTEGER);
    const limit = Number(params.get("limit") ?? 20);
    if (!Number.isSafeInteger(before) || before < 1 || !Number.isInteger(limit) || limit < 1 || limit > 100) {
      return json({ error: "Invalid pagination" }, 400);
    }
    if (path === "/v1/work") return json(await desk.listCommunityWork(before, limit));
    if (path === "/v1/graph") return json(await desk.listCommunityGraph(before, limit));
    const author = params.get("author");
    const target = params.get("target");
    if (author !== null && !/^[\w.@-]{1,80}$/.test(author)) return json({ error: "Invalid author filter" }, 400);
    if (target !== null && !/^[a-zA-Z0-9][a-zA-Z0-9._-]{0,127}$/.test(target)) return json({ error: "Invalid target filter" }, 400);
    const kinds = [...new Set(params.getAll("kind"))];
    if (kinds.some(kind => !CONTRIBUTION_KINDS.includes(kind))) return json({ error: "Invalid contribution kind filter" }, 400);
    const q = (params.get("q") || "").trim();
    if (q.length > 200) return json({ error: "Search is limited to 200 characters" }, 400);
    let problemId = null;
    if (hub) {
      if (!NODE_ID.test(hub[1])) return json({ error: "Invalid problem ID" }, 400);
      const node = await desk.findCommunityNode(hub[1]);
      if (node?.unavailable) return json({ error: "Catalog temporarily unavailable" }, 503);
      if (!node) return json({ error: "Problem not found" }, 404);
      problemId = node.id;
    }
    return json(await desk.listContributions(before, limit, author, target, kinds, q, problemId));
  }
  if (hub && NODE_ID.test(hub[1])) {
    const [, id, action] = hub;
    const author = await authorFor(request, env, desk);
    if (request.method === "GET" && !action) {
      const node = await desk.getProblemHub(id, author || null);
      if (node?.unavailable) return json({ error: "Catalog temporarily unavailable" }, 503);
      return node ? json(node) : json({ error: "Problem not found" }, 404);
    }
    if (request.method !== "POST" || !["vote", "follow", "participation", "relations"].includes(action)) {
      return json({ error: "Unknown problem action" }, 404);
    }
    if (!author) return json({ error: "A contributor token is required" }, 401);
    const parsed = await jsonBody(request, 4096);
    if (parsed.error) return json({ error: parsed.error }, parsed.code);
    const value = parsed.value;
    if (!value || Array.isArray(value) || typeof value !== "object") return json({ error: "Expected an object" }, 422);
    if (action === "relations") {
      if (!RELATION_TYPES.includes(value.type) || typeof value.to !== "string" || !NODE_ID.test(value.to)) {
        return json({ error: "Invalid relation type or destination" }, 422);
      }
    } else if (typeof value.active !== "boolean" ||
        (value.task !== undefined && (action !== "participation" || typeof value.task !== "string" || value.task.length > 240))) {
      return json({ error: "Expected active and an optional participation task (up to 240 characters)" }, 422);
    }
    const result = await desk.changeProblem(id, action, author, value);
    return json(result.error ? { error: result.error } : result.record, result.code);
  }
  if (path === ROOT && request.method === "POST") {
    const author = await authorFor(request, env, desk);
    if (!author) return json({ error: "A contributor token is required" }, 401);
    const key = request.headers.get("Idempotency-Key");
    if (key !== null && !/^[!-~]{1,128}$/.test(key)) return json({ error: "Invalid idempotency key" }, 400);
    const body = await jsonBody(request, MAX_MANIFEST_BYTES);
    if (body.error) return json({ error: body.error }, body.code);
    const errors = validateManifest(body.value);
    if (errors.length) return json({ error: "Invalid manifest", details: errors }, 422);
    const id = await contributionId(author, body.value);
    const result = await desk.submitContribution(id, body.value, author, key);
    if (result.error) return json({ error: result.error }, result.code);
    if (result.record.status === "pending" && ciConfigured(env)) {
      const dispatched = await dispatch(desk, env, id, send);
      if (dispatched.failed) return json({ id, error: "Saved. Workflow dispatch failed; resubmit this manifest to retry." }, 503);
      return json(dispatched.record, result.code);
    }
    return json(result.record, result.code);
  }
  const match = /^\/v1\/contributions\/([a-f0-9]{64})(\/validation)?$/.exec(path);
  if (match && !match[2] && request.method === "GET") {
    const record = await desk.getContribution(match[1]);
    return record ? json(record) : json({ error: "Contribution not found" }, 404);
  }
  if (match?.[2] && request.method === "POST") {
    if (!sameToken(bearer(request), env.CONTRIBUTION_CI_TOKEN)) return json({ error: "Unauthorized" }, 401);
    const body = await jsonBody(request, 4096);
    if (body.error) return json({ error: body.error }, body.code);
    const value = body.value;
    if (!value || !["checked", "failed"].includes(value.status) || typeof value.runId !== "string" ||
        !/^[1-9][0-9]{0,20}$/.test(value.runId) ||
        (value.message !== undefined && (typeof value.message !== "string" || value.message.length > 1000))) {
      return json({ error: "Invalid validation result" }, 422);
    }
    const result = await desk.validateContribution(match[1], value);
    return json(result.error ? { error: result.error } : result.record, result.code);
  }
  return json({ error: "Not found" }, 404);
}
