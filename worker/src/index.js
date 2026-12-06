// Claim desk: leases problems to agents so that a fleet does not pile onto one problem.
//
// Volunteers (problems of the published Lean queue, /api/queue.json):
//   POST /claim      {login, agent, prefer?}      -> {id, module, lease, expires} | {empty: true}
//   POST /heartbeat  {lease}                      -> {expires}
//   POST /release    {lease, outcome, pr?}        -> {ok: true}
//   GET  /status                                  -> {queue, working, attacks, queued, next?}
//
// Owner queue (any catalog problem; the maintainer's own machines). Needs the header
// "authorization: Bearer <OWNER_TOKEN>" (set with: npx wrangler secret put OWNER_TOKEN):
//   POST /queue/add     {items: [{id, priority?, title?}]}  -> {added, size}
//   POST /queue/remove  {ids: [...]}                        -> {removed, size}
//   POST /queue/claim   {machine, agent, prefer?}           -> {id, title, lease, expires} | {empty: true} | {error, by}
//   GET  /queue                                             -> {size, items: [...], done: [...]}
// Owner leases use /heartbeat and /release like the others. Releasing with outcome "error" or "interrupted" puts
// the problem back in the queue; any other outcome removes it and records it as done, so no machine takes it again.
//
// A lease lasts 20 minutes and is renewed by a heartbeat. The desk only coordinates: it decides nothing
// about credit. A result counts when its pull request passes CI, whoever held the lease.
import { fidelityRoute, makeFidelity } from "./fidelity.mjs";
import { Accounts, accountRoute } from "./accounts.mjs";
import { DurableObject } from "cloudflare:workers";
import { libraryRoute } from "./library.mjs";
import { Matching, StaticDiscovery, matchingRoute } from "./matching.mjs";
import { catalogProblem } from "./community.mjs";
import { Contributions, contributionRoute } from "./contributions.mjs";

const LEASE_MS = 20 * 60 * 1000;
const MAX_PER_LOGIN = 16;
const RETRY = new Set(["error", "interrupted"]);
const CORS = { "access-control-allow-origin": "*", "access-control-allow-headers": "content-type, authorization, idempotency-key", "access-control-allow-methods": "GET, POST, OPTIONS" };
const json = (body, status = 200) => new Response(JSON.stringify(body), { status, headers: { "content-type": "application/json", ...CORS } });
const clean = (s, n) => String(s || "").replace(/[^\w .@()\/+-]/g, "").slice(0, n);
const cleanText = (s, n) => String(s || "").replace(/[\u0000-\u001f<>]/g, "").slice(0, n);

export class Desk extends DurableObject {
  queue = { at: 0, ids: new Map() };

  #contributions;
  #accounts;
  #matches;
  #fidelity;
  get #audits() { return this.#fidelity ??= makeFidelity(this.ctx.storage,this.env,this.#submissions); }
  fidelityKey() { return this.#audits.publicKey(); }
  fidelityJob(id) { return this.#audits.job(id); }
  fidelityReceipt(id) { return this.#audits.receipt(id); }
  fidelityList(filters,before,limit) { return this.#audits.list(filters,before,limit); }
  fidelityOpen(input,author,key) { return this.#audits.open(input,author,key); }
  fidelitySubmit(id,author,value) { return this.#audits.submit(id,author,value); }
  get #discovery() {
    this.#submissions; // Ensure the contribution/graph schema exists for old and fresh desks.
    return this.#matches ??= new Matching(this.ctx.storage, new StaticDiscovery(this.env.SITE));
  }
  async refreshMatches() {
    const m = this.#discovery;
    await m.refresh();
    if (m.backlog() && await this.ctx.storage.getAlarm() === null) {
      await this.ctx.storage.setAlarm(Date.now() + (m.catalogReady ? 1000 : 30000));
    }
  }
  async alarm() { await this.refreshMatches(); }
  async matchList(id, before, limit) { await this.refreshMatches(); return this.#discovery.list(id, before, limit); }
  async matchInventory(role, before, limit) { await this.refreshMatches(); return this.#discovery.inventory(role, before, limit); }
  async matchEntity(id) { await this.refreshMatches(); return this.#discovery.entity(id); }
  async matchDetail(id) { await this.refreshMatches(); return this.#discovery.get(id); }
  async proposeMatch(value, author) { await this.refreshMatches(); return this.#discovery.propose(value, author); }
  async attestMatch(id, value) { await this.refreshMatches(); return this.#discovery.attest(id, value); }
  get #members() { return this.#accounts ??= new Accounts(this.ctx.storage); }
  accountOwner(hash) { return this.#members.owner(hash); }
  registerAccount(handle, hash, bucket, now) {
    this.#submissions; // The historical author index also reserves existing handles.
    return this.#members.create(handle, hash, bucket, now);
  }
  rotateAccount(previous, next) { return this.#members.rotate(previous, next); }


  get #submissions() {
    return this.#contributions ??= new Contributions(this.ctx.storage, id => catalogProblem(id, this.env.SITE));
  }

  getContribution(id) { return this.#submissions.get(id); }
  listContributions(before, limit, author, target, kinds, q, problemId) {
    return this.#submissions.list(before, limit, author, target, kinds, q, problemId);
  }
  listCommunityGraph(before, limit) { return this.#submissions.community.graph(before, limit); }
  listCommunityWork(before, limit) { return this.#submissions.community.work(before, limit); }
  findCommunityNode(id) { return this.#submissions.community.find(id); }
  async getProblemHub(id, author) {
    const c = this.#submissions.community, node = await c.find(id);
    return !node || node.unavailable ? node : c.detail(node, author);
  }
  async changeProblem(id, action, author, value) {
    const result = await this.#submissions.community.change(id, action, author, value);
    if (action === "relations" && result.code === 201) this.ctx.waitUntil(this.refreshMatches());
    return result;
  }
  async submitContribution(id, manifest, author, key) {
    const result = await this.#submissions.submit(id, manifest, author, key);
    if (result.record) this.ctx.waitUntil(this.refreshMatches());
    return result;
  }
  claimContributionDispatch(id, now) { return this.#submissions.claimDispatch(id, now); }
  finishContributionDispatch(id, lease, sent) { return this.#submissions.finishDispatch(id, lease, sent); }
  validateContribution(id, result) { return this.#submissions.validate(id, result); }

  async problems() {
    if (Date.now() - this.queue.at > 120000) {
      try {
        const r = await fetch(this.env.SITE + "/api/queue.json", { cf: { cacheTtl: 60 } });
        const q = await r.json();
        this.queue = { at: Date.now(), ids: new Map(q.problems.map((p) => [p.id, p.module])) };
      } catch (e) { this.queue.at = Date.now() - 90000; }
    }
    return this.queue.ids;
  }

  leases() {
    const now = Date.now(), live = [];
    for (const [key, v] of this.ctx.storage.kv.list({ prefix: "lease:" })) {
      if (v.expires < now) this.ctx.storage.kv.delete(key); else live.push({ lease: key.slice(6), ...v });
    }
    return live;
  }

  async claim(login, agent, prefer) {
    const ids = await this.problems(), live = this.leases();
    if (live.filter((l) => l.login === login).length >= MAX_PER_LOGIN) return { error: "too many problems in progress for this login" };
    const tried = new Set(this.ctx.storage.kv.get("tried:" + login) || []);
    const load = new Map();
    for (const l of live) load.set(l.id, (load.get(l.id) || 0) + 1);
    // Free problems first, then the ones with the fewest agents on them; never one this login gave up on or holds.
    const mine = new Set(live.filter((l) => l.login === login).map((l) => l.id));
    const open = [...ids.keys()].filter((id) => !tried.has(id) && !mine.has(id));
    if (!open.length) return { empty: true };
    let id = prefer && open.includes(prefer) ? prefer : null;
    if (!id) {
      const min = Math.min(...open.map((x) => load.get(x) || 0));
      const best = open.filter((x) => (load.get(x) || 0) === min);
      id = best[Math.floor(Math.random() * best.length)];
    }
    const lease = crypto.randomUUID(), expires = Date.now() + LEASE_MS;
    this.ctx.storage.kv.put("lease:" + lease, { id, login, agent, since: Date.now(), expires });
    return { id, module: ids.get(id), lease, expires };
  }

  heartbeat(lease) {
    const v = this.ctx.storage.kv.get("lease:" + lease);
    if (!v) return { error: "unknown or expired lease" };
    v.expires = Date.now() + LEASE_MS;
    this.ctx.storage.kv.put("lease:" + lease, v);
    return { expires: v.expires };
  }

  release(lease, outcome) {
    const v = this.ctx.storage.kv.get("lease:" + lease);
    if (!v) return { ok: true };
    this.ctx.storage.kv.delete("lease:" + lease);
    if (v.kind === "owner") {
      // Owner queue: a finished attack leaves the queue for good; an interrupted one goes back.
      if (!RETRY.has(outcome)) {
        this.ctx.storage.kv.delete("oq:" + v.id);
        this.ctx.storage.kv.put("done:" + v.id, { id: v.id, outcome: outcome || "done", by: v.login, at: Date.now() });
      }
      return { ok: true };
    }
    if (outcome !== "submitted") {
      const tried = (this.ctx.storage.kv.get("tried:" + v.login) || []).filter((x) => x !== v.id).slice(-400);
      tried.push(v.id);
      this.ctx.storage.kv.put("tried:" + v.login, tried);
    }
    return { ok: true };
  }

  // ---------- owner queue ----------

  ownerQueue() {
    const items = [];
    for (const [, v] of this.ctx.storage.kv.list({ prefix: "oq:" })) items.push(v);
    // Highest priority first, then oldest first.
    return items.sort((a, b) => (b.priority || 0) - (a.priority || 0) || a.added - b.added);
  }

  queueAdd(items, by) {
    let added = 0;
    for (const it of (Array.isArray(items) ? items : []).slice(0, 500)) {
      const id = clean(it && it.id, 60);
      if (!id || this.ctx.storage.kv.get("done:" + id)) continue;
      const old = this.ctx.storage.kv.get("oq:" + id);
      const priority = Number.isFinite(+it.priority) ? Math.max(-1000, Math.min(1000, +it.priority)) : (old ? old.priority : 0);
      this.ctx.storage.kv.put("oq:" + id, { id, priority, title: cleanText(it.title, 160) || (old ? old.title : ""), added: old ? old.added : Date.now(), by: old ? old.by : by });
      if (!old) added++;
    }
    return { added, size: this.ownerQueue().length };
  }

  queueRemove(ids) {
    let removed = 0;
    for (const raw of (Array.isArray(ids) ? ids : []).slice(0, 500)) {
      const id = clean(raw, 60);
      if (id && this.ctx.storage.kv.get("oq:" + id)) { this.ctx.storage.kv.delete("oq:" + id); removed++; }
    }
    return { removed, size: this.ownerQueue().length };
  }

  queueClaim(machine, agent, prefer) {
    const live = this.leases(), held = new Map(live.map((l) => [l.id, l]));
    let item = null;
    if (prefer) {
      if (held.has(prefer)) return { error: "taken", by: held.get(prefer).login };
      if (this.ctx.storage.kv.get("done:" + prefer)) return { error: "done", by: this.ctx.storage.kv.get("done:" + prefer).by };
      item = this.ctx.storage.kv.get("oq:" + prefer) || { id: prefer, title: "" };
    } else {
      item = this.ownerQueue().find((q) => !held.has(q.id)) || null;
      if (!item) return { empty: true };
    }
    const lease = crypto.randomUUID(), expires = Date.now() + LEASE_MS;
    this.ctx.storage.kv.put("lease:" + lease, { id: item.id, login: machine, agent, since: Date.now(), expires, kind: "owner", title: item.title || "" });
    return { id: item.id, title: item.title || "", lease, expires };
  }

  queueList() {
    const done = [];
    for (const [, v] of this.ctx.storage.kv.list({ prefix: "done:" })) done.push(v);
    done.sort((a, b) => b.at - a.at);
    return { size: this.ownerQueue().length, items: this.ownerQueue().slice(0, 500), done: done.slice(0, 200) };
  }

  async status(showNext) {
    const ids = await this.problems(), live = this.leases(), held = new Set(live.map((l) => l.id)), q = this.ownerQueue();
    const out = {
      queue: ids.size,
      working: live.filter((l) => ids.has(l.id)).map((l) => ({ id: l.id, login: l.login, agent: l.agent, since: new Date(l.since).toISOString() })),
      attacks: live.map((l) => ({ id: l.id, machine: l.login, agent: l.agent, kind: l.kind || "queue", since: new Date(l.since).toISOString() })),
      queued: q.filter((x) => !held.has(x.id)).length,
    };
    if (showNext) out.next = q.filter((x) => !held.has(x.id)).slice(0, 10).map((x) => ({ id: x.id, title: x.title, priority: x.priority }));
    return out;
  }
}

function owner(request, env) {
  const token = env.OWNER_TOKEN || "";
  const got = (request.headers.get("authorization") || "").replace(/^Bearer\s+/i, "");
  if (!token) return "owner queue is not configured (set OWNER_TOKEN)";
  if (got.length !== token.length) return "unauthorized";
  let diff = 0;
  for (let i = 0; i < token.length; i++) diff |= token.charCodeAt(i) ^ got.charCodeAt(i);
  return diff ? "unauthorized" : null;
}

export default {
  async fetch(request, env) {
    if (request.method === "OPTIONS") return new Response(null, { headers: CORS });
    const path = new URL(request.url).pathname.replace(/\/+$/, ""), desk = env.DESK.getByName("main");
    try {
      if (path.startsWith("/v1/fidelity/")) return await fidelityRoute(request, env, desk, path, json);
      if (path === "/v1/accounts" || path.startsWith("/v1/accounts/")) {
        const response = await accountRoute(request, env, desk, path, json);
        response.headers.set("Cache-Control", "no-store");
        return response;
      }
      if (path === "/v1/library" || path.startsWith("/v1/library/")) return await libraryRoute(request, env.SITE, path, json);
      if (path === "/v1/matches" || path.startsWith("/v1/matches/") || path === "/v1/match-entities" || path.startsWith("/v1/match-entities/")) {
        return await matchingRoute(request, env, desk, path, json);
      }
      if (path === "/v1/contributions" || path.startsWith("/v1/contributions/") ||
          path.startsWith("/v1/problems/") || path === "/v1/work" || path === "/v1/graph") {
        return await contributionRoute(request, env, desk, path, json);
      }
      if (request.method === "GET" && (path === "/status" || path === "")) return json(await desk.status(env.PUBLIC_QUEUE === "true"));
      if (path.startsWith("/queue")) {
        const denied = owner(request, env);
        if (denied) return json({ error: denied }, denied === "unauthorized" ? 401 : 503);
        if (request.method === "GET" && path === "/queue") return json(await desk.queueList());
        if (request.method !== "POST") return json({ error: "not found" }, 404);
        const body = await request.json().catch(() => ({}));
        if (path === "/queue/add") return json(await desk.queueAdd(body.items, clean(body.machine, 40) || "owner"));
        if (path === "/queue/remove") return json(await desk.queueRemove(body.ids));
        if (path === "/queue/claim") {
          const machine = clean(body.machine, 40);
          if (!machine) return json({ error: "machine is required" }, 400);
          const r = await desk.queueClaim(machine, clean(body.agent, 60), clean(body.prefer, 60) || null);
          return json(r, r.error ? 409 : 200);
        }
        return json({ error: "not found" }, 404);
      }
      if (request.method !== "POST") return json({ error: "not found" }, 404);
      const body = await request.json().catch(() => ({}));
      if (path === "/claim") {
        const login = clean(body.login, 40);
        if (!login) return json({ error: "login is required" }, 400);
        const r = await desk.claim(login, clean(body.agent, 60), clean(body.prefer, 60) || null);
        return json(r, r.error ? 429 : 200);
      }
      if (path === "/heartbeat") return json(await desk.heartbeat(clean(body.lease, 40)));
      if (path === "/release") return json(await desk.release(clean(body.lease, 40), clean(body.outcome, 20)));
      return json({ error: "not found" }, 404);
    } catch (e) {
      return json({ error: "desk error" }, 500);
    }
  },
};
