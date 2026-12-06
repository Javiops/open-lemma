import test from "node:test";
import assert from "node:assert/strict";
import { DatabaseSync } from "node:sqlite";
import { Contributions, contributionRoute } from "../src/contributions.mjs";

const problem = {
  schemaVersion: 1, kind: "problem", title: "Test", summary: "A question.",
  target: "", source: { url: "https://example.org/paper", quote: "A question." }, files: [],
};
const proof = {
  ...problem, kind: "proof", target: "A0000_00000_01",
  files: [{ name: "Solution.lean", content: "import Mathlib" }],
};
const endpoint = "/v1/contributions";
const credentials = { alice: "local-only-alice", bob: "local-only-bob" };
const ci = { GITHUB_REPOSITORY: "test/project", GITHUB_DISPATCH_TOKEN: "local-only-dispatch", CONTRIBUTION_CI_TOKEN: "local-only-validator" };

function fixture(t, env = {}, send = () => { throw new Error("Unconfigured CI"); }) {
  const db = new DatabaseSync(":memory:");
  t.after(() => db.close());
  const storage = {
    sql: { exec: (query, ...values) => db.prepare(query).all(...values) },
    transactionSync(fn) {
      db.exec("BEGIN");
      try { const result = fn(); db.exec("COMMIT"); return result; }
      catch (err) { db.exec("ROLLBACK"); throw err; }
    },
  };
  const lookup = id => ["node-01", "node-02", "0000.00000-01"].includes(id)
    ? { id, title: id, summary: "Catalog statement", author: null, source: { url: "https://example.org/", quote: "Q" } }
    : null;
  const store = new Contributions(storage, lookup);
  const community = store.community;
  const desk = {
    findCommunityNode: id => community.find(id),
    getProblemHub: async (id, author) => { const node = await community.node(id); return node && community.detail(node, author); },
    changeProblem: (...args) => community.change(...args),
    listCommunityGraph: (...args) => community.graph(...args),
    listCommunityWork: (...args) => community.work(...args),
    submitContribution: store.submit.bind(store), listContributions: store.list.bind(store),
    getContribution: store.get.bind(store), claimContributionDispatch: store.claimDispatch.bind(store),
    finishContributionDispatch: store.finishDispatch.bind(store), validateContribution: store.validate.bind(store),
  };
  return async function call(path = endpoint, body, token, key) {
    const headers = { "Content-Type": "application/json" };
    if (token) headers.Authorization = "Bearer " + token;
    if (key) headers["Idempotency-Key"] = key;
    const url = new URL(path, "https://worker.example");
    const request = new Request(url, { method: body === undefined ? "GET" : "POST", headers, body: JSON.stringify(body) });
    return contributionRoute(request, { CONTRIBUTION_TOKENS: JSON.stringify(credentials), ...env }, desk, url.pathname,
      (data, status = 200) => ({ data, status }), send);
  };
}

test("immutable, per-account, idempotent submissions and public cursor pagination", async t => {
  const call = fixture(t);
  const a = await call(endpoint, problem, credentials.alice, "one");
  assert.equal(a.status, 201);
  assert.equal(a.data.author, "alice");
  assert.equal(a.data.status, "declared");
  const reversed = Object.fromEntries(Object.entries(problem).reverse());
  const repeat = await call(endpoint, reversed, credentials.alice, "one");
  assert.equal(repeat.status, 200);
  assert.deepEqual(repeat.data, a.data);
  assert.equal((await call(endpoint, { ...problem, title: "Changed" }, credentials.alice, "one")).status, 409);
  const b = await call(endpoint, problem, credentials.bob, "one");
  assert.notEqual(b.data.id, a.data.id);
  const first = await call(endpoint + "?limit=1");
  assert.equal(first.data.items[0].id, b.data.id);
  assert.equal(first.data.items[0].manifest, undefined);
  const next = await call(endpoint + "?before=" + first.data.nextCursor + "&limit=1");
  assert.equal(next.data.items[0].id, a.data.id);
  assert.equal(next.data.nextCursor, null);
  assert.deepEqual((await call(endpoint + "/" + a.data.id)).data, a.data);
});

test("reject unauthorized, oversized and client-declared verification; keep unsupported kinds declared", async t => {
  const call = fixture(t);
  assert.equal((await call(endpoint, problem)).status, 401);
  assert.equal((await call(endpoint, { ...problem, status: "checked" }, credentials.alice)).status, 422);
  assert.equal((await call(endpoint, { ...problem, summary: "x".repeat(262145) }, credentials.alice)).status, 413);
  assert.equal((await call(endpoint, { ...proof, kind: "partial" }, credentials.alice)).data.status, "declared");
  const pending = await call(endpoint, proof, credentials.alice);
  assert.equal(pending.data.status, "pending");
  assert.equal(pending.data.dispatchState, "waiting");
  assert.equal((await call(endpoint + "/" + pending.data.id + "/validation", { status: "checked", runId: "1" }, credentials.alice)).status, 401);
  assert.equal((await call(endpoint + "?limit=0")).status, 400);
});

test("recover a failed dispatch, suppress concurrent duplicate requests, authenticate terminal result", async t => {
  let dispatches = 0, release, begun;
  const running = new Promise(resolve => { begun = resolve; });
  const call = fixture(t, ci, async (url, init) => {
    // workerd at the pilot compatibility date supports manual redirect handling.
    assert.equal(init.redirect, "manual");
    dispatches++;
    assert.equal(url, "https://api.github.com/repos/test/project/actions/workflows/contribution.yml/dispatches");
    const { ref, inputs } = JSON.parse(init.body);
    assert.equal(ref, "main");
    assert.match(inputs.contribution_id, /^[0-9a-f]{64}$/);
    if (dispatches === 1) return new Response(null, { status: 503 });
    begun();
    await new Promise(resolve => { release = resolve; });
    return new Response(null, { status: 204 });
  });
  const failure = await call(endpoint, proof, credentials.alice);
  assert.equal(failure.status, 503);
  const callback = endpoint + "/" + failure.data.id + "/validation";
  const result = { status: "checked", runId: "123", message: "Validated." };
  assert.equal((await call(callback, result, ci.CONTRIBUTION_CI_TOKEN)).status, 409);
  const retry = call(endpoint, proof, credentials.alice);
  await running;
  const concurrent = await call(endpoint, proof, credentials.alice);
  assert.equal(concurrent.data.dispatchState, "dispatching");
  release();
  assert.equal((await retry).data.dispatchState, "dispatched");
  assert.equal((await call(endpoint, proof, credentials.alice)).data.dispatchState, "dispatched");
  assert.equal(dispatches, 2);
  assert.equal((await call(callback, result, credentials.alice)).status, 401);
  assert.equal((await call(callback, { ...result, status: "closed" }, ci.CONTRIBUTION_CI_TOKEN)).status, 422);
  const checked = await call(callback, result, ci.CONTRIBUTION_CI_TOKEN);
  assert.equal(checked.data.status, "checked");
  assert.equal(checked.data.message, result.message);
  assert.deepEqual((await call(callback, result, ci.CONTRIBUTION_CI_TOKEN)).data, checked.data);
  assert.equal((await call(callback, { ...result, status: "failed" }, ci.CONTRIBUTION_CI_TOKEN)).status, 409);
});

test("activity feeds paginate inside their author and target filters", async t => {
  const call = fixture(t);
  const a = await call(endpoint, { ...problem, kind: "comment", target: "node-01" }, credentials.alice);
  const b = await call(endpoint, { ...problem, kind: "comment", target: "node-01" }, credentials.bob);
  const c = await call(endpoint, { ...problem, kind: "attempt", target: "node-02" }, credentials.alice);
  const d = await call(endpoint, { ...problem, kind: "review", target: "node-01" }, credentials.alice);
  for (const [filters, expected] of [
    ["author=alice", [d, c, a]], ["target=node-01", [d, b, a]],
    ["author=alice&target=node-01", [d, a]], ["author=bob&target=node-02", []],
    ["target=node-01&kind=review", [d]], ["target=node-02&kind=review", []],
    ["kind=review&kind=attempt", [d, c]],
    ["author=alice&target=node-01&kind=comment&kind=review&kind=review", [d, a]],
  ]) {
    let cursor = null;
    const ids = [];
    do {
      const result = await call(endpoint + "?" + filters + "&limit=1" + (cursor ? "&before=" + cursor : ""));
      assert.equal(result.status, 200);
      ids.push(...result.data.items.map(item => item.id));
      cursor = result.data.nextCursor;
    } while (cursor && ids.length <= expected.length);
    assert.deepEqual(ids, expected.map(result => result.data.id));
    assert.equal(cursor, null);
  }
  assert.equal((await call(endpoint + "?author=alice%20smith")).status, 400);
  assert.equal((await call(endpoint + "?target=")).status, 400);
  assert.equal((await call(endpoint + "?kind=")).status, 400);
  assert.equal((await call(endpoint + "?kind=review&kind=invalid")).status, 400);
});

test("indexed activity scans preserve cursor order", () => {
  const db = new DatabaseSync(":memory:");
  try {
    new Contributions({ sql: { exec: (query, ...values) => db.prepare(query).all(...values) }, transactionSync: fn => fn() });
    for (const column of ["author", "target", "kind"]) {
      const plan = db.prepare(`EXPLAIN QUERY PLAN SELECT seq FROM contributions
        WHERE ${column}=? AND seq<? ORDER BY seq DESC LIMIT 20`).all("value", 999);
      assert.match(plan.map(row => row.detail).join(" "), new RegExp("submissions_" + column + "_activity"));
    }
  } finally { db.close(); }
});

test("problem, child, conversation, review and relation resolve across public feeds", async t => {
  const call = fixture(t);
  const { alice, bob } = credentials;
  const root = (await call(endpoint, problem, alice)).data;
  const child = (await call(endpoint, { ...problem, target: root.id, title: "Special case" }, alice)).data;
  const atRoot = "/v1/problems/" + root.id, atChild = "/v1/problems/" + child.id;
  assert.equal((await call(atChild)).data.parent.id, root.id);
  assert.deepEqual((await call(atRoot)).data.children.map(row => [row.id, row.title]), [[child.id, "Special case"]]);
  const first = (await call(endpoint, { ...problem, kind: "comment", target: root.id, summary: "Discussion" }, alice)).data;
  const reply = (await call(endpoint, { ...problem, kind: "comment", target: first.id, summary: "Response" }, bob)).data;
  assert.equal(reply.problemId, root.id);
  const page = await call(atRoot + "/activity?kind=comment&limit=1");
  assert.equal(page.data.items[0].id, reply.id);
  assert.equal(page.data.items[0].summary, "Response");
  assert.equal((await call(atRoot + "/activity?kind=comment&before=" + page.data.nextCursor)).data.items[0].id, first.id);
  assert.deepEqual((await call(atChild + "/activity?kind=comment")).data.items, []);
  const p = (await call(endpoint, { ...proof, target: "node-01" }, alice)).data;
  const review = (await call(endpoint, { ...problem, kind: "review", target: p.id }, bob)).data;
  assert.equal((await call("/v1/problems/node-01/activity?kind=review")).data.items[0].id, review.id);
  assert.equal((await call(endpoint, { ...problem, kind: "comment", target: "no-such-node" }, alice)).status, 422);
  assert.equal((await call(endpoint, { ...problem, target: p.id }, alice)).status, 422);
  assert.equal((await call("/v1/problems/no-such-node")).status, 404);
  const relation = await call(atRoot + "/relations", { to: "node-01", type: "reduces_to" }, bob);
  assert.equal(relation.status, 201);
  assert.equal(relation.data.status, "declared");
  assert.equal((await call(atRoot + "/relations", { to: "node-01", type: "reduces_to" }, bob)).status, 200);
  assert.equal((await call("/v1/problems/node-01")).data.relations[0].from, root.id);
  assert.equal((await call(atRoot + "/relations", { to: first.id, type: "uses" }, bob)).status, 422);
  assert.equal((await call(atRoot + "/relations", { to: root.id, type: "uses" }, bob)).status, 422);
  const edges = (await call("/v1/graph")).data.items;
  assert.equal(edges.find(e => e.id === relation.data.id).to, "node-01");
  assert.equal(edges.find(e => e.id === child.id).type, "subproblem_of");
  assert.equal(edges.find(e => e.id === child.id).title, "Special case");
  assert.equal(edges.find(e => e.id === child.id).toTitle, "Test");
  assert.equal(edges.find(e => e.id === reply.id).to, first.id);
  assert.equal((await call(endpoint + "?kind=problem&q=SPECIAL")).data.items[0].id, child.id);
});

test("interest, following and participation are reversible and unique per account", async t => {
  const call = fixture(t);
  const { alice, bob } = credentials;
  const hub = "/v1/problems/node-01";
  assert.equal((await call(hub + "/vote", { active: true })).status, 401);
  for (const token of [alice, alice, bob]) await call(hub + "/vote", { active: true }, token);
  assert.equal((await call(hub)).data.interestCount, 2);
  assert.equal((await call(endpoint, { ...problem, kind: "vote", target: "node-01" }, alice)).status, 409);
  assert.equal((await call(hub)).data.viewer.voted, false);
  assert.equal((await call(hub, undefined, alice)).data.viewer.voted, true);
  assert.equal((await call(hub + "/vote", { active: false }, bob)).data.interestCount, 1);
  await call(hub + "/follow", { active: true }, bob);
  assert.equal((await call(hub, undefined, bob)).data.viewer.following, true);
  await call(hub + "/participation", { active: true, task: "Search for a witness" }, bob);
  await call(hub + "/participation", { active: true, task: "Check my bound" }, bob);
  const work = (await call("/v1/work")).data.items;
  assert.equal(work.length, 1);
  assert.equal(work[0].task, "Check my bound");
  assert.equal(work[0].problemId, "node-01");
  assert.equal((await call(hub)).data.participants.length, 1);
  await call(hub + "/participation", { active: false }, bob);
  assert.deepEqual((await call("/v1/work")).data.items, []);
  assert.equal((await call(hub + "/follow", { active: false }, bob)).data.followerCount, 0);
});

test("legacy submissions acquire roots, graph links and deduplicated historical votes", () => {
  const db = new DatabaseSync(":memory:");
  try {
    db.exec(`CREATE TABLE contributions (seq INTEGER PRIMARY KEY, id TEXT UNIQUE, author TEXT, kind TEXT, title TEXT,
      target TEXT, manifest TEXT, createdAt TEXT, status TEXT, dispatchState TEXT, retryAt INTEGER, runId TEXT, message TEXT)`);
    const insert = db.prepare("INSERT INTO contributions(id,kind,target,author,createdAt,status,title,manifest) VALUES (?,?,?,'alice','2026','declared','T','{}')");
    for (const [id,kind,target] of [["p","proof","A0000_00000_01"],["r","review","p"],["c","comment","r"],
      ["v1","vote","0000.00000-01"],["v2","vote","0000.00000-01"]]) insert.run(id,kind,target);
    const storage = { sql: { exec: (query, ...args) => db.prepare(query).all(...args) }, transactionSync: fn => fn() };
    for (let i = 0; i < 2; i++) {
      const c = new Contributions(storage);
      assert.equal(c.get("c").problemId, "0000.00000-01");
      assert.equal(c.community.graph(Number.MAX_SAFE_INTEGER, 20).items.length, 5);
      assert.equal(c.community.detail({ id: "0000.00000-01" }, "alice").interestCount, 1);
    }
  } finally { db.close(); }
});
