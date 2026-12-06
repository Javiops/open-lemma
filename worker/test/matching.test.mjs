import test from "node:test";
import assert from "node:assert/strict";
import { DatabaseSync } from "node:sqlite";
import { Contributions } from "../src/contributions.mjs";
import { Matching, matchingRoute } from "../src/matching.mjs";
import { writeDiscoveryIndex } from "../../site/discovery-index.mjs";
import { StaticDiscovery } from "../src/matching.mjs";

const source = { url: "", quote: "" },
  phrase = "symplectic nilpotent filtrations";
const id = (n) => n.toString(16).padStart(64, "0");
function fixture(t) {
  const db = new DatabaseSync(":memory:");
  t.after(() => db.close());
  const storage = {
    sql: { exec: (sql, ...args) => db.prepare(sql).all(...args) },
    transactionSync(fn) {
      db.exec("BEGIN");
      try {
        const out = fn();
        db.exec("COMMIT");
        return out;
      } catch (e) {
        db.exec("ROLLBACK");
        throw e;
      }
    },
  };
  const files = new Map(),
    catalog = new StaticDiscovery("https://local.test", async (url) => {
      const value = files.get(url.pathname.slice(1));
      return new Response(value ?? "", { status: value ? 200 : 404 });
    });
  const build = (problems = [], library = []) => {
    writeDiscoveryIndex((k, v) => files.set(k, v), problems, library);
    catalog.expires = 0;
  };
  build();
  const receipts = new Contributions(storage, () => null),
    m = new Matching(storage, catalog);
  async function add(n, kind, title, target = "") {
    const r = await receipts.submit(
      id(n),
      { schemaVersion: 1, kind, target, title, summary: title, source, files: [] },
      "unit-test",
      "",
    );
    assert.equal(r.code, 201);
  }
  async function drain() {
    for (let i = 0; i < 100; i++) {
      await m.refresh();
      if (!m.backlog()) return;
    }
    assert.fail("pending index");
  }
  return { m, add, build, drain, receipts, storage, catalog };
}

for (const order of ["question first", "result first"])
  test("cross-root discovery, replay and restart: " + order, async (t) => {
    const { m, add, drain, receipts, storage, catalog } = fixture(t);
    await add(1, "problem", "Local host");
    const addQ = () => add(2, "problem", phrase),
      addR = () => add(3, "lemma", phrase, id(1));
    if (order === "question first") {
      await addQ();
      await drain();
      await addR();
    } else {
      await addR();
      await drain();
      await addQ();
    }
    await add(4, "problem", "Voronoi triangulation");
    await drain();
    const first = m.list(id(2), Infinity, 10).items;
    assert.equal(first.length, 1);
    const pair = first[0];
    assert.equal(pair.result.id, id(3));
    assert.equal(pair.question.id, id(2));
    assert.equal(pair.status, "candidate");
    assert.equal(pair.direction, "result_to_question");
    assert.deepEqual(pair.origins, ["index"]);
    assert.equal(pair.reasons[0].kind, "terms");
    assert.deepEqual(
      m.list(id(3), Infinity, 10).items.map((x) => x.id),
      [pair.id],
    );
    assert.equal(m.list(id(4), Infinity, 10).items.length, 0);
    assert.equal(m.list(id(1), Infinity, 10).items.length, 0);
    assert.equal(new Matching(storage, catalog).get(pair.id).status, "candidate");
    assert.equal(receipts.get(id(2)).status, "declared");
    const input = {
      questionId: id(2),
      resultId: id(3),
      questionVersion: id(2),
      resultVersion: id(3),
      method: "local",
      reason: "inspected terms",
    };
    assert.equal((await m.propose({ ...input, resultVersion: id(99) }, "author")).code, 409);
    await m.propose(input, "author");
    await m.propose(input, "author");
    assert.equal(m.get(pair.id).evidence.length, 1);
    assert.equal(m.get(pair.id).status, "proposed");
    assert.equal((await m.attest(pair.id, { ...input, questionId: id(4) })).code, 409);
    const proof = {
      ...input,
      relation: "uses",
      evidenceUrl: "https://example.test/receipt",
      checkerVersion: "test-v1",
      certificateSha256: id(77),
    };
    const route = (token) =>
      matchingRoute(
        new Request("https://local.test/v1/matches/" + pair.id + "/verification", {
          method: "POST",
          headers: { Authorization: "Bearer " + token, "Content-Type": "application/json" },
          body: JSON.stringify(proof),
        }),
        { MATCH_VERIFIER_TOKEN: "certificate-fixture", CONTRIBUTION_CI_TOKEN: "proof-ci" },
        { attestMatch: (...args) => m.attest(...args) },
        "/v1/matches/" + pair.id + "/verification",
        (body, status = 200) => ({ body, status }),
      );
    assert.equal((await route("proof-ci")).status, 401);
    assert.equal((await route("contributor")).status, 401);
    assert.equal((await route("certificate-fixture")).body.status, "verified");
    assert.equal(receipts.get(id(2)).status, "declared");
  });
test("library retrieval in both directions and removal after source revision changes", async (t) => {
  const { m, build, add, drain, catalog } = fixture(t);
  const paper = { title: "Algebra", url: "https://example.test/article" };
  const q = { id: "catalog-q", statement: phrase, paper, status: "open" };
  const result = {
    id: "lean-" + id(50),
    version: id(8),
    kind: "theorem",
    qualifiedName: "Nat.pair",
    typeText: phrase,
  };
  build([q], [result]);
  await drain();
  const [base] = m.list(q.id, Infinity, 10).items;
  assert.equal(base.result.origin, "library");
  assert.equal((await catalog.opposite(await catalog.entity(q.id)))[0].id, result.id);
  assert.equal((await catalog.opposite(await catalog.entity(result.id)))[0].id, q.id);
  await add(1, "problem", phrase);
  await drain();
  assert.equal(m.list(id(1), Infinity, 10).items[0].result.id, result.id);
  build([q], []);
  await drain();
  assert.equal(m.list(id(1), Infinity, 10).items.length, 0);
  assert.equal(m.get(base.id).current, false);
});

test("adjacency pagination spans shard pages and preserves unresolved origins", async () => {
  const { LeanLibrary } = await import("../src/library.mjs");
  const x = "lean-" + id(12),
    make = (n) => ({
      from: "parent-" + n,
      to: x,
      toName: "Lean.external",
      targetModule: "Init.Core",
      sourceId: "mathlib",
      sourceRevision: "rev",
    });
  const fake = new LeanLibrary("https://local.test");
  fake.manifest = async () => ({
    version: "snapshot",
    entities: ["entities"],
    forward: ["forward"],
    reverse: ["reverse"],
  });
  const all = [0, 1, 2, 3, 4].map(make),
    files = {
      entities: {},
      forward: {},
      reverse: { [x]: { total: 5, pageSize: 2, pages: ["a", "b", "c"] } },
      a: all.slice(0, 2),
      b: all.slice(2, 4),
      c: all.slice(4),
    };
  fake.bucket = async (path) => files[path];
  const page = await fake.get(x, 1, 0, 3);
  assert.deepEqual(page.incoming, all.slice(1, 4));
  assert.equal(page.nextIncoming, 4);
  assert.deepEqual(page.outgoing, []);
  assert.equal(page.declaration.external, true);
  assert.equal(page.declaration.sourceId, null);
  assert.equal(page.declaration.environmentProject, "mathlib");
  assert.equal((await fake.get(x, 5)).incomingCount, 5);
});
