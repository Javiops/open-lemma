import test from "node:test";
import assert from "node:assert/strict";
import { DatabaseSync } from "node:sqlite";
import { Fidelity, fidelityRoute } from "../src/fidelity.mjs";
import { fidelityHash, verifyFidelityReceipt } from "../../shared/fidelity.mjs";

function fixture(t) {
  const db = new DatabaseSync(":memory:");
  t.after(() => db.close());
  const storage = {
    sql: { exec: (sql, ...values) => db.prepare(sql).all(...values) },
    transactionSync(fn) {
      db.exec("BEGIN");
      try {
        const result = fn();
        db.exec("COMMIT");
        return result;
      } catch (e) {
        db.exec("ROLLBACK");
        throw e;
      }
    },
  };
  const files = [
    {
      name: "Statement.lean",
      content:
        "namespace Pairing\n/- /- nested -/\n theorem ghost : False := by sorry\n -/\ndef statement : Prop := True\nend Pairing\n",
    },
    { name: "Background.lean", content: "def aux := 1" },
  ];
  const source = { url: "https://example.test/article/v2", quote: "∀ natural numbers n, n = n." };
  const sourceId = "a".repeat(64),
    getContribution = (id) =>
      id === sourceId ? { problemId: "real-01", manifest: { kind: "formalization", source, files } } : null;
  const question = {
    id: "real-01",
    title: "Reflexivity",
    author: "alice",
    summary: "Each number equals itself.",
    source,
  };
  const env = { toolchain: "leanprover/lean4:v4.37.0-rc1", lakeManifest: '{"packages":[]}' };
  const deps = {
    getContribution,
    getProblem: (id) => (id === question.id ? question : null),
    asset: (path) => (path.endsWith("environment.json") ? env : null),
  };
  const audits = new Fidelity(storage, deps);
  const desk = {
    fidelityOpen: audits.open.bind(audits),
    fidelityJob: audits.job.bind(audits),
    fidelitySubmit: audits.submit.bind(audits),
    fidelityList: audits.list.bind(audits),
    fidelityKey: audits.publicKey.bind(audits),
    fidelityReceipt: audits.receipt.bind(audits),
  };
  const route = async (path, body, author, key) => {
    const headers = { "content-type": "application/json" };
    if (author) headers.Authorization = "Bearer " + author;
    if (key) headers["Idempotency-Key"] = key;
    const url = new URL("/v1/fidelity/" + path, "http://worker.test");
    return fidelityRoute(
      new Request(url, { method: body === undefined ? "GET" : "POST", headers, body: JSON.stringify(body) }),
      { CONTRIBUTION_TOKENS: JSON.stringify({ alice: "qa-alice", bob: "qa-bob" }) },
      desk,
      url.pathname,
      (body, code = 200) => ({ code, body }),
    );
  };
  return { route, sourceId, files, env, question, audits, storage, deps };
}
function submission(job) {
  const report = {
    schemaVersion: 1,
    type: "declared_agent_opinion",
    execution: "not_run",
    runId: crypto.randomUUID(),
    createdAt: new Date().toISOString(),
    target: job.targetId,
    authorDeclared: job.author,
    declaration: job.declaration,
    sourceUrl: job.sourceUrl,
    inputsSha256: job.inputsSha256,
    provider: "Not run",
    modelRequested: "none",
    effortRequested: null,
    protocolSha256: job.protocolSha256,
    stages: {},
    verdict: null,
    details: { summary: "The protocol runner is unavailable locally." },
  };
  return { editionId: job.editionId, mode: "no_inference", report };
}
function completed(job) {
  const value = submission(job),
    r = value.report;
  const discrepancy = {
    kind: "missing_hypothesis",
    lean_fragment: "True",
    explanation: "An extra hypothesis is missing",
    witness: "n=0",
  };
  Object.assign(r, {
    execution: "complete",
    provider: "ClosedMath test fixture",
    verdict: "unfaithful",
    stages: Object.fromEntries(
      ["retro", "critico", "limites", "juez"].map((s) => [s, { ok: true, tokensReported: null }]),
    ),
    details: {
      retro: { meaning: "Always true", edge_cases: "" },
      critico: { discrepancies: [discrepancy] },
      limites: { discrepancies: [] },
      juez: {
        verdict: "unfaithful",
        confidence: 0.9,
        summary: "Different domain",
        discrepancies: [discrepancy],
      },
      summary: "Different domain",
      verdict: "unfaithful",
      discrepancies: [discrepancy],
    },
  });
  value.mode = "fixture";
  return value;
}
test("server seals the actual equation, sources, auxiliary files and environment; old edition remains available", async (t) => {
  const { route, sourceId, files, env, question } = fixture(t),
    input = { targetId: sourceId };
  assert.equal((await route("jobs", input)).code, 401);
  assert.equal((await route("jobs", { ...input, declaration: "Pairing.ghost" }, "qa-alice")).code, 422);
  const first = await route("jobs", input, "qa-alice", "retry");
  assert.equal(first.code, 201);
  const job = first.body;
  assert.equal(job.declaration, "Pairing.statement");
  assert.equal(job.inputs.informal, question.summary);
  assert.equal(job.inputs.original, question.source.quote);
  assert.equal(job.inputsSha256.lean, await fidelityHash(files[0].content));
  assert.equal(job.environment.lakeManifestSha256, await fidelityHash(env.lakeManifest));
  assert.deepEqual((await route("jobs", input, "qa-alice", "retry")).body, job);
  files[1].content += "\n";
  env.lakeManifest = '{"packages":["changed"]}';
  question.summary += " New edition.";
  const next = await route("jobs", input, "qa-alice", "new");
  assert.notEqual(next.body.editionId, job.editionId);
  assert.deepEqual((await route("jobs/" + job.id)).body, job);
  assert.equal(
    (await route("jobs", { ...input, declaration: "Pairing.statement" }, "qa-alice", "retry")).code,
    409,
  );
});
test("job reuse, mismatched versions, signer persistence and signed public no-inference receipt", async (t) => {
  const { route, sourceId, storage, deps } = fixture(t);
  const job = (await route("jobs", { targetId: sourceId }, "qa-alice")).body,
    value = submission(job),
    path = "jobs/" + job.id + "/receipt";
  assert.equal((await route(path, value, "qa-bob")).code, 403);
  for (const field of [
    "declaration",
    "target",
    "inputsSha256",
    "protocolSha256",
    "sourceUrl",
    "authorDeclared",
  ]) {
    const bad = structuredClone(value);
    bad.report[field] = "mismatched";
    assert.equal((await route(path, bad, "qa-alice")).code, 409);
  }
  const accepted = await route(path, value, "qa-alice");
  assert.equal(accepted.code, 201);
  const signed = accepted.body,
    pub = (await route("key")).body;
  assert.equal(pub.jwk.d, undefined);
  assert.equal(await verifyFidelityReceipt(signed, pub), true);
  assert.equal(await verifyFidelityReceipt({ ...signed, mode: "fixture" }, pub), false);
  assert.deepEqual(new Fidelity(storage, deps).receipt(signed.id), signed);
  assert.deepEqual((await route(path, value, "qa-alice")).body, signed);
  const changed = structuredClone(value);
  changed.report.details.summary += " changed";
  assert.equal((await route(path, changed, "qa-alice")).code, 409);
  const second = (await route("jobs", { targetId: sourceId }, "qa-alice")).body;
  assert.equal((await route("jobs/" + second.id + "/receipt", value, "qa-alice")).code, 409);
  assert.equal((await route("receipts/" + signed.id)).body.id, signed.id);
  assert.equal((await route("jobs/" + job.id)).body.receiptId, signed.id);
  assert.deepEqual(
    (await route("receipts?problemId=real-01")).body.items.map((x) => x.id),
    [signed.id],
  );
});
test("distinct accounts preserve incomplete and contradictory reports, and fixture cannot claim a real run", async (t) => {
  const { route, sourceId } = fixture(t),
    post = (job, value) => route("jobs/" + job.id + "/receipt", value, "qa-" + job.author);
  const open = async (a) => (await route("jobs", { targetId: sourceId }, "qa-" + a)).body;
  const first = await open("alice"),
    v = completed(first);
  assert.equal((await post(first, { ...v, mode: "local_ai" })).code, 422);
  const missing = structuredClone(v);
  delete missing.report.stages.limites;
  assert.equal((await post(first, missing)).code, 422);
  const forbidden = structuredClone(v);
  forbidden.report.apiKey = "secret";
  assert.equal((await post(first, forbidden)).code, 422);
  const signed = (await post(first, v)).body;
  assert.deepEqual(
    signed.discrepancies.map((x) => x.stage),
    ["critico", "juez"],
  );
  assert.equal(signed.trust, "self_reported");
  const second = await open("bob"),
    partial = completed(second);
  partial.report.execution = "incomplete";
  partial.report.verdict = null;
  partial.report.stages.limites.ok = false;
  delete partial.report.details.limites;
  const record = await post(second, partial);
  assert.equal(record.code, 201);
  assert.equal(record.body.verdict, null);
  const third = await open("bob"),
    different = completed(third);
  different.report.verdict = "faithful";
  different.report.details.verdict = "faithful";
  different.report.details.juez.verdict = "faithful";
  different.report.details.juez.discrepancies = [];
  different.report.details.discrepancies = [];
  assert.equal((await post(third, different)).code, 201);
  const page = (await route("receipts?editionId=" + first.editionId + "&limit=2")).body;
  assert.equal(page.items.length, 2);
  assert.equal(page.items[0].verdict, "faithful");
  assert.equal(page.items[0].discrepancies[0].stage, "critico");
  assert.equal(
    (await route("receipts?targetId=" + sourceId + "&before=" + page.nextCursor)).body.items[0].verdict,
    "unfaithful",
  );
});

test("all published module names resolve from catalog IDs, including the OEIS source and fixture IDs", async (t) => {
  const { readdir, readFile } = await import("node:fs/promises");
  const root = new URL("../../lean/Problems/", import.meta.url);
  const { audits } = fixture(t);
  const dirs = await readdir(root);
  let tested = 0;
  for (const module of dirs) {
    let content;
    try {
      content = await readFile(new URL(module + "/Statement.lean", root), "utf8");
    } catch (e) {
      if (e.code === "ENOENT" || e.code === "ENOTDIR") continue;
      throw e;
    }
    let metadata = {};
    for (const f of ["problem.json", "audit.json"]) {
      try {
        metadata = JSON.parse(await readFile(new URL(module + "/" + f, root), "utf8"));
        break;
      } catch (e) {
        if (e.code !== "ENOENT") throw e;
      }
    }
    const pid = metadata.id;
    assert.ok(pid, module + " needs a catalog identifier");
    audits.asset = async (path) =>
      path.endsWith("environment.json")
        ? { toolchain: "lean", lakeManifest: "{}" }
        : path === "/api/statements/" + module + ".json"
          ? { module, content, sha256: await fidelityHash(content) }
          : null;
    audits.getProblem = async (id) => ({
      id,
      title: "Problem",
      summary: "Formalized question",
      source: {},
      catalogStatus: id.startsWith("0000.") ? "example" : "open",
    });
    const response = await audits.edition(pid);
    assert.equal(response.code, 200, JSON.stringify({ pid, response }));
    assert.equal(response.body.inputsSha256.lean, await fidelityHash(content));
    assert.ok(response.body.declaration.endsWith(".statement"));
    tested++;
    if (pid.startsWith("0000.")) assert.ok(!response.body.inputs.informal.includes("namespace"));
  }
  assert.ok(tested >= 9);
  assert.ok(dirs.includes("Aoeis_A070295_01"));
});
