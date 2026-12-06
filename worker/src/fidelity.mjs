import { authorFor, jsonBody } from "./contributions.mjs";
import { base64url, canonicalJson, fidelityHash, SIGNING_ALGORITHM } from "../../shared/fidelity.mjs";

const PROTOCOL = "closedmath.fidelity.v1";
const PROMPTS = Object.freeze({
  retro: "085d707ae4c126a81485c5941cf12103fe020d0be4020d3e1bab29da03826218",
  critico: "3878c8cccab03a0a498e9fc6856a38ea17d45c9fca9ae277fbf1462ebb8ccce5",
  limites: "92dcbe32a0024a4a8b3193f9f1e4fb61a0b7f7a343aa5765a0aa2bb7417ae07b",
  juez: "47455f30b3f36eb213e5e3bc4eaa5616a95bd27aa3292cff44bfdf82274fbc92",
});
const STAGES = Object.keys(PROMPTS),
  HEX = /^[0-9a-f]{64}$/,
  UUID = /^[0-9a-f]{8}-(?:[0-9a-f]{4}-){3}[0-9a-f]{12}$/,
  TARGET = /^[a-zA-Z0-9][a-zA-Z0-9._-]{0,127}$/,
  NAME = /^[\p{L}_][\p{L}\p{N}_']*(?:\.[\p{L}_][\p{L}\p{N}_']*)*$/u;
const record = (v) => v !== null && typeof v === "object" && !Array.isArray(v);
const keys = (obj, allowed) => record(obj) && Object.keys(obj).every((k) => allowed.includes(k));
const same = (a, b) => canonicalJson(a) === canonicalJson(b);
const text = (v, max = 12000) =>
  typeof v === "string" && v.length <= max && !/[\x00-\x08\x0b\x0c\x0e-\x1f]/.test(v);
const filled = (v, max) => text(v, max) && !!v.trim();
const one = (rows) => [...rows][0];
const ok = (body, code = 200) => ({ code, body });
const fail = (code, error) => ok({ error }, code);

async function fetchAsset(site, path) {
  const res = await fetch(new URL(path, site), { redirect: "manual", signal: AbortSignal.timeout(6000) });
  if (res.status === 404) return null;
  if (!res.ok) throw Error("Asset unavailable");
  return res.json();
}

// A lexical declaration selector for common Lean sources. It never certifies elaboration.
function declarations(source) {
  let filtered = "",
    blockDepth = 0,
    quoted = false,
    lineComment = false;
  for (let i = 0; i < source.length; i++) {
    const c = source[i],
      next = source[i + 1],
      pair = c + next;
    if (c === "\n") {
      lineComment = false;
      filtered += c;
      continue;
    }
    if (lineComment) {
      filtered += " ";
      continue;
    }
    if (blockDepth) {
      if (pair === "/-") {
        blockDepth++;
        i++;
      } else if (pair === "-/") {
        blockDepth--;
        i++;
      }
      filtered += " ";
      continue;
    }
    if (quoted) {
      if (c === "\\") {
        i++;
      } else if (c === '"') {
        quoted = false;
      }
      filtered += " ";
      continue;
    }
    if (pair === "--") {
      lineComment = true;
      i++;
      filtered += " ";
      continue;
    }
    if (pair === "/-") {
      blockDepth = 1;
      i++;
      filtered += " ";
      continue;
    }
    if (c === '"') {
      quoted = true;
      filtered += " ";
      continue;
    }
    filtered += c;
  }
  const lines = filtered.split(/\r?\n/);
  const scopes = [],
    names = [];
  for (const line of lines) {
    const block = line.match(/^\s*(namespace|section|end)\b(?:\s+([\p{L}\p{N}_'.]+))?/u);
    if (block) {
      if (block[1] === "end") scopes.pop();
      else scopes.push(block[1] === "namespace" ? block[2] || "" : "");
      continue;
    }
    const match = line.match(
      /^\s*(?:@\[[^\]]*\]\s*)*(?:(?:noncomputable|protected|unsafe|nonrec|opaque)\s+)*(?:theorem|lemma|def|abbrev|axiom|opaque)\s+([\p{L}_][\p{L}\p{N}_'.]*)/u,
    );
    if (match)
      names.push(
        match[1].startsWith("_root_.") ? match[1].slice(7) : [...scopes, match[1]].filter(Boolean).join("."),
      );
  }
  return [...new Set(names)];
}
const shaFields = async (obj) =>
  Object.fromEntries(await Promise.all(Object.entries(obj).map(async ([k, v]) => [k, await fidelityHash(v)])));
export class Fidelity {
  constructor(storage, { getContribution, getProblem, asset }) {
    this.storage = storage;
    this.sql = storage.sql;
    this.getContribution = getContribution;
    this.getProblem = getProblem;
    this.asset = asset;
    this.sql.exec("CREATE TABLE IF NOT EXISTS fidelity_editions(id TEXT PRIMARY KEY,data TEXT NOT NULL)");
    this.sql.exec(
      "CREATE TABLE IF NOT EXISTS fidelity_jobs(id TEXT PRIMARY KEY,author TEXT,idem TEXT,request TEXT,edition TEXT,createdAt TEXT,receipt TEXT,UNIQUE(author,idem))",
    );
    this.sql.exec(
      "CREATE TABLE IF NOT EXISTS fidelity_receipts(seq INTEGER PRIMARY KEY AUTOINCREMENT,id TEXT UNIQUE,job TEXT UNIQUE,author TEXT,run TEXT,hash TEXT,target TEXT,problem TEXT,edition TEXT,summary TEXT,data TEXT,UNIQUE(author,run))",
    );
    for (const k of ["target", "problem", "edition"])
      this.sql.exec(
        "CREATE INDEX IF NOT EXISTS fidelity_receipts_" + k + " ON fidelity_receipts(" + k + ",seq)",
      );
    this.sql.exec(
      "CREATE TABLE IF NOT EXISTS fidelity_key(id INTEGER PRIMARY KEY,privateJwk TEXT,publicData TEXT)",
    );
  }
  async signingKey() {
    const read = () => one(this.sql.exec("SELECT privateJwk,publicData FROM fidelity_key WHERE id=1"));
    let row = read();
    if (!row) {
      const key = await crypto.subtle.generateKey({ name: "ECDSA", namedCurve: "P-256" }, true, [
        "sign",
        "verify",
      ]);
      const [jwk, priv] = await Promise.all([
        crypto.subtle.exportKey("jwk", key.publicKey),
        crypto.subtle.exportKey("jwk", key.privateKey),
      ]);
      const pub = { algorithm: SIGNING_ALGORITHM, keyId: await fidelityHash(canonicalJson(jwk)), jwk };
      this.sql.exec(
        "INSERT OR IGNORE INTO fidelity_key VALUES(1,?,?)",
        JSON.stringify(priv),
        JSON.stringify(pub),
      );
      row = read();
    }
    return { publicData: JSON.parse(row.publicData), privateJwk: JSON.parse(row.privateJwk) };
  }
  async publicKey() {
    return (await this.signingKey()).publicData;
  }
  async edition(targetId, requested) {
    const contribution = await this.getContribution(targetId);
    if (
      contribution &&
      !["formalization", "proof", "refutation", "problem"].includes(contribution.manifest.kind)
    )
      return fail(422, "Target a formalization or a problem with a formal statement");
    if (contribution?.manifest.kind === "problem")
      return fail(422, "Choose a published formalization of this community problem");
    const formal = contribution?.manifest.kind === "formalization",
      problemId = contribution?.problemId || targetId;
    const question = await this.getProblem(problemId);
    if (!question) return fail(404, "Unknown target");
    let files,
      source,
      informal = question.summary;
    if (formal) {
      files = contribution.manifest.files;
      source = contribution.manifest.source;
    } else {
      const normalized = question.id;
      let asset = null,
        module = null;
      for (const candidate of new Set(["A" + normalized.replace(/[.-]/g, "_"), normalized])) {
        if (!/^[A-Za-z_][A-Za-z0-9_]*$/.test(candidate)) continue;
        module = candidate;
        asset = await this.asset("/api/statements/" + module + ".json");
        if (asset) break;
      }
      if (!asset)
        return fail(422, "This problem has no canonical Statement.lean; choose a published formalization");
      if (
        asset.module !== module ||
        !filled(asset.content, 256 * 1024) ||
        (await fidelityHash(asset.content)) !== asset.sha256
      )
        return fail(503, "Inconsistent canonical statement");
      files = [{ name: "Statement.lean", content: asset.content }];
      source = asset.source || question.source;
      if (question.catalogStatus === "example" && !asset.source) {
        informal = asset.content.match(/Original text: "([^"\n]+)"/)?.[1];
      } else if (asset.source?.statement) informal = asset.source.statement;
    }
    const lean = files.find((f) => f.name === "Statement.lean")?.content;
    if (!lean || !filled(informal, 256 * 1024))
      return fail(422, "The question text and Statement.lean are both required");
    const names = declarations(lean),
      preferred = names.filter((name) => name.split(".").at(-1) === "statement");
    const declaration =
      requested ?? (preferred.length === 1 ? preferred[0] : names.length === 1 ? names[0] : null);
    if (!declaration || !names.includes(declaration))
      return fail(422, "Choose a named declaration present in the submitted Statement.lean");
    const env = await this.asset("/api/fidelity-environment.json");
    if (!env || !filled(env.toolchain, 256) || !filled(env.lakeManifest, 200000))
      return fail(503, "Pinned Lean environment unavailable");
    const environment = {
      toolchain: env.toolchain,
      lakeManifest: env.lakeManifest,
      lakeManifestSha256: await fidelityHash(env.lakeManifest),
    };
    const inputs = { informal, lean };
    if (source?.quote) inputs.original = source.quote;
    const inputsSha256 = await shaFields(inputs);
    const edition = {
      targetId,
      problemId: question.id,
      question: {
        id: question.id,
        title: question.title,
        author: question.author ?? null,
        source: question.source ?? null,
        origin: question.catalogStatus === "example" ? "example" : (question.origin ?? null),
      },
      declaration,
      inputs,
      inputsSha256,
      sourceUrl: source?.url || null,
      files,
      environment,
      protocolVersion: PROTOCOL,
      protocolSha256: PROMPTS,
    };
    return ok({ ...edition, editionId: await fidelityHash(canonicalJson(edition)) });
  }
  job(id) {
    const row = one(
      this.sql.exec(
        "SELECT j.id,j.author,j.createdAt,j.receipt,e.data FROM fidelity_jobs j JOIN fidelity_editions e ON j.edition=e.id WHERE j.id=?",
        id,
      ),
    );
    if (!row) return null;
    return {
      ...JSON.parse(row.data),
      id: row.id,
      author: row.author,
      createdAt: row.createdAt,
      receiptId: row.receipt,
      state: row.receipt ? "submitted" : "open",
    };
  }
  async open(input, author, key) {
    const request = canonicalJson(input);
    const replay = () => {
      if (!key) return null;
      const prev = one(
        this.sql.exec("SELECT id,request FROM fidelity_jobs WHERE author=? AND idem=?", author, key),
      );
      return !prev
        ? null
        : prev.request === request
          ? ok(this.job(prev.id))
          : fail(409, "Idempotency key already binds different material");
    };
    const previous = replay();
    if (previous) return previous;
    const snapshot = await this.edition(input.targetId, input.declaration);
    if (snapshot.code !== 200) return snapshot;
    return this.storage.transactionSync(() => {
      const previous = replay();
      if (previous) return previous;
      const edition = snapshot.body,
        id = crypto.randomUUID();
      this.sql.exec(
        "INSERT OR IGNORE INTO fidelity_editions VALUES(?,?)",
        edition.editionId,
        JSON.stringify(edition),
      );
      this.sql.exec(
        "INSERT INTO fidelity_jobs VALUES(?,?,?,?,?,?,NULL)",
        id,
        author,
        key,
        request,
        edition.editionId,
        new Date().toISOString(),
      );
      return ok(this.job(id), 201);
    });
  }
  receipt(id) {
    const row = one(this.sql.exec("SELECT data FROM fidelity_receipts WHERE id=?", id));
    return row ? JSON.parse(row.data) : null;
  }
  list(filters, before, limit) {
    const columns = { targetId: "target", problemId: "problem", editionId: "edition" };
    const where = Object.keys(filters)
      .map((k) => columns[k] + "=?")
      .join(" AND ");
    const rows = [
      ...this.sql.exec(
        "SELECT seq,summary FROM fidelity_receipts WHERE seq<?" +
          (where ? " AND " + where : "") +
          " ORDER BY seq DESC LIMIT ?",
        before,
        ...Object.values(filters),
        limit + 1,
      ),
    ];
    return {
      items: rows.slice(0, limit).map((r) => JSON.parse(r.summary)),
      nextCursor: rows.length > limit ? rows[limit - 1].seq : null,
    };
  }
  async submit(id, author, value) {
    const job = this.job(id);
    if (!job) return fail(404, "Unknown audit job");
    if (job.author !== author) return fail(403, "This job belongs to another account");
    if (value.editionId !== job.editionId) return fail(409, "Audit edition mismatch");
    const error = validateReport(job, value);
    if (error) return error;
    const { report, mode } = value,
      hash = await fidelityHash(canonicalJson({ report, mode }));
    const reportSha256 = await fidelityHash(canonicalJson(report));
    const replay = () => {
      const prev = one(
        this.sql.exec(
          "SELECT id,job,hash FROM fidelity_receipts WHERE job=? OR (author=? AND run=?)",
          id,
          author,
          report.runId,
        ),
      );
      if (!prev) return null;
      return prev.job === id && prev.hash === hash
        ? ok(this.receipt(prev.id))
        : fail(409, "The job or run already has an immutable receipt");
    };
    const existing = replay();
    if (existing) return existing;
    const details = report.details || {},
      discrepancies = [];
    for (const stage of ["critico", "limites", "juez"]) {
      const output = details[stage] || (stage === "juez" ? details : null);
      for (const finding of output?.discrepancies || []) discrepancies.push({ ...finding, stage });
    }
    const summary = {
      jobId: id,
      targetId: job.targetId,
      problemId: job.problemId,
      editionId: job.editionId,
      author,
      createdAt: new Date().toISOString(),
      mode,
      execution: report.execution,
      verdict: report.verdict,
      discrepancies,
      trust: "self_reported",
      declaration: job.declaration,
      protocolVersion: job.protocolVersion,
      reportSha256,
    };
    const payload = { ...summary, report },
      receiptId = await fidelityHash(canonicalJson(payload));
    const { privateJwk, publicData } = await this.signingKey();
    const signingKey = await crypto.subtle.importKey(
      "jwk",
      privateJwk,
      { name: "ECDSA", namedCurve: "P-256" },
      false,
      ["sign"],
    );
    const bytes = await crypto.subtle.sign(
      { name: "ECDSA", hash: "SHA-256" },
      signingKey,
      new TextEncoder().encode(receiptId),
    );
    const receipt = {
      ...payload,
      id: receiptId,
      signature: { algorithm: SIGNING_ALGORITHM, keyId: publicData.keyId, value: base64url(bytes) },
    };
    return this.storage.transactionSync(() => {
      const existing = replay();
      if (existing) return existing;
      this.sql.exec(
        "INSERT INTO fidelity_receipts(id,job,author,run,hash,target,problem,edition,summary,data) VALUES(?,?,?,?,?,?,?,?,?,?)",
        receiptId,
        id,
        author,
        report.runId,
        hash,
        job.targetId,
        job.problemId,
        job.editionId,
        JSON.stringify({ ...summary, id: receiptId }),
        JSON.stringify(receipt),
      );
      this.sql.exec("UPDATE fidelity_jobs SET receipt=? WHERE id=?", receiptId, id);
      return ok(receipt, 201);
    });
  }
}

const verdicts = ["faithful", "unfaithful", "unclear"];
const findingKeys = ["kind", "lean_fragment", "explanation", "witness", "fix"];
function findingsValid(items) {
  return (
    Array.isArray(items) &&
    items.length <= 128 &&
    items.every(
      (x) =>
        keys(x, findingKeys) &&
        filled(x.kind, 80) &&
        filled(x.explanation, 12000) &&
        Object.values(x).every((v) => text(v)),
    )
  );
}
function outputsValid(d) {
  if (
    !keys(d, [
      "id",
      "verdict",
      "confidence",
      "discrepancies",
      "summary",
      "retro",
      "critico",
      "limites",
      "juez",
      "fuente_url",
      "coste_usd",
      "segundos",
      "error",
    ])
  )
    return false;
  for (const k of ["summary", "error", "fuente_url"]) if (d[k] != null && !text(d[k])) return false;
  for (const k of ["confidence", "coste_usd", "segundos"])
    if (d[k] != null && (!Number.isFinite(d[k]) || d[k] < 0)) return false;
  if (d.discrepancies !== undefined && !findingsValid(d.discrepancies)) return false;
  if (d.verdict != null && !verdicts.includes(d.verdict)) return false;
  if (
    d.retro != null &&
    (!keys(d.retro, ["meaning", "edge_cases"]) ||
      !filled(d.retro.meaning, 12000) ||
      !Object.values(d.retro).every((v) => text(v)))
  )
    return false;
  for (const k of ["critico", "limites"])
    if (
      d[k] != null &&
      (!keys(d[k], ["discrepancies", "checked"]) ||
        !findingsValid(d[k].discrepancies) ||
        (d[k].checked != null && !text(d[k].checked)))
    )
      return false;
  if (
    d.juez != null &&
    (!keys(d.juez, ["verdict", "discrepancies", "summary", "confidence"]) ||
      !verdicts.includes(d.juez.verdict) ||
      !findingsValid(d.juez.discrepancies) ||
      !text(d.juez.summary) ||
      !Number.isFinite(d.juez.confidence))
  )
    return false;
  return true;
}
function validateReport(job, { report: r, mode }) {
  const invalid = (message) => fail(422, message);
  if (
    !["local_ai", "fixture", "no_inference"].includes(mode) ||
    !keys(r, [
      "schemaVersion",
      "type",
      "execution",
      "runId",
      "createdAt",
      "target",
      "authorDeclared",
      "declaration",
      "sourceUrl",
      "inputsSha256",
      "provider",
      "modelRequested",
      "effortRequested",
      "protocolSha256",
      "stages",
      "verdict",
      "details",
    ])
  )
    return invalid("Unknown report format or mode");
  if (
    r.schemaVersion !== 1 ||
    r.type !== "declared_agent_opinion" ||
    !UUID.test(r.runId) ||
    !filled(r.createdAt, 64) ||
    !Number.isFinite(Date.parse(r.createdAt)) ||
    !filled(r.provider, 128) ||
    !filled(r.modelRequested, 200) ||
    (r.effortRequested != null && !text(r.effortRequested, 80))
  )
    return invalid("Invalid run identifier, client metadata or timestamp");
  if (
    r.target !== job.targetId ||
    r.authorDeclared !== job.author ||
    r.declaration !== job.declaration ||
    r.sourceUrl !== job.sourceUrl ||
    !same(r.inputsSha256, job.inputsSha256) ||
    !same(r.protocolSha256, job.protocolSha256)
  )
    return fail(409, "Report metadata or hashes differ from the persisted job");
  if ((mode === "fixture") !== (r.provider === "ClosedMath test fixture"))
    return invalid("The test provider and fixture mode must coincide");
  if (!keys(r.stages, STAGES)) return invalid("Invalid stage names");
  for (const stage of Object.values(r.stages)) {
    if (!keys(stage, ["ok", "tokensReported"]) || typeof stage.ok !== "boolean")
      return invalid("Invalid stage status");
    if (
      stage.tokensReported != null &&
      (!keys(stage.tokensReported, [
        "input_tokens",
        "output_tokens",
        "cache_read_input_tokens",
        "cache_creation_input_tokens",
      ]) ||
        !Object.values(stage.tokensReported).every((n) => Number.isSafeInteger(n) && n >= 0))
    )
      return invalid("Invalid usage fields");
  }
  if (r.details != null && (!outputsValid(r.details) || (r.details.id != null && r.details.id !== r.runId)))
    return invalid("Invalid public stage results");
  if (
    r.details?.juez &&
    ((r.details.verdict != null && r.details.verdict !== r.details.juez.verdict) ||
      (r.details.discrepancies != null && !same(r.details.discrepancies, r.details.juez.discrepancies)))
  )
    return invalid("Conflicting copies of the final-stage output");
  const prepared = r.execution === "not_run",
    complete = r.execution === "complete";
  if (!["not_run", "complete", "incomplete"].includes(r.execution) || prepared !== (mode === "no_inference"))
    return invalid("Execution and mode disagree");
  if (!complete && r.verdict !== null) return invalid("Incomplete and unrun protocols have no final verdict");
  if (prepared && (Object.keys(r.stages).length || (r.details != null && !keys(r.details, ["summary"]))))
    return invalid("Preparation cannot report executed stages");
  if (complete) {
    const d = r.details,
      final = d?.juez || d;
    if (
      !STAGES.every((k) => r.stages[k]?.ok) ||
      !verdicts.includes(r.verdict) ||
      !d?.retro ||
      !d?.critico ||
      !d?.limites ||
      final?.verdict !== r.verdict ||
      !text(final.summary) ||
      !findingsValid(final.discrepancies)
    )
      return invalid("A complete opinion requires all four stages and their outputs");
  }
  if (
    /(?:cm_[a-f0-9]{64}|-----BEGIN [^-]*PRIVATE KEY-----|\bBearer\s+[A-Za-z0-9._~+/-]{12,}|\bsk-(?:ant-|proj-)[A-Za-z0-9_-]{12,})/i.test(
      JSON.stringify(r),
    )
  )
    return invalid("Remove credentials from the public report");
  return null;
}

export function makeFidelity(storage, env, contributions) {
  return new Fidelity(storage, {
    getContribution: (id) => contributions.get(id),
    getProblem: (id) => contributions.community.node(id),
    asset: (path) => fetchAsset(env.SITE, path),
  });
}

export async function fidelityRoute(request, env, desk, path, json) {
  const params = new URL(request.url).searchParams;
  const parts = path.slice("/v1/fidelity/".length).split("/");
  const [collection, id, action] = parts;
  const respond = (result) => json(result.body, result.code);
  try {
    if (request.method === "GET") {
      if (parts.length === 1 && collection === "key") return json(await desk.fidelityKey());
      if (parts.length === 1 && collection === "receipts") {
        const before = Number(params.get("before") ?? Number.MAX_SAFE_INTEGER),
          limit = Number(params.get("limit") ?? 20),
          filters = {};
        if (
          !Number.isSafeInteger(before) ||
          before < 1 ||
          !Number.isSafeInteger(limit) ||
          limit < 1 ||
          limit > 100
        )
          return json({ error: "Invalid pagination" }, 400);
        for (const [k, v] of params) {
          if (k === "limit" || k === "before") continue;
          if (
            !["targetId", "problemId", "editionId"].includes(k) ||
            !(k === "editionId" ? HEX : TARGET).test(v)
          )
            return json({ error: "Invalid receipt filter" }, 400);
          filters[k] = v;
        }
        return json(await desk.fidelityList(filters, before, limit));
      }
      if (
        parts.length === 2 &&
        ((collection === "receipts" && HEX.test(id)) || (collection === "jobs" && UUID.test(id)))
      ) {
        const value = collection === "jobs" ? await desk.fidelityJob(id) : await desk.fidelityReceipt(id);
        return value ? json(value) : json({ error: "Unknown audit entry" }, 404);
      }
    }
    const opening = collection === "jobs" && parts.length === 1,
      submitting = collection === "jobs" && UUID.test(id) && action === "receipt" && parts.length === 3;
    if (request.method === "POST" && (opening || submitting)) {
      const author = await authorFor(request, env, desk);
      if (!author) return json({ error: "Contributor token required" }, 401);
      const body = await jsonBody(request, opening ? 2048 : 128 * 1024);
      if (body.error) return json({ error: body.error }, body.code);
      if (opening) {
        const x = body.value,
          key = request.headers.get("Idempotency-Key");
        if (
          !keys(x, ["targetId", "declaration"]) ||
          !TARGET.test(x.targetId) ||
          typeof x.targetId !== "string" ||
          (x.declaration !== undefined && (!filled(x.declaration, 200) || !NAME.test(x.declaration)))
        )
          return json({ error: "Invalid audit target or declaration" }, 422);
        if (key !== null && !/^[!-~]{1,128}$/.test(key)) return json({ error: "Invalid idempotency key" }, 400);
        return respond(await desk.fidelityOpen(x, author, key));
      }
      if (
        !keys(body.value, ["editionId", "mode", "report"]) ||
        !HEX.test(body.value.editionId) ||
        !record(body.value.report)
      )
        return json({ error: "Invalid receipt envelope" }, 422);
      return respond(await desk.fidelitySubmit(id, author, body.value));
    }
    return json({ error: "Unknown audit route" }, 404);
  } catch {
    return json({ error: "Audit storage or source unavailable; retry the same request" }, 503);
  }
}
