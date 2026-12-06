import {
  compareSignals,
  descriptor,
  RESULT_KINDS,
  shardFor,
  signalKeys,
  signals,
} from "../../shared/discovery.mjs";
import { authorFor, bearer, jsonBody } from "./contributions.mjs";

const contentId = /^[a-f0-9]{64}$/;
const entityId = /^[a-zA-Z0-9][a-zA-Z0-9._-]{0,159}$/;
const relations = new Set(["proves", "refutes", "implies", "equivalent_to", "special_case_of", "uses"]);
const one = (cursor) => [...cursor][0];
const response = (code, error) => ({ code, error });

export class StaticDiscovery {
  constructor(site, send = fetch) {
    this.site = site;
    this.send = send;
    this.files = new Map();
  }
  async read(path) {
    if (!/^\/api\/discovery\/[a-zA-Z0-9./-]+$/.test(path) || path.includes(".."))
      throw Error("Invalid discovery asset");
    const send = this.send;
    const r = await send(new URL(path, this.site), { redirect: "manual", signal: AbortSignal.timeout(7000) });
    if (!r.ok) throw Error("Discovery catalog unavailable");
    return r.json();
  }
  async file(path) {
    if (this.files.has(path)) return this.files.get(path);
    const value = await this.read(path);
    if (this.files.size >= 12) this.files.delete(this.files.keys().next().value);
    this.files.set(path, value);
    return value;
  }
  async manifest() {
    if (this.meta && Date.now() < this.expires) return this.meta;
    this.meta = await this.read("/api/discovery/manifest.json");
    this.expires = Date.now() + 60000;
    return this.meta;
  }
  async entity(id) {
    const m = await this.manifest();
    return (await this.file(m.entities[shardFor(id, m.entities.length)]))[id] || null;
  }
  async baseline(page = 0) {
    const m = await this.manifest();
    return this.file(m.baselines?.[page] ?? m.baseline);
  }
  async opposite(doc) {
    const m = await this.manifest();
    if (m.results && doc.role === "question") return this.file(m.results);
    const byShard = new Map(),
      rank = new Map();
    const keys = signalKeys(doc)
      .sort((a, b) => b[1] - a[1])
      .slice(0, 32);
    for (const [signal, weight] of keys) {
      const key = m.format ? (doc.role === "question" ? "result|" : "question|") + signal : signal;
      const bucket = shardFor(key, m.postings.length);
      if (!byShard.has(bucket) && byShard.size >= 12) continue;
      if (!byShard.has(bucket)) byShard.set(bucket, []);
      byShard.get(bucket).push([key, weight]);
    }
    await Promise.all(
      [...byShard].map(async ([bucket, keys]) => {
        const posts = await this.file(m.postings[bucket]);
        for (const [key, weight] of keys)
          for (const id of posts[key] || []) {
            if (id !== doc.problemId) rank.set(id, (rank.get(id) || 0) + weight);
          }
      }),
    );
    const best = [...rank]
      .sort((a, b) => b[1] - a[1] || a[0].localeCompare(b[0]))
      .slice(0, 12)
      .map((x) => x[0]);
    const ids = [...new Set([...doc.neighbors.slice(0, 6), ...best])];
    const entityBuckets = [...new Set(ids.map((id) => shardFor(id, m.entities.length)))];
    const lookup = new Map(
      await Promise.all(entityBuckets.map(async (i) => [i, await this.file(m.entities[i])])),
    );
    return ids.map((id) => lookup.get(shardFor(id, m.entities.length))[id]).filter(Boolean);
  }
}

export class Matching {
  constructor(storage, catalog) {
    this.storage = storage;
    this.sql = storage.sql;
    this.catalog = catalog;
    this.catalogReady = false;
    this.sql.exec("CREATE TABLE IF NOT EXISTS match_meta (key TEXT PRIMARY KEY, value TEXT NOT NULL)");
    this.sql.exec(
      "CREATE TABLE IF NOT EXISTS match_docs (seq INTEGER PRIMARY KEY AUTOINCREMENT, id TEXT UNIQUE, role TEXT, root TEXT, data TEXT)",
    );
    this.sql.exec("CREATE INDEX IF NOT EXISTS match_docs_root ON match_docs(root,seq)");
    this.sql.exec(
      "CREATE TABLE IF NOT EXISTS match_tokens (term TEXT, id TEXT, weight INTEGER, PRIMARY KEY(term,id))",
    );
    this.sql.exec("CREATE INDEX IF NOT EXISTS match_token_doc ON match_tokens(id)");
    this.sql.exec(`CREATE TABLE IF NOT EXISTS match_pairs(seq INTEGER PRIMARY KEY AUTOINCREMENT, id TEXT UNIQUE,
      qid TEXT NOT NULL,rid TEXT NOT NULL,qversion TEXT NOT NULL,rversion TEXT NOT NULL,epoch TEXT NOT NULL,
      question TEXT NOT NULL,result TEXT NOT NULL,score INTEGER NOT NULL,reasons TEXT NOT NULL,indexed INTEGER NOT NULL,
      createdAt TEXT NOT NULL,UNIQUE(qid,rid,qversion,rversion))`);
    this.sql.exec("CREATE INDEX IF NOT EXISTS match_questions ON match_pairs(qid,seq)");
    this.sql.exec("CREATE INDEX IF NOT EXISTS match_results ON match_pairs(rid,seq)");
    this.sql.exec(`CREATE TABLE IF NOT EXISTS match_evidence(pair TEXT NOT NULL,origin TEXT NOT NULL,
      author TEXT NOT NULL,method TEXT NOT NULL,data TEXT NOT NULL,PRIMARY KEY(pair,origin,author,method))`);
    this.sql.exec("CREATE TABLE IF NOT EXISTS match_pending (id TEXT PRIMARY KEY)");
  }
  meta(key) {
    return one(this.sql.exec("SELECT value FROM match_meta WHERE key=?", key))?.value || "";
  }
  saveMeta(key, value) {
    this.sql.exec(
      "INSERT INTO match_meta VALUES (?,?) ON CONFLICT(key) DO UPDATE SET value=excluded.value",
      key,
      String(value),
    );
  }
  local(id) {
    const row = one(this.sql.exec("SELECT data FROM match_docs WHERE id=?", id));
    return row ? JSON.parse(row.data) : null;
  }
  async entity(id) {
    return this.local(id) || (!contentId.test(id) ? await this.catalog.entity(id) : null);
  }
  neighbors(root) {
    return [
      ...this.sql.exec(
        `SELECT DISTINCT CASE WHEN source=? THEN destination ELSE source END AS id FROM graph_events
      WHERE (source=? OR destination=?) AND (isRelation=1 OR type='subproblem_of') AND destination IS NOT NULL
      ORDER BY id LIMIT 32`,
        root,
        root,
        root,
      ),
    ].map((x) => x.id);
  }
  indexReceipt(id) {
    const row = one(this.sql.exec("SELECT id,kind,problemId,manifest FROM contributions WHERE id=?", id));
    if (!row || (row.kind !== "problem" && !RESULT_KINDS.has(row.kind))) return null;
    const m = JSON.parse(row.manifest),
      root = row.problemId;
    const text = [
      m.title,
      m.summary,
      m.source?.quote || "",
      ...m.files.map((f) => f.content.slice(0, 3000)),
    ].join(" ");
    const doc = {
      id,
      version: id,
      kind: row.kind,
      role: row.kind === "problem" ? "question" : "result",
      origin: "community",
      problemId: root,
      title: m.title,
      summary: m.summary,
      ...signals(text, m.source?.url, this.neighbors(root)),
    };
    this.sql.exec(
      `INSERT INTO match_docs(id,role,root,data) VALUES(?,?,?,?) ON CONFLICT(id) DO UPDATE SET data=excluded.data`,
      id,
      doc.role,
      root,
      JSON.stringify(doc),
    );
    this.sql.exec("DELETE FROM match_tokens WHERE id=?", id);
    for (const [term, w] of signalKeys(doc))
      this.sql.exec("INSERT OR IGNORE INTO match_tokens VALUES(?,?,?)", term, id, w);
    return doc;
  }
  localOpposite(doc) {
    const keys = signalKeys(doc)
      .map(([term]) => term)
      .slice(0, 75);
    if (!keys.length) return [];
    return [
      ...this.sql.exec(
        `SELECT d.data FROM match_tokens t JOIN match_docs d ON d.id=t.id
      WHERE d.role!=? AND d.root!=? AND t.term IN (${keys.map(() => "?").join(",")})
      GROUP BY d.id ORDER BY sum(t.weight) DESC,d.id LIMIT 48`,
        doc.role,
        doc.problemId,
        ...keys,
      ),
    ].map((row) => JSON.parse(row.data));
  }
  pair(question, result, hit, indexed, epoch) {
    const q = descriptor(question),
      r = descriptor(result);
    this.sql.exec(
      `INSERT INTO match_pairs(id,qid,rid,qversion,rversion,epoch,question,result,score,reasons,indexed,createdAt)
      VALUES(?,?,?,?,?,?,?,?,?,?,?,?) ON CONFLICT(qid,rid,qversion,rversion) DO UPDATE SET
      epoch=excluded.epoch, score=CASE WHEN excluded.indexed=1 THEN excluded.score ELSE score END,
      reasons=CASE WHEN excluded.indexed=1 THEN excluded.reasons ELSE reasons END,indexed=max(indexed,excluded.indexed)`,
      crypto.randomUUID(),
      q.id,
      r.id,
      q.version,
      r.version,
      epoch,
      JSON.stringify(q),
      JSON.stringify(r),
      hit.score,
      JSON.stringify(hit.reasons),
      indexed ? 1 : 0,
      new Date().toISOString(),
    );
    return one(
      this.sql.exec(
        "SELECT id FROM match_pairs WHERE qid=? AND rid=? AND qversion=? AND rversion=?",
        q.id,
        r.id,
        q.version,
        r.version,
      ),
    ).id;
  }
  indexCandidates(doc, candidates, epoch) {
    const best = candidates
      .map((other) => ({ other, hit: compareSignals(doc, other) }))
      .filter((c) => c.hit)
      .sort((a, b) => b.hit.score - a.hit.score || a.other.id.localeCompare(b.other.id))
      .slice(0, 12);
    for (const { other, hit } of best)
      this.pair(doc.role === "question" ? doc : other, doc.role === "result" ? doc : other, hit, true, epoch);
  }
  backlog() {
    return (
      this.meta("evidence_pending") === "1" ||
      Number(this.meta("baseline_cursor")) < Number(this.meta("baseline_pages")) ||
      !!one(this.sql.exec("SELECT 1 FROM match_pending LIMIT 1")) ||
      !!one(this.sql.exec("SELECT 1 FROM graph_events WHERE seq>? LIMIT 1", Number(this.meta("graph_cursor"))))
    );
  }
  async refresh() {
    if (this.running) return this.running;
    this.running = this.advance().finally(() => {
      this.running = null;
    });
    return this.running;
  }
  async revalidateEvidence(epoch) {
    const rows = [
      ...this.sql.exec(
        `SELECT p.* FROM match_pairs p WHERE p.seq>? AND p.epoch!='' AND p.epoch!=?
      AND EXISTS(SELECT 1 FROM match_evidence e WHERE e.pair=p.id) ORDER BY p.seq LIMIT 2`,
        Number(this.meta("evidence_cursor")),
        epoch,
      ),
    ];
    for (const row of rows) {
      const [q, r] = await Promise.all([this.entity(row.qid), this.entity(row.rid)]);
      if (q?.version === row.qversion && r?.version === row.rversion)
        this.sql.exec("UPDATE match_pairs SET epoch=? WHERE id=?", epoch, row.id);
      this.saveMeta("evidence_cursor", row.seq);
    }
    if (rows.length < 2) this.saveMeta("evidence_pending", 0);
  }
  async advance() {
    let epoch = this.meta("catalog_version");
    try {
      const meta = await this.catalog.manifest();
      if (meta.version !== epoch || !this.meta("local_pairs_versioned")) {
        this.storage.transactionSync(() => {
          this.sql.exec("INSERT OR IGNORE INTO match_pending SELECT id FROM match_docs");
          this.sql.exec("UPDATE match_pairs SET epoch='legacy' WHERE epoch=''");
          this.saveMeta("local_pairs_versioned",1);
          this.saveMeta("catalog_version", meta.version);
          this.saveMeta("baseline_cursor", 0);
          this.saveMeta("evidence_cursor", 0);
          this.saveMeta("evidence_pending", 1);
          this.saveMeta("baseline_pages", meta.baselines?.length ?? 1);
        });
        epoch = meta.version;
      }
      const page = Number(this.meta("baseline_cursor"));
      if (page < Number(this.meta("baseline_pages"))) {
        const base = await this.catalog.baseline(page);
        this.storage.transactionSync(() => {
          for (const row of base) this.pair(row.question, row.result, row, true, epoch);
          this.saveMeta("baseline_cursor", page + 1);
        });
      }
      if (this.meta("evidence_pending") === "1") await this.revalidateEvidence(epoch);
      this.catalogReady = true;
    } catch {
      this.catalogReady = false;
    }
    const events = [
      ...this.sql.exec(
        "SELECT seq,id,source,destination,isRelation FROM graph_events WHERE seq>? ORDER BY seq LIMIT 20",
        Number(this.meta("graph_cursor")),
      ),
    ];
    this.storage.transactionSync(() => {
      for (const event of events) {
        if (event.isRelation) {
          this.sql.exec(
            "INSERT OR IGNORE INTO match_pending SELECT id FROM match_docs WHERE root IN (?,?)",
            event.source,
            event.destination,
          );
        } else {
          const doc = this.indexReceipt(event.id);
          if (doc) {
            this.indexCandidates(doc, this.localOpposite(doc), epoch);
            this.sql.exec("INSERT OR IGNORE INTO match_pending VALUES (?)", doc.id);
          }
        }
        this.saveMeta("graph_cursor", event.seq);
      }
    });
    if (!this.catalogReady) return;
    const pending = [...this.sql.exec("SELECT id FROM match_pending ORDER BY rowid LIMIT 1")];
    for (const { id } of pending) {
      const doc = this.indexReceipt(id);
      if (!doc) {
        this.sql.exec("DELETE FROM match_pending WHERE id=?", id);
        continue;
      }
      try {
        const opposite = await this.catalog.opposite(doc);
        this.storage.transactionSync(() => {
          this.indexCandidates(doc, [...this.localOpposite(doc), ...opposite], epoch);
          this.sql.exec("DELETE FROM match_pending WHERE id=?", id);
        });
      } catch {
        this.catalogReady = false;
        break;
      }
    }
  }
  dto(row) {
    const origins = row.indexed ? ["index"] : [],
      reasons = JSON.parse(row.reasons);
    const evidence = [
      ...this.sql.exec("SELECT origin,data FROM match_evidence WHERE pair=? ORDER BY rowid", row.id),
    ].map((e) => {
      if (!origins.includes(e.origin)) origins.push(e.origin);
      return JSON.parse(e.data);
    });
    const client = evidence.filter((e) => e.origin === "client");
    if (client.length) reasons.push({ kind: "client", values: client.map((e) => e.details) });
    return {
      id: row.id,
      question: JSON.parse(row.question),
      result: JSON.parse(row.result),
      type: "possible_application",
      direction: "result_to_question",
      status: origins.includes("checker") ? "verified" : client.length ? "proposed" : "candidate",
      current: !row.epoch || row.epoch === this.meta("catalog_version"),
      score: row.score,
      reasons,
      origins,
      evidence,
      createdAt: row.createdAt,
    };
  }
  get(id) {
    const row = one(this.sql.exec("SELECT * FROM match_pairs WHERE id=?", id));
    return row ? this.dto(row) : null;
  }
  list(entity, before, limit) {
    const cond = entity ? " AND (qid=? OR rid=?)" : "";
    const rows = [
      ...this.sql.exec(
        `SELECT * FROM match_pairs WHERE seq<? AND (epoch='' OR epoch=?)${cond} ORDER BY seq DESC LIMIT ?`,
        before,
        this.meta("catalog_version"),
        ...(entity ? [entity, entity] : []),
        limit + 1,
      ),
    ];
    return {
      items: rows.slice(0, limit).map((r) => this.dto(r)),
      nextCursor: rows.length > limit ? rows[limit - 1].seq : null,
      catalogAvailable: this.catalogReady,
      indexing: this.backlog(),
    };
  }
  inventory(role, before, limit) {
    const rows = [
      ...this.sql.exec(
        "SELECT seq,data FROM match_docs WHERE seq<? AND role=? ORDER BY seq DESC LIMIT ?",
        before,
        role,
        limit + 1,
      ),
    ];
    return {
      items: rows.slice(0, limit).map((r) => JSON.parse(r.data)),
      nextCursor: rows.length > limit ? rows[limit - 1].seq : null,
    };
  }
  evidence(id, e) {
    this.sql.exec(
      `INSERT INTO match_evidence VALUES(?,?,?,?,?) ON CONFLICT(pair,origin,author,method)
      DO UPDATE SET data=excluded.data`,
      id,
      e.origin,
      e.author,
      e.method,
      JSON.stringify(e),
    );
  }
  async propose(value, author) {
    const [q, r] = await Promise.all([this.entity(value.questionId), this.entity(value.resultId)]);
    if (!q || !r) return response(404, "Unknown question or result");
    if (q.role !== "question" || r.role !== "result" || q.problemId === r.problemId)
      return response(422, "Expected a different open question and a result");
    if (q.version !== value.questionVersion || r.version !== value.resultVersion)
      return response(409, "The version of a linked entity changed");
    return this.storage.transactionSync(() => {
      const id = this.pair(q, r, { score: 0, reasons: [] }, false, this.meta("catalog_version"));
      this.evidence(id, {
        origin: "client",
        author,
        method: value.method,
        details: value.reason,
        reference: value.reference || "",
      });
      return { code: 200, record: this.get(id) };
    });
  }
  async attest(id, value) {
    const match = this.get(id);
    if (!match) return response(404, "Unknown match");
    if (
      value.questionId !== match.question.id ||
      value.resultId !== match.result.id ||
      value.questionVersion !== match.question.version ||
      value.resultVersion !== match.result.version
    )
      return response(409, "Certificate endpoints or versions do not match");
    const [q, r] = await Promise.all([this.entity(value.questionId), this.entity(value.resultId)]);
    if (q?.version !== value.questionVersion || r?.version !== value.resultVersion)
      return response(409, "Certificate refers to a superseded version");
    this.evidence(id, {
      origin: "checker",
      author: "relation-verifier",
      method: value.relation + "-" + value.certificateSha256,
      details: "The dedicated verifier attested this versioned relation.",
      relation: value.relation,
      certificateSha256: value.certificateSha256,
      checkerVersion: value.checkerVersion,
      evidenceUrl: value.evidenceUrl,
    });
    return { code: 200, record: this.get(id) };
  }
}

function validPair(x) {
  return (
    typeof x === "object" &&
    x !== null &&
    ["questionId", "resultId"].every((k) => typeof x[k] === "string" && entityId.test(x[k])) &&
    ["questionVersion", "resultVersion"].every((k) => typeof x[k] === "string" && contentId.test(x[k]))
  );
}
function shortText(x, max) {
  return typeof x === "string" && x.trim().length > 0 && x.length <= max && !/[\x00-\x08\x0b-\x1f]/.test(x);
}
export async function matchingRoute(request, env, desk, path, json) {
  const params = new URL(request.url).searchParams;
  const before = Number(params.get("before") ?? Number.MAX_SAFE_INTEGER),
    limit = Number(params.get("limit") ?? 20);
  if (!Number.isSafeInteger(before) || before < 1 || !Number.isInteger(limit) || limit < 1 || limit > 100)
    return json({ error: "Invalid pagination" }, 400);
  const pair = /^\/v1\/matches\/([0-9a-f-]{36})(\/verification)?$/.exec(path);
  const entity = /^\/v1\/match-entities\/([A-Za-z0-9._-]{1,160})$/.exec(path);
  if (request.method === "GET") {
    if (path === "/v1/matches") {
      const id = params.get("entity");
      if (id !== null && !entityId.test(id)) return json({ error: "Invalid entity" }, 400);
      return json(await desk.matchList(id, before, limit));
    }
    if (path === "/v1/match-entities") {
      const role = params.get("role");
      if (!["question", "result"].includes(role)) return json({ error: "Choose question or result" }, 400);
      return json(await desk.matchInventory(role, before, limit));
    }
    if (entity || (pair && !pair[2])) {
      const result = entity ? await desk.matchEntity(entity[1]) : await desk.matchDetail(pair[1]);
      return result ? json(result) : json({ error: "Unknown discovery entry" }, 404);
    }
  }
  if (request.method === "POST" && (path === "/v1/matches" || pair?.[2])) {
    const verify = !!pair;
    let author;
    if (verify) {
      if (
        !env.MATCH_VERIFIER_TOKEN ||
        env.MATCH_VERIFIER_TOKEN === env.CONTRIBUTION_CI_TOKEN ||
        bearer(request) !== env.MATCH_VERIFIER_TOKEN
      )
        return json({ error: "Relation verifier credential required" }, 401);
    } else {
      author = await authorFor(request, env, desk);
      if (!author) return json({ error: "Contributor token required" }, 401);
    }
    const body = await jsonBody(request, 8192);
    if (body.error) return json({ error: body.error }, body.code);
    const x = body.value;
    if (!validPair(x)) return json({ error: "Both versioned endpoints are required" }, 422);
    let result;
    if (verify) {
      let url;
      try {
        url = new URL(x.evidenceUrl);
      } catch {}
      if (
        !relations.has(x.relation) ||
        !contentId.test(x.certificateSha256) ||
        !shortText(x.checkerVersion, 160) ||
        url?.protocol !== "https:" ||
        url.username ||
        url.password
      )
        return json({ error: "Invalid relation certificate" }, 422);
      result = await desk.attestMatch(pair[1], x);
    } else {
      if (
        typeof x.method !== "string" ||
        !/^[a-z][a-z0-9._-]{0,63}$/.test(x.method) ||
        !shortText(x.reason, 1200) ||
        (x.reference !== undefined && !shortText(x.reference, 512))
      )
        return json({ error: "Invalid proposal method, reason or reference" }, 422);
      if (
        Object.keys(x).some(
          (k) =>
            ![
              "questionId",
              "questionVersion",
              "resultId",
              "resultVersion",
              "method",
              "reason",
              "reference",
            ].includes(k),
        )
      )
        return json({ error: "Unknown proposal field" }, 422);
      result = await desk.proposeMatch(x, author);
    }
    return json(result.error ? { error: result.error } : result.record, result.code);
  }
  return json({ error: "Unknown discovery route" }, 404);
}
