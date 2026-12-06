// Canonical catalog nodes are hydrated from the trusted static site. Community
// problems are immutable "problem" contributions; their receipt ID is their node ID.
export const RELATION_TYPES = ["implies", "equivalent_to", "special_case_of", "reduces_to", "uses", "related_to"];
export const NODE_ID = /^[a-zA-Z0-9][a-zA-Z0-9._-]{0,127}$/;
const DAY = 86400000;
function canonicalId(id) {
  return id.replace(/^A(\d{4})_(\d{5})_(\d{2})$/, "$1.$2-$3");
}

export async function catalogProblem(id, site, send = fetch) {
  const match = /^([\w.-]+)-\d+$/.exec(id);
  if (!match || !NODE_ID.test(id)) return null;
  async function get(path) {
    const response = await send(new URL(path, site), { redirect: "manual", signal: AbortSignal.timeout(8000) });
    if (response.status === 404) return null;
    if (!response.ok) throw new Error("Catalog temporarily unavailable");
    return response.json();
  }
  const paper = await get("/api/papers/" + encodeURIComponent(match[1]) + ".json");
  if (paper) {
    if (!Array.isArray(paper.problems)) throw new Error("Invalid catalog response");
    const q = paper.problems.find(entry => entry.id === id);
    if (!q) return null;
    return { id, title: q.name || q.attribution || paper.title, summary: q.statement || "",
      author: q.attribution || null, source: { url: paper.url || "", quote: q.source_tex || "" },
      catalogStatus: q.status || null };
  }
  // Formal fixtures have a published canonical Statement, but no paper entry.
  if (/^0000\.00000-0[01]$/.test(id)) {
    const module = "A" + id.replace(/[.-]/g, "_");
    const statement = await get("/api/statements/" + module + ".json");
    if (statement?.module === module) return { id, title: "Lean example " + id, summary: statement.content,
      author: null, source: { url: "", quote: "" }, catalogStatus: "example" };
  }
  return null;
}

function paged(rows, limit) {
  const shown = rows.slice(0, limit);
  return { items: shown.map(({ seq, ...item }) => item), nextCursor: rows.length > limit ? shown.at(-1).seq : null };
}

export class Community {
  constructor(storage, lookup) {
    this.sql = storage.sql;
    this.lookup = lookup;
    storage.transactionSync(() => this.initialize());
  }

  initialize() {
    this.sql.exec("CREATE TABLE IF NOT EXISTS catalog_nodes (id TEXT PRIMARY KEY, payload TEXT NOT NULL, fetched INTEGER NOT NULL)");
    this.sql.exec(`CREATE TABLE IF NOT EXISTS problem_signals (
      problem TEXT NOT NULL, author TEXT NOT NULL, kind TEXT NOT NULL, PRIMARY KEY(problem,kind,author))`);
    this.sql.exec(`CREATE TABLE IF NOT EXISTS participation (
      seq INTEGER PRIMARY KEY AUTOINCREMENT, problemId TEXT NOT NULL, author TEXT NOT NULL, task TEXT NOT NULL,
      joinedAt TEXT NOT NULL, UNIQUE(problemId,author))`);
    this.sql.exec(`CREATE TABLE IF NOT EXISTS graph_events (
      seq INTEGER PRIMARY KEY AUTOINCREMENT, id TEXT NOT NULL UNIQUE, source TEXT NOT NULL, destination TEXT, type TEXT NOT NULL,
      author TEXT NOT NULL, createdAt TEXT NOT NULL, problemId TEXT NOT NULL, isRelation INTEGER NOT NULL DEFAULT 0)`);
    this.sql.exec("CREATE INDEX IF NOT EXISTS graph_destination ON graph_events(destination,type,seq)");
    this.sql.exec("CREATE INDEX IF NOT EXISTS graph_source ON graph_events(source,type,seq)");
    this.sql.exec("CREATE UNIQUE INDEX IF NOT EXISTS graph_relations_once ON graph_events(source,destination,type,author) WHERE isRelation=1");
    if (![...this.sql.exec("PRAGMA table_info(contributions)")].some(field => field.name === "problemId")) {
      this.sql.exec("ALTER TABLE contributions ADD COLUMN problemId TEXT");
      this.sql.exec(`WITH RECURSIVE roots(id,root) AS (
        SELECT c.id, CASE WHEN c.kind='problem' THEN c.id ELSE c.target END
        FROM contributions c LEFT JOIN contributions parent ON parent.id=c.target
        WHERE c.kind='problem' OR parent.id IS NULL
        UNION ALL
        SELECT c.id, roots.root FROM contributions c JOIN roots ON roots.id=c.target WHERE c.kind!='problem'
      ) UPDATE contributions SET problemId=(SELECT root FROM roots WHERE roots.id=contributions.id)`);
      this.sql.exec(`UPDATE contributions SET problemId=substr(problemId,2,4)||'.'||substr(problemId,7,5)||'-'||substr(problemId,13)
        WHERE problemId GLOB 'A????_?????_??' AND replace(substr(problemId,2),'_','') NOT GLOB '*[^0-9]*'`);
      this.sql.exec(`INSERT INTO graph_events(id,source,destination,type,author,createdAt,problemId)
        SELECT c.id,c.id,
          CASE WHEN c.target='' THEN NULL WHEN c.kind!='problem' AND p.id IS NULL THEN c.problemId ELSE c.target END,
          CASE WHEN c.kind='problem' AND c.target!='' THEN 'subproblem_of' ELSE c.kind END,
          c.author,c.createdAt,c.problemId FROM contributions c LEFT JOIN contributions p ON p.id=c.target
        WHERE c.problemId IS NOT NULL ORDER BY c.seq`);
      this.sql.exec(`INSERT OR IGNORE INTO problem_signals(problem,author,kind)
        SELECT problemId,author,'vote' FROM contributions WHERE kind='vote' AND problemId IS NOT NULL`);
    }
    this.sql.exec("CREATE INDEX IF NOT EXISTS contributions_in_problem ON contributions(problemId,seq)");
  }

  savedNode(id) {
    const [row] = this.sql.exec("SELECT title,author,manifest FROM contributions WHERE id=? AND kind='problem'", id);
    if (row) {
      const m = JSON.parse(row.manifest);
      return { id, title: row.title, summary: m.summary, origin: "community", provenance: m.origin || "source",
        author: row.author, source: m.source };
    }
    const [cached] = this.sql.exec("SELECT payload FROM catalog_nodes WHERE id=?", id);
    return cached ? JSON.parse(cached.payload) : null;
  }

  async node(input) {
    const id = canonicalId(input);
    if (/^[a-f0-9]{64}$/.test(id)) return this.savedNode(id);
    const [cache] = this.sql.exec("SELECT payload,fetched FROM catalog_nodes WHERE id=?", id);
    if (cache && Date.now() - cache.fetched < DAY) return JSON.parse(cache.payload);
    let data;
    try {
      data = await this.lookup(id);
    } catch (error) {
      if (cache) return JSON.parse(cache.payload);
      throw error;
    }
    if (!data) return null;
    const node = { ...data, id, origin: "catalog", provenance: "source" };
    this.sql.exec(`INSERT INTO catalog_nodes(id,payload,fetched) VALUES (?,?,?)
      ON CONFLICT(id) DO UPDATE SET payload=excluded.payload, fetched=excluded.fetched`, id, JSON.stringify(node), Date.now());
    return node;
  }

  async find(id) {
    try { return await this.node(id); }
    catch { return { unavailable: true }; }
  }

  async change(id, action, author, value) {
    const node = await this.find(id);
    if (node?.unavailable) return { code: 503, error: "Catalog temporarily unavailable" };
    if (!node) return { code: 404, error: "Problem not found" };
    if (action === "relations") {
      const other = await this.find(value.to);
      if (other?.unavailable) return { code: 503, error: "Catalog temporarily unavailable" };
      if (!other) return { code: 422, error: "Destination problem not found" };
      return this.relate(node.id, other.id, value.type, author);
    }
    this.signal(node.id, author, action, value.active, value.task?.trim() || "");
    return { code: 200, record: this.detail(node, author) };
  }

  async reference(id) {
    const [receipt] = this.sql.exec("SELECT id,kind,problemId FROM contributions WHERE id=?", id);
    if (receipt) {
      if (receipt.kind === "problem") return { id, problemId: id, isProblem: true };
      if (!receipt.problemId || !await this.node(receipt.problemId)) return null;
      return { id, problemId: receipt.problemId, isProblem: false };
    }
    const node = await this.node(id);
    return node ? { id: node.id, problemId: node.id, isProblem: true } : null;
  }

  record(id, manifest, author, reference, now) {
    const root = manifest.kind === "problem" ? id : reference.problemId;
    this.sql.exec("UPDATE contributions SET problemId=? WHERE id=?", root, id);
    const type = manifest.kind === "problem" && reference ? "subproblem_of" : manifest.kind;
    this.sql.exec(`INSERT INTO graph_events(id,source,destination,type,author,createdAt,problemId)
      VALUES (?,?,?,?,?,?,?)`, id, id, reference?.id || null, type, author, now, root);
    if (manifest.kind === "vote") this.signal(root, author, "vote", true);
  }

  detail(node, author) {
    const [parent] = this.sql.exec("SELECT destination FROM graph_events WHERE id=? AND type='subproblem_of'", node.id);
    const parentNode = parent ? this.savedNode(parent.destination) : null;
    const children = [...this.sql.exec(`SELECT c.id,c.title FROM graph_events g JOIN contributions c ON c.id=g.source
      WHERE g.destination=? AND g.type='subproblem_of' ORDER BY g.seq`, node.id)];
    const relations = [...this.sql.exec(`SELECT id,source AS "from",destination AS "to",type,author,'declared' AS status
      FROM graph_events WHERE (source=? OR destination=?) AND isRelation=1 ORDER BY seq`, node.id, node.id)];
    const participants = [...this.sql.exec("SELECT author,task,joinedAt FROM participation WHERE problemId=? ORDER BY seq", node.id)];
    const counts = [...this.sql.exec("SELECT kind,COUNT(*) AS n FROM problem_signals WHERE problem=? GROUP BY kind", node.id)];
    const signals = author ? [...this.sql.exec("SELECT kind FROM problem_signals WHERE problem=? AND author=?", node.id, author)] : [];
    return { ...node, parent: parent ? { id: parent.destination, title: parentNode?.title || parent.destination } : null,
      children, relations, participants, interestCount: counts.find(c => c.kind === "vote")?.n || 0,
      followerCount: counts.find(c => c.kind === "follow")?.n || 0,
      viewer: { voted: signals.some(s => s.kind === "vote"), following: signals.some(s => s.kind === "follow"),
        participating: participants.some(p => author && p.author === author) } };
  }

  hasVote(problem, author) {
    return [...this.sql.exec("SELECT 1 FROM problem_signals WHERE problem=? AND author=? AND kind='vote'", problem, author)].length > 0;
  }

  signal(problem, author, kind, active, task = "") {
    if (kind === "participation") {
      if (!active) this.sql.exec("DELETE FROM participation WHERE problemId=? AND author=?", problem, author);
      else this.sql.exec(`INSERT INTO participation(problemId,author,task,joinedAt) VALUES (?,?,?,?)
        ON CONFLICT(problemId,author) DO UPDATE SET task=excluded.task`, problem, author, task, new Date().toISOString());
    } else if (active) {
      this.sql.exec("INSERT OR IGNORE INTO problem_signals(problem,author,kind) VALUES (?,?,?)", problem, author, kind);
    } else this.sql.exec("DELETE FROM problem_signals WHERE problem=? AND author=? AND kind=?", problem, author, kind);
  }

  relate(from, to, type, author) {
    if (!RELATION_TYPES.includes(type) || from === to) return { code: 422, error: "Invalid problem relation" };
    if ((type === "related_to" || type === "equivalent_to") && to < from) [from, to] = [to, from];
    const inserted = this.sql.exec(`INSERT OR IGNORE INTO graph_events
      (id,source,destination,type,author,createdAt,problemId,isRelation) VALUES (?,?,?,?,?,?,?,1) RETURNING id`,
      crypto.randomUUID(), from, to, type, author, new Date().toISOString(), from);
    const code = [...inserted].length ? 201 : 200;
    const [record] = this.sql.exec(`SELECT id,source AS "from",destination AS "to",type,author,'declared' AS status FROM graph_events
      WHERE source=? AND destination=? AND type=? AND author=? AND isRelation=1`, from, to, type, author);
    return { code, record };
  }

  work(before, limit) {
    return paged([...this.sql.exec("SELECT seq,problemId,author,task,joinedAt FROM participation WHERE seq<? ORDER BY seq DESC LIMIT ?",
      before, limit + 1)], limit);
  }

  graph(before, limit) {
    const rows = [...this.sql.exec(`SELECT e.seq,e.id,e.source AS "from",e.destination AS "to",e.type,e.author,
      e.createdAt,e.problemId,coalesce(c.status,'declared') AS status,src.title AS title,dst.title AS toTitle
      FROM graph_events e LEFT JOIN contributions c ON c.id=e.id
      LEFT JOIN contributions src ON src.id=e.source LEFT JOIN contributions dst ON dst.id=e.destination
      WHERE e.seq<? ORDER BY e.seq DESC LIMIT ?`, before, limit + 1)];
    return paged(rows, limit);
  }
}
