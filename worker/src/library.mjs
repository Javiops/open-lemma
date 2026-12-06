import { shardFor } from "../../shared/discovery.mjs";

// A request reads only the shards that contain its subjects or edges. External
// constants keep an identity scoped to the compiled environment, not a guessed
// cross-library identity. Observations never change a question's status.
export class LeanLibrary {
  constructor(site, send = fetch) {
    this.site = site;
    this.send = send;
    this.files = new Map();
  }
  async load(path) {
    if (!/^\/api\/library\/(?:manifest\.json|blobs\/[a-f0-9]{64}\.json)$/.test(path))
      throw Error("Invalid library asset");
    const send = this.send,
      response = await send(new URL(path, this.site), {
        redirect: "manual",
        signal: AbortSignal.timeout(6000),
      });
    if (!response.ok) throw Error("Library snapshot unavailable");
    return response.json();
  }
  async manifest() {
    if (!this.meta || Date.now() > this.expires) {
      this.meta = await this.load("/api/library/manifest.json");
      this.expires = Date.now() + 15000;
    }
    return this.meta;
  }
  async bucket(path) {
    if (!this.files.has(path)) {
      const data = await this.load(path);
      if (this.files.size >= 12) this.files.delete(this.files.keys().next().value);
      this.files.set(path, data);
    }
    return this.files.get(path);
  }
  async edges(directory, offset, limit) {
    if (Array.isArray(directory))
      return { items: directory.slice(offset, offset + limit), count: directory.length };
    if (!directory) return { items: [], count: 0 };
    const end = Math.min(offset + limit, directory.total),
      items = [];
    for (let i = offset; i < end;) {
      const page = await this.bucket(directory.pages[Math.floor(i / directory.pageSize)]);
      const start = i % directory.pageSize,
        take = Math.min(end - i, page.length - start);
      if (take <= 0) throw Error("Invalid adjacency page");
      items.push(...page.slice(start, start + take));
      i += take;
    }
    return { items, count: directory.total };
  }
  async get(id, inOffset = 0, outOffset = 0, limit = 128) {
    const m = await this.manifest(),
      i = shardFor(id, m.entities.length);
    const [nodes, out, ins] = await Promise.all([
      this.bucket(m.entities[i]),
      this.bucket(m.forward[i]),
      this.bucket(m.reverse[i]),
    ]);
    const [incoming, outgoing] = await Promise.all([
      this.edges(ins[id], inOffset, limit),
      this.edges(out[id], outOffset, limit),
    ]);
    const witnessed = nodes[id] ? null : incoming.items[0] || (await this.edges(ins[id], 0, 1)).items[0];
    const declaration =
      nodes[id] ||
      (witnessed
        ? {
            id,
            qualifiedName: witnessed.toName,
            module: witnessed.targetModule,
            sourceId: null,
            sourceRevision: null,
            environmentProject: witnessed.sourceId,
            environmentRevision: witnessed.sourceRevision,
            external: true,
            version: null,
          }
        : null);
    if (!declaration) return null;
    return {
      snapshot: m.version,
      declaration,
      outgoing: outgoing.items,
      incoming: incoming.items,
      outgoingCount: outgoing.count,
      incomingCount: incoming.count,
      nextIncoming: inOffset + limit < incoming.count ? inOffset + limit : null,
      nextOutgoing: outOffset + limit < outgoing.count ? outOffset + limit : null,
    };
  }
  async list(before, limit) {
    const m = await this.manifest(),
      start = Math.min(before, m.count),
      items = [];
    let offset = 0;
    for (let i = 0; i < m.shardCounts.length && items.length < limit; i++) {
      const end = offset + m.shardCounts[i];
      if (end > m.count - start && m.shardCounts[i]) {
        const bucket = await this.bucket(m.entities[i]);
        const values = Object.values(bucket);
        for (let j = Math.max(0, m.count - start - offset); j < values.length && items.length < limit; j++)
          items.push(values[j]);
      }
      offset = end;
    }
    return {
      snapshot: m.version,
      sources: m.sources,
      items,
      nextCursor: start > items.length ? start - items.length : null,
      count: m.count,
      edgeCount: m.edgeCount,
    };
  }
}

let library;
export async function libraryRoute(request, site, path, json) {
  if (request.method !== "GET") return json({ error: "Read-only library" }, 405);
  if (!library || library.site !== site) library = new LeanLibrary(site);
  const params = new URL(request.url).searchParams;
  try {
    if (path === "/v1/library") {
      const limit = Number(params.get("limit") ?? 20),
        before = Number(params.get("before") ?? Number.MAX_SAFE_INTEGER);
      if (
        !Number.isSafeInteger(limit) ||
        limit < 1 ||
        limit > 100 ||
        !Number.isSafeInteger(before) ||
        before < 1
      )
        return json({ error: "Invalid pagination" }, 400);
      const data = await library.list(before, limit);
      if (params.has("snapshot") && params.get("snapshot") !== data.snapshot)
        return json({ error: "Library snapshot changed" }, 409);
      return json(data);
    }
    const key = /^\/v1\/library\/(lean-[a-f0-9]{64})$/.exec(path);
    const incoming = Number(params.get("incomingOffset") ?? 0),
      outgoing = Number(params.get("outgoingOffset") ?? 0),
      limit = Number(params.get("limit") ?? 128);
    if (
      ![incoming, outgoing].every((v) => Number.isSafeInteger(v) && v >= 0) ||
      !Number.isInteger(limit) ||
      limit < 1 ||
      limit > 128
    )
      return json({ error: "Invalid adjacency pagination" }, 400);
    const data = key && (await library.get(key[1], incoming, outgoing, limit));
    if (data && params.has("snapshot") && params.get("snapshot") !== data.snapshot)
      return json({ error: "Library snapshot changed" }, 409);
    return data ? json(data) : json({ error: "Unknown declaration" }, 404);
  } catch {
    return json({ error: "Library snapshot unavailable" }, 503);
  }
}
