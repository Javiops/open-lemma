#!/usr/bin/env python3
"""Ingest pinned Lean declaration snapshots incrementally and publish content-addressed index shards.

python3 scripts/library_index.py --database /tmp/math-index.sqlite --output site/dist/api/library scripts/math_corpus/fixtures/mathlib-sample.json
Each file is an authoritative snapshot of its *sample scope*, not of the entire project.
A revision change invalidates all current scopes of that project; submit all desired scopes together.
"""
import argparse
import hashlib
import itertools
import json
import sqlite3
import tempfile
from pathlib import Path

SHARDS = 32


def packed(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"), allow_nan=False)


def digest(value):
    return hashlib.sha256(value.encode("utf-8")).hexdigest()


def identity(project, name):
    return "lean-" + digest(packed([project, name]))


def shard(key, count=SHARDS):
    # Same ASCII FNV-1a as the Worker's shardFor.
    h = 2166136261
    for byte in key.encode("ascii"):
        h = ((h ^ byte) * 16777619) & 0xFFFFFFFF
    return h % count


class Library:
    def __init__(self, path, shards=SHARDS):
        if not 1 <= shards <= 4096:
            raise ValueError("Choose 1 to 4096 index shards")
        self.shards = shards
        self.db = sqlite3.connect(path)
        self.db.row_factory = sqlite3.Row
        self.db.executescript("""
        CREATE TABLE IF NOT EXISTS settings(key TEXT PRIMARY KEY, value INTEGER);
        CREATE TABLE IF NOT EXISTS sources(project TEXT PRIMARY KEY, rev TEXT, toolchain TEXT);
        CREATE TABLE IF NOT EXISTS scopes(project TEXT, scope TEXT, fingerprint TEXT, metadata TEXT, PRIMARY KEY(project,scope));
        CREATE TABLE IF NOT EXISTS decls(id TEXT PRIMARY KEY, project TEXT, scope TEXT, shard INTEGER, version TEXT, doc TEXT);
        CREATE INDEX IF NOT EXISTS by_scope ON decls(project,scope);
        CREATE TABLE IF NOT EXISTS scope_docs(project TEXT,scope TEXT,id TEXT,PRIMARY KEY(project,scope,id));
        CREATE INDEX IF NOT EXISTS scopes_for_id ON scope_docs(id);
        CREATE INDEX IF NOT EXISTS by_shard ON decls(shard,id);
        CREATE TABLE IF NOT EXISTS refs(subject TEXT, object TEXT, type TEXT, srcSh INTEGER, dstSh INTEGER, evidence TEXT,
          PRIMARY KEY(subject,object,type));
        CREATE INDEX IF NOT EXISTS refs_fwd ON refs(srcSh,subject,object,type);
        CREATE INDEX IF NOT EXISTS refs_rev ON refs(dstSh,object,subject,type);
        CREATE TABLE IF NOT EXISTS dirty(kind TEXT, bucket INTEGER, PRIMARY KEY(kind,bucket));
        CREATE TABLE IF NOT EXISTS blobs(kind TEXT,bucket INTEGER,hash TEXT,data TEXT,PRIMARY KEY(kind,bucket));
        CREATE TABLE IF NOT EXISTS edge_pages(kind TEXT,bucket INTEGER,hash TEXT,data TEXT,PRIMARY KEY(kind,bucket,hash));
        """)

        previous=self.db.execute("SELECT value FROM settings WHERE key='shards'").fetchone()
        if previous and previous[0]!=shards:
            raise ValueError("Use a fresh index database when changing its shard count")
        self.db.execute("INSERT OR IGNORE INTO settings VALUES('shards',?)", (shards,))
        layout=self.db.execute("SELECT value FROM settings WHERE key='layout'").fetchone()
        if not layout or layout[0]!=2:
            self.db.execute("INSERT OR IGNORE INTO dirty SELECT kind,bucket FROM blobs")
            self.db.execute("INSERT OR REPLACE INTO settings VALUES('layout',2)")
        self.db.commit()

    def bucket(self, key):
        return shard(key, self.shards)

    def mark(self, kind, bucket):
        self.db.execute("INSERT OR IGNORE INTO dirty VALUES(?,?)", (kind, bucket))

    def remove(self, ident):
        for row in self.db.execute("SELECT DISTINCT dstSh FROM refs WHERE subject=?", (ident,)):
            self.mark("reverse", row[0])
        self.mark("entities", self.bucket(ident))
        self.mark("forward", self.bucket(ident))
        self.db.execute("DELETE FROM refs WHERE subject=?", (ident,))
        self.db.execute("DELETE FROM decls WHERE id=?", (ident,))

    def ingest(self, bundle, scope):
        if bundle.get("schemaVersion") != "closedmath.math-corpus.v1":
            raise ValueError("Unsupported math corpus schema")
        project, revision, toolchain = (bundle.get(k) for k in ("project", "revision", "toolchain"))
        if not all(isinstance(v, str) and v for v in (project, revision, toolchain)) or not isinstance(bundle.get("declarations"), list):
            raise ValueError("Bundle requires project, revision, toolchain and declarations")
        fingerprint = digest(packed(bundle))
        metadata = {k: bundle.get(k) for k in ("schemaVersion", "scope", "algorithm", "artifacts")}
        existing = self.db.execute("SELECT rev,toolchain FROM sources WHERE project=?", (project,)).fetchone()
        if existing and tuple(existing) != (revision, toolchain):
            for row in list(self.db.execute("SELECT id FROM decls WHERE project=?", (project,))):
                self.remove(row[0])
            self.db.execute("DELETE FROM scopes WHERE project=?", (project,))
            self.db.execute("DELETE FROM scope_docs WHERE project=?", (project,))
        self.db.execute("INSERT INTO sources VALUES(?,?,?) ON CONFLICT(project) DO UPDATE SET rev=excluded.rev,toolchain=excluded.toolchain",
                        (project, revision, toolchain))
        previous = self.db.execute("SELECT fingerprint FROM scopes WHERE project=? AND scope=?", (project, scope)).fetchone()
        if previous and previous[0] == fingerprint:
            return 0
        self.db.execute("INSERT OR REPLACE INTO scopes VALUES(?,?,?,?)", (project, scope, fingerprint, packed(metadata)))
        previous_members = {r[0] for r in self.db.execute("SELECT id FROM scope_docs WHERE project=? AND scope=?", (project,scope))}
        seen = set()
        changed = 0
        for d in bundle["declarations"]:
            name, module, kind, statement = (d.get(k) for k in ("name", "module", "kind", "statement"))
            if not all(isinstance(v, str) and v for v in (name, module, kind, statement)):
                raise ValueError("Missing Lean name, module, kind or statement")
            ident = identity(project, name)
            if ident in seen:
                raise ValueError(f"Duplicate declaration {name} in scope")
            seen.add(ident)
            module_path = module.replace(".", "/")
            artifacts = [a for a in (metadata["artifacts"] or []) if a.get("path", "").startswith(module_path+".")
                         or ("/" + module_path+".") in a.get("path", "") or a.get("path") in ("lean-toolchain", "lake-manifest.json")]
            canonical = {k:v for k,v in d.items() if k != "references"}
            canonical["references"] = [{k:v for k,v in ref.items() if k!="inSample"} for ref in d.get("references", [])]
            version = digest(packed([project, revision, toolchain, canonical, metadata["algorithm"], artifacts]))
            prior = self.db.execute("SELECT version,scope FROM decls WHERE id=?", (ident,)).fetchone()
            other_owner = self.db.execute("SELECT 1 FROM scope_docs WHERE id=? AND scope!=?", (ident, scope)).fetchone()
            if prior and other_owner and prior[0] != version:
                raise ValueError(f"Conflicting declaration {name} across scopes")
            self.db.execute("INSERT OR IGNORE INTO scope_docs VALUES(?,?,?)", (project,scope,ident))
            if prior and prior[0] == version:
                continue
            self.remove(ident)
            doc = {"id":ident, "version":version, "sourceId":project, "sourceRevision":revision, "toolchain":toolchain,
                   "versionedId":f"{project}@{revision}:{name}", "qualifiedName":name, "module":module, "kind":kind,
                   "typeText":statement,"source":d.get("source"),"bodyStatus":d.get("bodyStatus")}
            self.db.execute("INSERT INTO decls VALUES(?,?,?,?,?,?)", (ident, project, scope, self.bucket(ident), version, packed(doc)))
            ref_meta = {ref["name"]:ref.get("module") for ref in d.get("references", [])}
            for position, field in (("type_ref", "typeRefs"), ("value_ref", "valueRefs")):
                names = d.get(field)
                if field == "valueRefs" and names is None:
                    continue
                if not isinstance(names, list) or not all(isinstance(n,str) and n for n in names):
                    raise ValueError(f"Invalid {field} for {name}")
                for target in sorted(set(names)):
                    dest = identity(project,target)
                    evidence = {"from":ident, "to":dest, "fromName":name, "toName":target,
                                "fromVersion":version,"targetModule":ref_meta.get(target), "type":position, "status":"observed",
                                "sourceId":project,"sourceRevision":revision,"toolchain":toolchain}
                    self.db.execute("INSERT INTO refs VALUES(?,?,?,?,?,?)",
                                    (ident, dest, position, self.bucket(ident), self.bucket(dest), packed(evidence)))
                    self.mark("reverse",self.bucket(dest))
            changed += 1
        for removed in previous_members - seen:
            self.db.execute("DELETE FROM scope_docs WHERE project=? AND scope=? AND id=?", (project,scope,removed))
            if not self.db.execute("SELECT 1 FROM scope_docs WHERE id=?", (removed,)).fetchone():
                self.remove(removed)
                changed += 1
        return changed

    def edge_directory(self, kind, bucket):
        column, key = ("srcSh", "subject") if kind == "forward" else ("dstSh", "object")
        sorted_edges = self.db.execute(
            f"SELECT {key}, evidence FROM refs WHERE {column}=? ORDER BY {key}, subject, object, type", (bucket,))
        directory = {}
        self.db.execute("DELETE FROM edge_pages WHERE kind=? AND bucket=?", (kind, bucket))
        for node, rows in itertools.groupby(sorted_edges, key=lambda row: row[0]):
            pages, total = [], 0
            edges = (json.loads(row[1]) for row in rows)
            page = list(itertools.islice(edges, 128))
            while page:
                following = list(itertools.islice(edges, 128))
                if not following and not pages:
                    directory[node] = page
                    break
                data = packed(page)
                fingerprint = digest(data)
                self.db.execute("INSERT OR IGNORE INTO edge_pages VALUES(?,?,?,?)", (kind, bucket, fingerprint, data))
                pages.append(f"/api/library/blobs/{fingerprint}.json")
                total += len(page)
                directory[node] = {"pages": pages, "total": total, "pageSize":128}
                page = following
        return directory

    def export(self, out):
        out.mkdir(parents=True, exist_ok=True)
        blobdir = out / "blobs"
        blobdir.mkdir(exist_ok=True)
        groups = {}
        sizes = []
        for kind in ("entities","forward","reverse"):
            groups[kind]=[]
            for bucket in range(self.shards):
                old=self.db.execute("SELECT hash FROM blobs WHERE kind=? AND bucket=?", (kind,bucket)).fetchone()
                dirty=self.db.execute("SELECT 1 FROM dirty WHERE kind=? AND bucket=?", (kind,bucket)).fetchone()
                if not old or dirty:
                    if kind=="entities":
                        obj={r["id"]:json.loads(r["doc"]) for r in self.db.execute("SELECT id,doc FROM decls WHERE shard=? ORDER BY id", (bucket,))}
                    else:
                        obj=self.edge_directory(kind,bucket)
                    data=packed(obj)
                    h=digest(data)
                    self.db.execute("INSERT OR REPLACE INTO blobs VALUES(?,?,?,?)",(kind,bucket,h,data))
                    self.db.execute("DELETE FROM dirty WHERE kind=? AND bucket=?",(kind,bucket))
                else: h=old[0]
                dest=blobdir/(h+".json")
                if not dest.exists():
                    row=self.db.execute("SELECT data FROM blobs WHERE kind=? AND bucket=?", (kind,bucket)).fetchone()
                    dest.write_text(row[0],encoding="utf-8")
                for page in self.db.execute("SELECT hash FROM edge_pages WHERE kind=? AND bucket=?", (kind,bucket)):
                    path=blobdir/(page[0]+".json")
                    if not path.exists():
                        value=self.db.execute("SELECT data FROM edge_pages WHERE kind=? AND bucket=? AND hash=?", (kind,bucket,page[0])).fetchone()
                        path.write_text(value[0],encoding="utf-8")
                groups[kind].append("/api/library/blobs/"+dest.name)
                if kind=="entities": sizes.append(self.db.execute("SELECT COUNT(*) FROM decls WHERE shard=?",(bucket,)).fetchone()[0])
        sources=[{"sourceId":r["project"],"sourceRevision":r["rev"],"toolchain":r["toolchain"],
                  "scopes":[{"id":s["scope"],**json.loads(s["metadata"])} for s in self.db.execute("SELECT scope,metadata FROM scopes WHERE project=? ORDER BY scope",(r["project"],))]}
                 for r in self.db.execute("SELECT * FROM sources ORDER BY project")]
        manifest={"schemaVersion":1,"sources":sources,"count":sum(sizes),"shardCounts":sizes,
                  "edgeCount":self.db.execute("SELECT count(*) FROM refs").fetchone()[0],**groups}
        manifest["version"]=digest(packed(manifest))
        dest=out/"manifest.json"
        with tempfile.NamedTemporaryFile(mode="w",dir=out,encoding="utf-8",delete=False) as tmp:
            tmp.write(packed(manifest))
        Path(tmp.name).replace(dest)
        return manifest


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--shards", type=int, default=SHARDS, help="Bucket count for this database (32 for the sample; choose more for a full library)")
    parser.add_argument("--database",required=True,type=Path)
    parser.add_argument("--output",required=True,type=Path)
    parser.add_argument("inputs",nargs="*",type=Path)
    args=parser.parse_args()
    args.database.parent.mkdir(parents=True,exist_ok=True)
    lib=Library(args.database,args.shards)
    changed=0
    revisions={}
    with lib.db:
        for path in args.inputs:
            obj=json.loads(path.read_bytes())
            source=obj.get("project")
            if source in revisions and revisions[source]!=obj.get("revision"):
                raise ValueError("Conflicting active revisions for "+str(source))
            revisions[source]=obj.get("revision")
            scope=obj.get("scope") or {}
            name=scope.get("id") or "+".join(sorted(scope.get("modules",[]))) or path.name
            changed+=lib.ingest(obj,name)
        m=lib.export(args.output)
    print(json.dumps({"changed":changed,"declarations":m["count"],"edges":m["edgeCount"],"version":m["version"]}))


if __name__=="__main__":
    main()
