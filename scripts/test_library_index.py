import copy
import json
from pathlib import Path
import tempfile
import unittest

from library_index import Library, identity, shard

SAMPLE = Path(__file__).parent / "math_corpus/fixtures/mathlib-sample.json"


class LibraryTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.lib = Library(self.root / "sample.sqlite")
        self.addCleanup(self.lib.db.close)
        self.sample = json.loads(SAMPLE.read_bytes())

    def index(self, bundle, scope="sample"):
        with self.lib.db:
            changes = self.lib.ingest(bundle,scope)
            manifest = self.lib.export(self.root)
        return changes,manifest

    def entries(self, manifest, direction, key):
        blob = manifest[direction][shard(key)].split("/")[-1]
        return json.loads((self.root / "blobs" / blob).read_text()).get(key, [])

    def test_real_mathlib_roundtrip_dedup_and_reproducibility(self):
        changes,manifest=self.index(self.sample)
        self.assertEqual(changes, len(self.sample["declarations"]))
        self.assertEqual((0,manifest), self.index(self.sample))
        counts = sum(len(d["typeRefs"])+len(d["valueRefs"] or []) for d in self.sample["declarations"])
        self.assertEqual(manifest["edgeCount"],counts)
        for decl in self.sample["declarations"]:
            key=identity("mathlib",decl["name"])
            edges=self.entries(manifest,"forward",key)
            self.assertEqual({(e["type"],e["toName"]) for e in edges},
                {(kind,name) for kind,refs in (("type_ref",decl["typeRefs"]),("value_ref",decl["valueRefs"])) for name in refs or []})
            for e in edges:
                self.assertIn(e,self.entries(manifest,"reverse",e["to"]))
        _,second=self.index(dict(self.sample,declarations=self.sample["declarations"][::-1]))
        self.assertEqual(manifest,second)

    def test_scope_and_revision_invalidation(self):
        _,org=self.index(self.sample)
        d=self.sample["declarations"][0]; key=identity("mathlib",d["name"])
        small=dict(self.sample,declarations=[d])
        self.assertEqual(self.index(small,"overlap")[0],0)
        _,partial=self.index(dict(self.sample,declarations=[]))
        self.assertEqual(partial["count"],1)
        self.assertEqual(self.entries(org,"entities",key),self.entries(partial,"entities",key))
        revised=dict(small,revision="new-revision")
        _,current=self.index(revised,"sample")
        self.assertNotEqual(self.entries(current,"entities",key)["version"],self.entries(org,"entities",key)["version"])
        self.assertEqual(len(current["sources"][0]["scopes"]),1)
        _,empty=self.index(dict(revised,declarations=[]))
        self.assertEqual((empty["count"],empty["edgeCount"]),(0,0))
        self.assertFalse(self.entries(empty,"reverse",identity("mathlib",d["typeRefs"][0])))
        self.assertNotEqual(identity("another-project",d["name"]),key)

    def test_failure_leaves_previous_revision(self):
        self.index(self.sample)
        bad=copy.deepcopy(self.sample);bad["revision"]="broken";bad["declarations"][0]["typeRefs"]=None
        with self.assertRaises(ValueError):
            self.index(bad)
        self.assertEqual(self.index(self.sample)[0],0)

    def test_hot_node_paged_both_ways_and_clean_reexport(self):
        names=[f"Fixture.large{i}" for i in range(260)]
        declarations = [dict(name=name,kind="theorem",statement="True",module="Fixture",
                             typeRefs=["Fixture.host"],valueRefs=None,bodyStatus="no_value") for name in names]
        declarations.append(dict(name="Fixture.host",kind="theorem",statement="True",module="Fixture",
                                 typeRefs=names,valueRefs=[],bodyStatus="available"))
        _,manifest=self.index(dict(self.sample,declarations=declarations))
        host=identity("mathlib","Fixture.host")
        for direction in ("forward","reverse"):
            route=self.entries(manifest,direction,host)
            self.assertEqual((route["total"],len(route["pages"])),(260,3))
            self.assertEqual([len(json.loads((self.root/"blobs"/p.split("/")[-1]).read_text())) for p in route["pages"]],[128,128,4])
        fresh=self.root/"republished"
        with self.lib.db:
            self.assertEqual(self.lib.export(fresh),manifest)
        self.assertEqual({p.name for p in (self.root/"blobs").iterdir()},{p.name for p in (fresh/"blobs").iterdir()})
