#!/usr/bin/env python3
"""Extract the pinned Nat.Pairing environment; requires official Lean/mathlib artifacts."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
REV = '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
MODULE = 'Mathlib.Data.Nat.Pairing'
SOURCE = 'Mathlib/Data/Nat/Pairing.lean'

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def run(cmd, root, env):
    return subprocess.check_output(cmd, cwd=root, env=env, text=True)

def generate(root, lean_bin):
    env = dict(os.environ, PATH=str(lean_bin) + os.pathsep + os.environ['PATH'])
    assert run(['git', 'rev-parse', 'HEAD'], root, env).strip() == REV
    assert not run(['git', 'status', '--porcelain', '--untracked-files=no'], root, env).strip(), 'Modified mathlib checkout'
    version = run(['lean', '--version'], root, env).strip()
    assert 'version 4.37.0-rc1,' in version
    rows = [json.loads(x) for x in run(['lake', 'env', 'lean', '--run', str(HERE / 'Extract.lean'), MODULE], root, env).splitlines()]
    ilean = root / '.lake/build/lib/lean/Mathlib/Data/Nat/Pairing.ilean'
    locations = json.loads(ilean.read_text())['decls']
    source_text = (root / SOURCE).read_text()
    names = {r['name'] for r in rows}
    for r in rows:
        loc = locations.get(r['name'])
        line = loc[4] + 1 if loc else None  # .ilean stores zero-based positions
        r['source'] = {'path': SOURCE, 'line': line, 'url': f'https://github.com/leanprover-community/mathlib4/blob/{REV}/{SOURCE}' + (f'#L{line}' if line else ''), 'locationEvidence': 'ilean_decl_range' if loc else 'module_only_generated_declaration'}
        r['id'] = f'mathlib@{REV}:{r["name"]}'
        r['generatedOrNoSourceRange'] = loc is None
        for ref in r['references']:
            ref['inSample'] = ref['name'] in names
    paths = [SOURCE, 'lean-toolchain', 'lake-manifest.json'] + [f'.lake/build/lib/lean/Mathlib/Data/Nat/Pairing.{ext}' for ext in ['olean', 'olean.private', 'olean.server', 'ilean']]
    artifacts = [{'path': p, 'sha256': sha(root / p), 'bytes': (root / p).stat().st_size} for p in paths]
    artifacts += [{'path': 'scripts/math_corpus/Extract.lean', 'sha256': sha(HERE / 'Extract.lean'), 'bytes': (HERE / 'Extract.lean').stat().st_size}, {'path': 'scripts/MatchingRefs.lean', 'sha256': sha(HERE.parent / 'MatchingRefs.lean'), 'bytes': (HERE.parent / 'MatchingRefs.lean').stat().st_size}]
    return {'schemaVersion': 'closedmath.math-corpus.v1', 'project': 'mathlib', 'revision': REV, 'toolchain': 'leanprover/lean4:v4.37.0-rc1', 'leanVersion': version, 'scope': {'modules': [MODULE], 'coverage': 'all_constants_owned_by_module_in_importAll_environment', 'declarations': len(rows), 'withSourceRange': sum(r['source']['line'] is not None for r in rows), 'sourceLines': len(source_text.splitlines())}, 'algorithm': {'import': 'Lean.importModules importAll=true loadExts=false; no imported initializers', 'ownership': 'Environment.getModuleIdxFor? equals requested module', 'references': 'Expr.getUsedConstants, unique sorted names; type and value? allowOpaque=true independently; no unfolding and no transitive closure', 'statement': 'Meta.ppExpr pp.fullNames=true; statementExpr is raw elaborated Expr text', 'bodyAvailability': 'valueRefs=null iff ConstantInfo.value? allowOpaque=true returned none', 'sourceLocations': 'zero-based .ilean decl name positions converted to one-based; missing ranges explicitly null', 'moduleImports': 'separate metadata, never declaration edges'}, 'directModuleImports': json.loads(ilean.read_text())['directImports'], 'artifacts': artifacts, 'declarations': rows}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--mathlib', type=Path, required=True)
    ap.add_argument('--lean-bin', type=Path, required=True)
    ap.add_argument('--output', type=Path, default=HERE / 'fixtures/mathlib-sample.json')
    args = ap.parse_args()
    data = generate(args.mathlib.resolve(), args.lean_bin.resolve())
    args.output.write_text(json.dumps(data, ensure_ascii=False, indent=2) + '\n')
    print(json.dumps(data['scope']))

if __name__ == '__main__':
    main()
