#!/usr/bin/env python3
"""Independent per-declaration parity, source rebuild, schema and controlled-case checks."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile
from generate import HERE, REV, MODULE, SOURCE, sha

ap = argparse.ArgumentParser()
ap.add_argument('--mathlib', type=Path, required=True)
ap.add_argument('--lean-bin', type=Path, required=True)
ap.add_argument('--output', type=Path, default=HERE / 'fixtures/verification.json')
a = ap.parse_args()
root = a.mathlib.resolve()
env = dict(os.environ, PATH=str(a.lean_bin.resolve()) + os.pathsep + os.environ['PATH'])
def run(cmd, cwd=root, e=env):
    try:
        return subprocess.check_output(cmd, cwd=cwd, env=e, text=True, stderr=subprocess.STDOUT)
    except subprocess.CalledProcessError as err:
        print(err.output, flush=True)
        raise

sample = json.loads((HERE / 'fixtures/mathlib-sample.json').read_text())
assert run(['git', 'rev-parse', 'HEAD']).strip() == REV
rows = sample['declarations']
assert len({d['id'] for d in rows}) == len(rows)
search = run(['lake', 'env', 'printenv', 'LEAN_PATH']).strip()
inspect_env = dict(env, LEAN_PATH=search)
for artifact in sample['artifacts']:
    path = (HERE.parents[1] if artifact['path'].startswith('scripts/') else root) / artifact['path']
    assert sha(path) == artifact['sha256'], str(path)
assert (HERE / 'fixtures/Pairing.lean').read_bytes() == (root / SOURCE).read_bytes()
parity = []
for d in rows:
    r = json.loads(run(['lean', '--run', str(HERE.parent / 'MatchingRefs.lean'), MODULE, d['name']], e=inspect_env))
    assert r['typeRefs'] == d['typeRefs'] and r['valueRefs'] == d['valueRefs'], d['name']
    assert d['typeRefs'] == sorted(set(d['typeRefs']))
    assert d['valueRefs'] is None or d['valueRefs'] == sorted(set(d['valueRefs']))
    expected = {(n, pos) for pos, key in [('type', 'typeRefs'), ('value', 'valueRefs')] for n in (d[key] or [])}
    actual = {(r['name'], pos) for r in d['references'] for pos in r['positions']}
    assert expected == actual
    assert not {'sorryAx', 'Lean.ofReduceBool', 'Lean.trustCompiler'} & set(d['valueRefs'] or [])
    parity.append(d['name'])
print(f'MatchingRefs parity: {len(parity)} declarations', flush=True)
with tempfile.TemporaryDirectory(prefix='closedmath-corpus-verify-') as tmp:
    tmp = Path(tmp)
    # Lean resolves a package by its first root directory, so a partial Mathlib
    # directory shadows all later roots. Link unchanged siblings into the overlay.
    original = root / '.lake/build/lib/lean'
    relative = Path('Mathlib/Data/Nat')
    for depth in range(4):
        prefix = Path(*relative.parts[:depth])
        dst = tmp / prefix
        dst.mkdir(parents=True, exist_ok=True)
        for child in (original / prefix).iterdir():
            if depth < 3 and child.name == relative.parts[depth]:
                continue
            if depth == 3 and child.name.startswith('Pairing.'):
                continue
            (dst / child.name).symlink_to(child, target_is_directory=child.is_dir())
    compiled = tmp / 'Mathlib/Data/Nat/Pairing.olean'
    rebuild_log = run(['lake', 'env', 'lean', '-o', str(compiled), SOURCE])
    rebuilt_env = dict(env, LEAN_PATH=str(tmp) + os.pathsep + search)
    rebuilt = [json.loads(x) for x in run(['lean', '--run', str(HERE / 'Extract.lean'), MODULE], e=rebuilt_env).splitlines()]
    keys = ['name', 'module', 'kind', 'statement', 'statementExpr', 'typeRefs', 'valueRefs', 'bodyStatus']
    assert [{k: d[k] for k in keys} for d in rebuilt] == [{k: d[k] for k in keys} for d in rows]
    application_log = run(['lean', str(HERE / 'fixtures/ApplicationCases.lean')], cwd=HERE / 'fixtures', e=inspect_env)
    cases = HERE / 'fixtures/ReferenceCases.lean'
    run(['lean', '-o', str(tmp / 'ReferenceCases.olean'), str(cases)], cwd=cases.parent)
    actual_cases = run(['lean', '--run', str(HERE / 'Extract.lean'), 'ReferenceCases'], e=dict(env, LEAN_PATH=str(tmp)))
    assert actual_cases == (HERE / 'fixtures/reference-cases.jsonl').read_text()
    cases_by_name = {d['name']: d for d in map(json.loads, actual_cases.splitlines())}
    assert cases_by_name['ReferenceCases.assumed']['valueRefs'] is None
    assert cases_by_name['ReferenceCases.assumed']['bodyStatus'] == 'axiom'
    assert cases_by_name['ReferenceCases.typeUniverse']['valueRefs'] == []
    assert cases_by_name['ReferenceCases.typeUniverse']['bodyStatus'] == 'available'
    assert cases_by_name['ReferenceCases.seven']['valueRefs'] == ['Nat', 'OfNat.ofNat', 'instOfNatNat']
    assert cases_by_name['ReferenceCases.usesBase']['typeRefs'] == ['True']
    assert cases_by_name['ReferenceCases.usesBase']['valueRefs'] == ['ReferenceCases.base']
    report = {'schemaVersion': 'closedmath.math-corpus-verification.v1', 'revision': REV, 'leanVersion': run(['lean', '--version']).strip(), 'sampleSha256': sha(HERE / 'fixtures/mathlib-sample.json'), 'matchingRefsSha256': sha(HERE.parent / 'MatchingRefs.lean'), 'matchingRefsParity': {'passed': len(parity), 'names': parity}, 'sourceRebuild': {'exitCode': 0, 'log': rebuild_log, 'sourceSha256': sha(root / SOURCE), 'rebuiltOleanSha256': sha(compiled), 'semanticRowsEqual': len(rebuilt)}, 'controlledCases': {'passed': 5, 'checks': ['axiom null', 'sort body available with empty refs', 'numeral elaboration retains OfNat constants', 'type-only True', 'value-only ReferenceCases.base']}, 'applicationCases': {'passed': 2, 'sourceSha256': sha(HERE / 'fixtures/ApplicationCases.lean'), 'log': application_log, 'checks': ['strict monotonicity applied with explicit hypothesis', 'formal negation of the claimed strict conclusion under weakened nonstrict hypothesis']}, 'directForbiddenConstantsAbsent': ['sorryAx', 'Lean.ofReduceBool', 'Lean.trustCompiler'], 'limits': ['Imports are trusted compiled dependencies; source rebuild checks this module against them, not all mathlib from source.', 'Absence of direct forbidden constants is not a transitive axiom audit.', 'Parity with MatchingRefs validates batching and separation, not an independent implementation of Lean constant folding.']}
    a.output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n')
print('Source rebuilt; 39 semantic rows equal; controlled cases passed.')
