#!/usr/bin/env python3
"""Seal the current locally verified artifacts with a release identity and checksums."""
import hashlib
import json
from pathlib import Path
HERE = Path(__file__).resolve().parent
FIX = HERE / 'fixtures'
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
sample = json.loads((FIX / 'mathlib-sample.json').read_text())
verified = json.loads((FIX / 'verification.json').read_text())
assert verified['sampleSha256'] == sha(FIX / 'mathlib-sample.json')
assert verified['matchingRefsParity']['passed'] == verified['sourceRebuild']['semanticRowsEqual'] == len(sample['declarations'])
release = {'release': 'mathlib-pairing-31ce06-v1', 'schemaVersion': sample['schemaVersion'], 'project': sample['project'], 'revision': sample['revision'], 'toolchain': sample['toolchain'], 'scope': sample['scope'], 'corpusSha256': sha(FIX / 'mathlib-sample.json'), 'verificationSha256': sha(FIX / 'verification.json'), 'retrievalInputsSha256': sha(FIX / 'retrieval-inputs.json'), 'retrievalGoldSha256': sha(FIX / 'retrieval-gold.json'), 'baselineResultsSha256': sha(FIX / 'baseline-results.json'), 'status': 'local_verified_sample', 'sourceControl': 'upstream revision pinned; artifact checksums recorded in SHA256SUMS'}
(HERE / 'RELEASE.json').write_text(json.dumps(release,ensure_ascii=False,indent=2)+'\n')
files = sorted(p for p in HERE.rglob('*') if p.is_file() and '__pycache__' not in p.parts and p.name != 'SHA256SUMS')
(HERE / 'SHA256SUMS').write_text(''.join(f'{sha(p)}  {p.relative_to(HERE)}\n' for p in files))
print(f'Sealed {len(files)} artifacts: {release["release"]}')
