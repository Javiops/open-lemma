#!/usr/bin/env python3
"""Frozen lexical TF-IDF baseline; inputs only for ranking, gold opened only to score."""
from collections import Counter
import json
import math
from pathlib import Path
import re
import time
HERE = Path(__file__).resolve().parent
start = time.perf_counter()
inputs = json.loads((HERE / 'fixtures/retrieval-inputs.json').read_text())
docs = inputs['candidateUniverse']
tokens = {d['id']: Counter(re.findall(r'[\w.]+|[∀∃≤≥↔→∧∨=<>+*]', d['statement'], re.UNICODE)) for d in docs}
df = Counter(t for terms in tokens.values() for t in terms)
idf = {t: math.log((1 + len(docs)) / (1 + n)) + 1 for t, n in df.items()}
vectors = {i: {t: n * idf[t] for t, n in terms.items()} for i, terms in tokens.items()}
norms = {i: math.sqrt(sum(x*x for x in v.values())) for i, v in vectors.items()}
def cosine(a, b):
    return sum(x * vectors[b].get(t, 0) for t, x in vectors[a].items()) / (norms[a] * norms[b] or 1)
rankings = {q['id']: sorted((d['id'] for d in docs if d['id'] != q['id']), key=lambda i: (-cosine(q['id'], i), i))[:5] for q in inputs['queries']}
# No labels are read above this line. Fixed configuration, no parameter selection.
gold = json.loads((HERE / 'fixtures/retrieval-gold.json').read_text())
report = {'algorithm': 'cosine TF-IDF, raw term counts, smoothed IDF fit on candidate statements, k=5, opaque-ID tie break; fixed before scoring; no tuning', 'inputs': 'retrieval-inputs.json', 'candidateCount': len(docs), 'perQuery': [], 'splits': {}, 'limits': gold['limitations']}
for split in ['development', 'heldout']:
    queries = [q for q in gold['queries'] if q['split'] == split]
    targets = recovered = hits = 0
    for q in queries:
        truth = {t['id'] for t in q['knownTargets']}
        found = truth & set(rankings[q['id']])
        targets += len(truth)
        recovered += len(found)
        hits += bool(found)
        report['perQuery'].append({'id': q['id'], 'split': split, 'knownPairs': len(truth), 'recovered': len(found), 'ranking': rankings[q['id']]})
    report['splits'][split] = {'queries': len(queries), 'knownPairs': targets, 'recovered': recovered, 'microRecallAt5': recovered / targets if targets else None, 'hitQueries': hits, 'queryHitFractionAt5': hits / len(queries) if queries else None, 'uniformRandomExpectedRecallAt5': 5 / (len(docs)-1)}
report['elapsedSeconds'] = time.perf_counter() - start
(HERE / 'fixtures/baseline-results.json').write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n')
print(json.dumps(report['splits']))
