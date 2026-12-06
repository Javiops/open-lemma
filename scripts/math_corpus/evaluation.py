#!/usr/bin/env python3
"""Freeze a query-disjoint observed-reference retrieval set, with separate hidden labels."""
import hashlib
import json
from pathlib import Path
HERE = Path(__file__).resolve().parent
sample = json.loads((HERE / 'fixtures/mathlib-sample.json').read_text())
def opaque(name):
    return hashlib.sha256(('closedmath-pairing-eval-v1:' + name).encode()).hexdigest()[:20]
def write(name, obj):
    (HERE / 'fixtures' / name).write_text(json.dumps(obj, ensure_ascii=False, indent=2) + '\n')
# Explicit source ranges exclude generated proof auxiliaries and generated duals from retrieval.
rows = [d for d in sample['declarations'] if d['kind'] == 'theorem' and d['source']['line'] is not None]
names = {d['name'] for d in rows}
labels = {d['name']: sorted(set(d['valueRefs']) & (names - {d['name']})) for d in rows}
queries = sorted((n for n in names if labels[n]), key=opaque)
cut = (len(queries) + 1) // 2
split = {n: ('development' if i < cut else 'heldout') for i, n in enumerate(queries)}
inputs = {'schemaVersion': 'closedmath.retrieval-inputs.v1', 'revision': sample['revision'], 'task': 'rank observed direct proof references within source-ranged theorems of this module; exclude query itself', 'candidateUniverse': [{'id': opaque(d['name']), 'statement': d['statement']} for d in sorted(rows, key=lambda x: opaque(x['name']))], 'queries': [{'id': opaque(n), 'split': split[n]} for n in queries], 'prohibitedFeatures': ['theorem names/IDs before hashing', 'proof bodies', 'typeRefs/valueRefs', 'source line or source order', 'graph neighbors', 'heldout labels for tuning']}
gold = {'schemaVersion': 'closedmath.retrieval-gold.v1', 'revision': sample['revision'], 'labelMeaning': 'observed direct constant occurrence in compiled proof Expr, target is a source-ranged theorem in same module', 'unobservedMeaning': 'unlabelled; not a true negative for relevance, applicability, implication or provability', 'splitUnit': 'query; development and heldout queries disjoint; target candidates shared', 'limitations': ['Small single-module sample, no generalization estimate.', 'Proof choices bias observed edges; generated auxiliaries and external targets are excluded from this retrieval universe.', 'The source corpus is public and the corpus JSON contains labels: use only retrieval-inputs.json as model input; heldout is a local protocol, not a secrecy guarantee.', 'Do not optimize hyperparameters on heldout; freeze them using development only.', 'Recall@k measures recovery of observed edges, not mathematical usefulness or negative precision.'], 'queries': [{'id': opaque(n), 'name': n, 'split': split[n], 'knownTargets': [{'id': opaque(t), 'name': t} for t in labels[n]]} for n in queries], 'recommendedMetrics': ['micro recall@5 over observed edges', 'fraction of queries with at least one observed target@5', 'per-query recall and candidate count', 'report development/heldout separately and wall time; compare fixed lexical baseline'], 'counts': {'candidates': len(rows), 'queries': len(queries), 'knownPairs': sum(map(len, labels.values())), 'developmentQueries': cut, 'heldoutQueries': len(queries)-cut, 'heldoutPairs': sum(len(labels[n]) for n in queries if split[n] == 'heldout')}}
write('retrieval-inputs.json', inputs)
write('retrieval-gold.json', gold)
by_name = {d['name']: d for d in sample['declarations']}
def observed(a, b, where):
    return b in (by_name[a]['typeRefs' if where == 'type' else 'valueRefs'] or [])
cases = [
 {'id':'positive-proof', 'subject':'Nat.unpair_add_le', 'target':'Nat.add_le_pair', 'relation':'proof_reference', 'expected':'accept', 'reason':'Target occurs directly in compiled body.'},
 {'id':'positive-statement', 'subject':'Nat.unpair_add_le', 'target':'Nat.unpair', 'relation':'statement_reference', 'expected':'accept', 'reason':'Target occurs directly in elaborated type.'},
 {'id':'separate-channels', 'subject':'Nat.unpair_add_le', 'target':'Nat.add_le_pair', 'relation':'statement_reference', 'expected':'reject_this_relation', 'reason':'Observed in valueRefs, absent from typeRefs.'},
 {'id':'reverse-not-observed', 'subject':'Nat.add_le_pair', 'target':'Nat.unpair_add_le', 'relation':'proof_reference', 'expected':'reject_this_relation', 'reason':'Reverse direct occurrence absent; no claim about logical relevance.'},
 {'id':'transitive-not-direct', 'subject':'Nat.left_le_pair', 'target':'Nat.unpair_lt', 'relation':'proof_reference', 'expected':'reject_this_relation', 'reason':'Two-hop route via Nat.unpair_left_le exists; target absent from direct body references.'},
 {'id':'similar-not-direct', 'subject':'Nat.pair_lt_pair_left', 'target':'Nat.pair_lt_pair_right', 'relation':'proof_reference', 'expected':'reject_this_relation', 'reason':'Similar monotonicity statements do not establish this direct proof edge.'},
 {'id':'import-not-declaration', 'subject': 'Mathlib.Data.Nat.Pairing', 'target':'Mathlib.Data.Nat.Sqrt', 'relation':'module_import', 'expected':'accept_as_module_metadata_only', 'reason':'Recorded direct module import does not certify every declaration uses every declaration of Sqrt.'},
 {'id':'implication-not-certified', 'subject':'Nat.unpair_add_le', 'target':'Nat.add_le_pair', 'relation':'logical_implication_certificate', 'expected':'insufficient_evidence', 'reason':'Reference occurrence is not a checked implication declaration.'},
 {'id':'necessity-not-certified', 'subject':'Nat.unpair_add_le', 'target':'Nat.add_le_pair', 'relation':'indispensable_dependency', 'expected':'insufficient_evidence', 'reason':'Alternate proofs may exist.'},
 {'id':'bridge-not-certified', 'subject':'Nat.pairEquiv', 'target':'another-library:natural-number-pairing', 'relation':'cross_library_equivalence', 'expected':'insufficient_evidence', 'reason':'Requires exact endpoints and checked translation/equivalence evidence; none supplied.'},
 {'id':'application-not-certified', 'subject':'Nat.pair_lt_pair_left', 'target':'question:unspecified', 'relation':'application_to_question', 'expected':'insufficient_evidence', 'reason':'Requires versioned question, explicit substitution, hypotheses and resulting checked conclusion.'},
 {'id':'human-citation-not-certified', 'subject':'Nat.pair', 'target':'paper:unspecified', 'relation':'human_citation', 'expected':'insufficient_evidence', 'reason':'No cited primary passage or bibliography endpoint has been supplied.'}
]
for c in cases:
 if c['relation'] in ['proof_reference', 'statement_reference']:
  found = observed(c['subject'], c['target'], 'type' if c['relation']=='statement_reference' else 'value')
  assert found == (c['expected'] == 'accept'), c
write('semantic-cases.json', {'cases': cases, 'negativeScope': 'Negative decisions concern the requested relation/evidence, not a proof of mathematical non-applicability.'})
print(json.dumps(gold['counts']))
