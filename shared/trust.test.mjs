import assert from 'node:assert/strict';
import test from 'node:test';
import { describeEdition, describeTrust } from './trust.mjs';

test('compare the catalog edition only with the fingerprint on a successful checker receipt', () => {
  const digest = 'b'.repeat(64);
  const checked = {status: 'checked', message: 'All kernels verified refutation of A1.statement. Statement SHA-256 ' + digest + '.'};
  assert.match(describeEdition(checked, digest), /exact edition/);
  assert.match(describeEdition(checked, 'a'.repeat(64)), /different edition/);
  assert.match(describeEdition({...checked, status: 'pending'}, digest), /has not confirmed/);
  assert.match(describeEdition({status: 'checked'}, digest), /no statement fingerprint/);
});

const solution = { name: 'Solution.lean', content: 'import Problems.Example.Statement' };

function record(kind, status, files = [solution]) {
  return { manifest: { kind, files }, status };
}

test('checked distinguishes a proof of the formal statement from a proof of its negation', () => {
  const proof = describeTrust(record('proof', 'checked'));
  const refutation = describeTrust(record('refutation', 'checked'));

  assert.match(proof.proof, /CI verified a Lean proof of the canonical formal statement/);
  assert.match(refutation.proof, /CI verified.*negation of the canonical formal statement/);
  for (const card of [proof, refutation]) {
    assert.deepEqual(Object.keys(card).sort(), ['closed', 'fidelity', 'novelty', 'opinions', 'proof']);
    assert.match(card.fidelity, /source text awaits independent peer review/);
    assert.match(card.novelty, /not been independently assessed/);
    assert.match(card.opinions, /No independently verified LLM run/);
    assert.equal(card.closed, false);
  }
});

test('checked cannot promote a missing solution or a client-supplied statement', () => {
  for (const kind of ['proof', 'refutation']) {
    for (const files of [[], null, [solution, { name: 'Statement.lean', content: 'def statement := True' }]]) {
      const card = describeTrust(record(kind, 'checked', files));
      assert.match(card.proof, /lacks a confirmed check/);
      assert.equal(card.closed, false);
    }
  }
});

test('failed, pending and declared describe the submission at its actual stage', () => {
  for (const [kind, label] of [['proof', 'Proof'], ['refutation', 'Refutation'], ['partial', 'Partial result']]) {
    for (const [status, description] of [
      ['failed', 'failed formal verification'],
      ['pending', 'is pending formal verification'],
      ['declared', 'is declared by the submitter'],
    ]) {
      const card = describeTrust(record(kind, status));
      assert.equal(card.proof, `${label} ${description}.`);
      assert.equal(card.closed, false);
    }
  }
});

test('a checked flag on a partial result, review or unknown kind cannot certify a resolution', () => {
  for (const kind of ['partial', 'review', 'unknown']) {
    const card = describeTrust(record(kind, 'checked'));
    assert.match(card.proof, /no verified proof or refutation/);
    if (kind === 'partial') assert.match(card.proof, /Partial result/);
    assert.equal(card.closed, false);
  }
});

test('client claims about status, reviewers, novelty, model runs and closure confer no trust', () => {
  const claims = {
    status: 'checked', accepted: true, closed: true, fidelity: 'peer reviewed',
    novelty: 'confirmed', opinions: [{ model: 'client', verdict: 'faithful' }],
  };
  for (const kind of ['review', 'proof']) {
    const submission = record(kind, 'declared');
    const card = describeTrust({
      ...claims,
      ...submission,
      manifest: { ...submission.manifest, ...claims },
    });
    assert.deepEqual(card, describeTrust(submission));
    assert.match(card.proof, /declared/);
    assert.match(card.fidelity, /awaits independent peer review/);
    assert.equal(card.closed, false);
  }
});

test('missing or unrecognized platform status leaves verification unknown', () => {
  for (const input of [undefined, {}, record('proof', 'accepted'), record('refutation', undefined)]) {
    const card = describeTrust(input);
    assert.match(card.proof, /unknown verification status/);
    assert.equal(card.closed, false);
  }
});
