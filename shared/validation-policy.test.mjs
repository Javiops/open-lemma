import assert from 'node:assert/strict';
import test from 'node:test';
import { CONTRIBUTION_KINDS } from './contributions.mjs';
import {
  VALIDATION_AXES, VALIDATION_POLICIES, REVIEW_VERDICTS,
  getValidationPolicy, evaluateReviews,
} from './validation-policy.mjs';

const request = { target: 'submission-1', revision: 'sha256:edition-1', axis: 'fidelity' };

function review(id, reviewerId, verdict = 'approve', extra = {}) {
  return {
    id, reviewerId, target: request.target, revision: request.revision,
    decision: { axis: request.axis, verdict },
    rationale: 'Compared the quantifiers and hypotheses with the quoted source.',
    provenanceVerified: true,
    ...extra,
  };
}

function state() {
  return {
    subject: {
      id: request.target, revision: request.revision, kind: 'proof',
      authorIds: ['author'], identityVerified: true, provenanceVerified: true,
    },
    reviewers: [
      { id: 'alice', reputation: 8, identityVerified: true },
      { id: 'bob', reputation: 4, identityVerified: true },
      { id: 'author', reputation: 1000, identityVerified: true },
    ],
    reviews: [review('r1', 'alice'), review('r2', 'bob')],
    challenges: [],
    policy: {
      id: 'proof-fidelity-v1', kind: 'proof', axis: 'fidelity',
      minReviewers: 2, minDecisionWeight: 10, minDecisionShare: 0.75,
    },
  };
}

function deepFreeze(value) {
  if (value && typeof value === 'object') {
    Object.values(value).forEach(deepFreeze);
    Object.freeze(value);
  }
  return value;
}

test('all 15 existing types expose usable requirements on four separate axes', () => {
  assert.equal(CONTRIBUTION_KINDS.length, 15);
  assert.deepEqual(Object.keys(VALIDATION_POLICIES), CONTRIBUTION_KINDS);
  for (const kind of CONTRIBUTION_KINDS) {
    const policy = getValidationPolicy(kind);
    assert.equal(policy.kind, kind);
    assert.ok(policy.label.length);
    assert.ok(policy.requiredEvidence.length);
    assert.deepEqual(Object.keys(policy.axes), VALIDATION_AXES);
    for (const axis of VALIDATION_AXES) {
      assert.equal(typeof policy.axes[axis].applicable, 'boolean');
      assert.ok(policy.axes[axis].requirement.length, `${kind}.${axis}`);
      assert.ok(policy.axes[axis].limitation.length, `${kind}.${axis}`);
    }
    assert.equal(policy.publicAcceptance.automatic, false);
    assert.equal(policy.publicAcceptance.policy, 'not_configured');
    assert.equal(policy.axes.participation.applicable, true);
    assert.ok(Object.isFrozen(policy));
    assert.ok(Object.isFrozen(policy.axes));
    assert.ok(Object.isFrozen(policy.requiredEvidence));
    assert.throws(() => { policy.axes.fidelity.requirement = 'accepted'; }, TypeError);
  }
  assert.equal(getValidationPolicy('unknown'), null);
  assert.equal(getValidationPolicy('__proto__'), null);
  assert.equal(getValidationPolicy('constructor'), null);
  assert.equal(getValidationPolicy(), null);
  assert.equal(getValidationPolicy(null), null);
  assert.equal(getValidationPolicy(['proof']), null);
});

test('the display contract accurately limits available automation and scientific claims', () => {
  const formalKinds = ['formalization', 'equivalence', 'proof', 'refutation', 'partial', 'lemma', 'edge', 'definition'];
  for (const kind of CONTRIBUTION_KINDS) {
    const formal = getValidationPolicy(kind).axes.formal;
    assert.equal(formal.applicable, formalKinds.includes(kind), kind);
    assert.equal(formal.checker, ['proof', 'refutation'].includes(kind) ? 'available' :
      formalKinds.includes(kind) ? 'not_implemented' : 'not_applicable', kind);
  }
  assert.match(getValidationPolicy('proof').axes.formal.requirement, /exact canonical statement/);
  assert.match(getValidationPolicy('refutation').axes.formal.requirement, /negation/);
  assert.match(getValidationPolicy('partial').axes.formal.requirement, /restricted theorem/);
  assert.match(getValidationPolicy('equivalence').axes.fidelity.requirement, /same mistranslation/);
  assert.match(getValidationPolicy('definition').axes.formal.requirement, /does not establish intended meaning/);
  assert.match(getValidationPolicy('problem').requiredEvidence.join(' '), /original authorship/);
  for (const kind of ['comment', 'vote']) {
    assert.equal(getValidationPolicy(kind).axes.fidelity.applicable, false);
    assert.equal(getValidationPolicy(kind).axes.novelty.applicable, false);
    assert.deepEqual(getValidationPolicy(kind).reviewAxes, []);
  }
});

test('configured independent reviews approve only the requested peer assessment', () => {
  const result = evaluateReviews(request, state());
  assert.equal(result.status, 'approved');
  assert.equal(result.approved, true);
  assert.equal(result.axis, 'fidelity');
  assert.equal(result.policyId, 'proof-fidelity-v1');
  assert.equal(result.publicAcceptance, 'not_evaluated');
  assert.deepEqual(result.reasons, []);
  assert.deepEqual(result.totals, { reviewers: 2, weight: 12, approve: 12, request_changes: 0, reject: 0 });
  assert.equal(result.excluded.length, 0);
  assert.equal(result.counted.length, 2);
  assert.equal(Object.hasOwn(result, 'closed'), false);
  assert.equal(Object.hasOwn(result, 'formalVerified'), false);
});

test('every configured reviewable type can be assessed without creating public acceptance', () => {
  for (const kind of CONTRIBUTION_KINDS) {
    for (const axis of getValidationPolicy(kind).reviewAxes) {
      const server = state();
      server.subject.kind = kind;
      server.policy.kind = kind;
      server.policy.axis = axis;
      server.reviews.forEach(row => { row.decision.axis = axis; });
      const result = evaluateReviews({ ...request, axis }, server);
      assert.equal(result.status, 'approved', `${kind}.${axis}`);
      assert.equal(result.publicAcceptance, 'not_evaluated');
    }
  }
});

test('no policy, missing server state or missing verified subject cannot invent approval', () => {
  assert.equal(evaluateReviews().approved, false);
  assert.equal(evaluateReviews(request).approved, false);
  assert.equal(evaluateReviews(request, null).approved, false);
  for (const policy of [undefined, null]) {
    const result = evaluateReviews(request, { ...state(), policy });
    assert.equal(result.status, 'unconfigured');
    assert.deepEqual(result.reasons, ['review_policy_not_configured']);
    assert.equal(result.approved, false);
  }
  for (const patch of [
    { identityVerified: false }, { provenanceVerified: false },
    { identityVerified: 'true' }, { provenanceVerified: undefined },
    { authorIds: [] }, { authorIds: [''] }, { authorIds: null },
  ]) {
    const server = state();
    Object.assign(server.subject, patch);
    assert.deepEqual(evaluateReviews(request, server).reasons, ['unverified_subject']);
  }
});

test('formal checking and participation cannot be approved by a reputation vote', () => {
  for (const axis of ['formal', 'participation', 'all', '', undefined]) {
    const result = evaluateReviews({ ...request, axis }, state());
    assert.equal(result.approved, false);
    assert.deepEqual(result.reasons, ['invalid_review_scope']);
  }
  for (const kind of ['comment', 'vote', 'review', 'challenge']) {
    const server = state();
    server.subject.kind = kind;
    const result = evaluateReviews({ ...request, axis: 'novelty' }, server);
    assert.equal(result.status, 'not_applicable');
  }
});

test('kind, exact subject revision and policy scope must match', () => {
  for (const patch of [{ id: 'another' }, { revision: 'old-edition' }, { kind: 'unknown' }]) {
    const server = state();
    Object.assign(server.subject, patch);
    assert.equal(evaluateReviews(request, server).status, 'blocked');
  }
  for (const scope of [null, {}, { ...request, target: '' }, { ...request, revision: 1 }]) {
    assert.equal(evaluateReviews(scope, state()).status, 'blocked');
  }
  for (const patch of [
    { id: '' }, { kind: 'lemma' }, { axis: 'novelty' },
    { minReviewers: 0 }, { minReviewers: 1.5 }, { minReviewers: '2' },
    { minDecisionWeight: 0 }, { minDecisionWeight: -1 }, { minDecisionWeight: Infinity },
    { minDecisionWeight: NaN }, { minDecisionWeight: '10' },
    { minDecisionShare: 0.5 }, { minDecisionShare: 0 }, { minDecisionShare: 1.01 },
    { minDecisionShare: NaN }, { minDecisionShare: '0.75' },
  ]) {
    const server = state();
    Object.assign(server.policy, patch);
    assert.deepEqual(evaluateReviews(request, server).reasons, ['invalid_review_policy'], JSON.stringify(patch));
  }
});

test('only structured decisions with rationale count; free text and trust labels are not parsed', () => {
  assert.deepEqual(REVIEW_VERDICTS, ['approve', 'request_changes', 'reject', 'abstain']);
  for (const patch of [
    { decision: undefined, title: 'Fidelity · approve', summary: 'Approved' },
    { decision: 'approve' }, { decision: { axis: 'fidelity', verdict: 'accepted' } },
    { decision: { axis: 'novelty', verdict: 'approve' } },
    { decision: { axis: 'formal', verdict: 'approve' } },
    { rationale: '' }, { rationale: '   ' }, { rationale: null },
    { provenanceVerified: false }, { provenanceVerified: 'true' },
  ]) {
    const server = state();
    Object.assign(server.reviews[0], patch);
    const result = evaluateReviews(request, server);
    assert.equal(result.approved, false, JSON.stringify(patch));
    assert.equal(result.counted.length, 1);
    assert.equal(result.excluded.length, 1);
  }
});

test('weight comes exclusively from verified server reputation, never from review or request fields', () => {
  const server = state();
  server.reviewers[0].reputation = 1;
  Object.assign(server.reviews[0], { weight: 100000, reputation: 100000, identityVerified: true });
  const result = evaluateReviews({ ...request, weight: 100000, policy: state().policy, approved: true }, server);
  assert.equal(result.totals.approve, 5);
  assert.equal(result.status, 'pending');
  assert.deepEqual(result.reasons, ['decision_threshold_not_met']);
  // Client-supplied reviews and policy are ignored, including when server state is absent.
  assert.equal(evaluateReviews({ ...request, ...state() }).approved, false);
  for (const reputation of [undefined, 0, -1, NaN, Infinity, '100', null]) {
    const weak = state();
    weak.reviewers[0].reputation = reputation;
    const assessed = evaluateReviews(request, weak);
    assert.equal(assessed.approved, false);
    assert.equal(assessed.excluded[0].reason, 'no_reputation_weight');
  }
  for (const identityVerified of [false, undefined, 'true']) {
    const unknown = state();
    unknown.reviewers[0].identityVerified = identityVerified;
    assert.equal(evaluateReviews(request, unknown).excluded[0].reason, 'unverified_reviewer');
  }
});

test('the author and every coauthor are recused regardless of reputation', () => {
  const server = state();
  server.subject.authorIds.push('alice');
  server.reviews.push(review('r3', 'author'));
  const result = evaluateReviews(request, server);
  assert.equal(result.approved, false);
  assert.equal(result.totals.weight, 4);
  assert.deepEqual(result.excluded.map(row => row.reason), ['author_recused', 'author_recused']);
});

test('a reviewer counts once: duplicate or conflicting active reviews exclude that reviewer', () => {
  for (const verdict of ['approve', 'reject', 'abstain']) {
    const server = state();
    server.reviews.push(review('r3', 'alice', verdict));
    const result = evaluateReviews(request, server);
    assert.equal(result.approved, false);
    assert.equal(result.totals.weight, 4);
    assert.equal(result.totals.reviewers, 1);
    assert.deepEqual(result.excluded.map(row => row.reason), ['duplicate_reviewer', 'duplicate_reviewer']);
    server.reviews.reverse();
    assert.deepEqual(evaluateReviews(request, server), result);
  }
});

test('duplicate receipt IDs or ambiguous account identities cannot multiply weight', () => {
  const duplicate = state();
  duplicate.reviews[1].id = duplicate.reviews[0].id;
  assert.equal(evaluateReviews(request, duplicate).counted.length, 0);
  assert.ok(evaluateReviews(request, duplicate).excluded.every(row => row.reason === 'duplicate_review_id'));
  const duplicateResult = evaluateReviews(request, duplicate);
  duplicate.reviews.reverse();
  assert.deepEqual(evaluateReviews(request, duplicate), duplicateResult);
  const ambiguous = state();
  ambiguous.reviewers.push({ id: 'alice', reputation: 10000, identityVerified: true });
  const result = evaluateReviews(request, ambiguous);
  assert.equal(result.approved, false);
  assert.equal(result.totals.weight, 4);
  assert.equal(result.excluded[0].reason, 'unverified_reviewer');
});

test('reviews of other targets, revisions or axes do not count or replace the current review', () => {
  const server = state();
  server.reviews.push(
    review('r3', 'alice', 'reject', { target: 'another' }),
    review('r4', 'alice', 'reject', { revision: 'old' }),
    review('r5', 'alice', 'reject', { decision: { axis: 'novelty', verdict: 'reject' } }),
  );
  const result = evaluateReviews(request, server);
  assert.equal(result.status, 'approved');
  assert.equal(result.totals.weight, 12);
  assert.equal(result.counted.length, 2);
  assert.equal(result.excluded.length, 3);
});

test('weighted verdicts, including rejection and changes requested, obey configured quorum and thresholds', () => {
  for (const [verdict, expected] of [['approve', 'approved'], ['reject', 'rejected'], ['request_changes', 'changes_requested']]) {
    const server = state();
    server.reviews.forEach(row => { row.decision.verdict = verdict; });
    assert.equal(evaluateReviews(request, server).status, expected);
  }
  const divided = state();
  divided.reviews[1].decision.verdict = 'reject';
  divided.policy.minDecisionWeight = 8;
  divided.policy.minDecisionShare = 2 / 3;
  assert.equal(evaluateReviews(request, divided).status, 'approved');
  divided.policy.minDecisionShare = 0.75;
  assert.equal(evaluateReviews(request, divided).status, 'pending');
  divided.reviewers[0].reputation = 2;
  divided.policy.minDecisionWeight = 4;
  divided.policy.minDecisionShare = 2 / 3;
  assert.equal(evaluateReviews(request, divided).status, 'rejected');
  divided.reviews[1].decision.verdict = 'request_changes';
  assert.equal(evaluateReviews(request, divided).status, 'changes_requested');
  const single = state();
  single.reviews.pop();
  single.reviewers[0].reputation = 100000;
  assert.equal(evaluateReviews(request, single).status, 'pending');
  assert.deepEqual(evaluateReviews(request, single).reasons, ['reviewer_quorum_not_met']);
});

test('abstention adds no weight or deciding reviewer to the quorum', () => {
  const server = state();
  server.reviews[1].decision.verdict = 'abstain';
  const result = evaluateReviews(request, server);
  assert.equal(result.approved, false);
  assert.equal(result.totals.weight, 8);
  assert.equal(result.totals.reviewers, 1);
  assert.equal(result.excluded[0].reason, 'abstention');
});

function challenge(extra = {}) {
  return { id: 'c1', target: request.target, revision: request.revision, axis: 'fidelity', status: 'open', provenanceVerified: true, ...extra };
}

test('open challenges block approval and cannot be bypassed by submitting a new revision', () => {
  for (const extra of [{}, { axis: 'all' }, { revision: 'older-edition' }]) {
    const server = state();
    server.challenges = [challenge(extra)];
    const result = evaluateReviews(request, server);
    assert.equal(result.status, 'blocked');
    assert.equal(result.approved, false);
    assert.deepEqual(result.reasons, ['open_challenges']);
    assert.deepEqual(result.openChallenges, ['c1']);
    assert.equal(result.totals.approve, 12);
  }
});

test('resolved, dismissed, unrelated and other-axis challenges do not block this assessment', () => {
  for (const extra of [{ status: 'resolved' }, { status: 'dismissed' }, { target: 'another' }, { axis: 'novelty' }]) {
    const server = state();
    server.challenges = [challenge(extra)];
    assert.equal(evaluateReviews(request, server).status, 'approved', JSON.stringify(extra));
  }
});

test('missing, unverified or malformed challenge snapshots fail closed', () => {
  for (const challenges of [
    undefined, null, {}, [null], [challenge({ status: 'unknown' })],
    [challenge({ provenanceVerified: false })], [challenge({ axis: 'unknown' })],
    [challenge({ revision: '' })], [challenge({ id: '' })],
  ]) {
    const result = evaluateReviews(request, { ...state(), challenges });
    assert.equal(result.approved, false);
    assert.deepEqual(result.reasons, ['challenge_state_unknown']);
  }
});

test('missing review snapshots, malformed entries and numerical overflow never approve', () => {
  for (const patch of [{ reviews: undefined }, { reviewers: undefined }, { reviews: {} }, { reviewers: {} }]) {
    assert.deepEqual(evaluateReviews(request, { ...state(), ...patch }).reasons, ['review_state_unknown']);
  }
  const malformed = state();
  malformed.reviews = [null, {}, review('r3', 'unknown'), review('r4', 'alice', 'approve', { id: '' })];
  assert.equal(evaluateReviews(request, malformed).approved, false);
  assert.equal(evaluateReviews(request, malformed).excluded.length, 4);
  const overflow = state();
  overflow.reviewers[0].reputation = Number.MAX_VALUE;
  overflow.reviewers[1].reputation = Number.MAX_VALUE;
  const overflowResult = evaluateReviews(request, overflow);
  assert.deepEqual(overflowResult.reasons, ['weight_overflow']);
  assert.ok(Number.isFinite(overflowResult.totals.weight));
  assert.deepEqual(JSON.parse(JSON.stringify(overflowResult)), overflowResult);
});

test('evaluation is deterministic and pure; returned audit data does not alias server records', () => {
  const server = deepFreeze(state());
  const frozenRequest = deepFreeze({ ...request });
  const before = JSON.stringify(server);
  const first = evaluateReviews(frozenRequest, server);
  assert.deepEqual(evaluateReviews(frozenRequest, server), first);
  assert.equal(JSON.stringify(server), before);
  first.counted[0].weight = 12345;
  first.totals.weight = 12345;
  assert.equal(evaluateReviews(frozenRequest, server).totals.weight, 12);
  const invalid = state();
  invalid.reviews = [{ id: { client: 'object' }, reviewerId: { client: 'object' } }];
  const excluded = evaluateReviews(request, invalid).excluded[0];
  assert.equal(excluded.id, null);
  assert.equal(excluded.reviewerId, null);
});
