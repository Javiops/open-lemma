import { CONTRIBUTION_KINDS } from './contributions.mjs';

/**
 * Shared display contract, not evidence that a check has run. The same policies
 * can be rendered by the browser and consumed by the Worker or CLI. Requirements
 * beyond validateManifest are scientific requirements, not additional wire fields.
 */
export const VALIDATION_AXES = Object.freeze(['formal', 'fidelity', 'novelty', 'participation']);
export const REVIEW_VERDICTS = Object.freeze(['approve', 'request_changes', 'reject', 'abstain']);
const REVIEW_AXES = ['fidelity', 'novelty'];

function freeze(value) {
  if (value && typeof value === 'object') {
    Object.values(value).forEach(freeze);
    Object.freeze(value);
  }
  return value;
}

const specifications = {
  problem: {
    label: 'Problem',
    evidence: ['Source URL and exact quotation for sourced questions, or explicitly declared original authorship', 'Informal statement and scope'],
    fidelity: 'For sourced questions, compare the statement, hypotheses and scope with the source. For original questions, review the stated meaning and scope without inventing a source.',
    novelty: 'Check whether the question is already resolved or duplicates an existing problem.',
  },
  prior_work: {
    label: 'Prior work',
    evidence: ['Target problem', 'Source URL and exact quotation', 'Explanation of how the cited result applies'],
    fidelity: 'Check that the citation supports the claimed relationship to the target.',
    novelty: 'Assess attribution and whether the target was already resolved; a citation is not a new proof.',
  },
  attempt: {
    label: 'Attempt',
    evidence: ['Target problem', 'Method, inputs, environment and reproducible outcome'],
    fidelity: 'Review the method and claimed scope, including limitations and failed approaches.',
    novelty: 'Check for an existing equivalent attempt before claiming a new approach.',
  },
  formalization: {
    label: 'Formalization',
    evidence: ['Target problem', 'Source URL and exact quotation', 'Statement.lean'],
    formal: 'Compile the statement with pinned Lean and Mathlib and apply the CI guard; compilation does not prove it.',
    fidelity: 'Compare the formal statement with the source, including quantifiers, hypotheses and degenerate cases.',
    novelty: 'Check attribution and duplicate formalizations; formalizing a statement does not make the mathematics new.',
  },
  equivalence: {
    label: 'Equivalence',
    evidence: ['Target problem', 'Equivalence.lean', 'Exact identities and revisions of both statements'],
    formal: 'Check a Lean proof of equivalence between the two identified statements.',
    fidelity: 'Review correspondence to the source separately: two equivalent statements can share the same mistranslation.',
    novelty: 'Check whether this equivalence is already recorded.',
  },
  proof: {
    label: 'Proof',
    evidence: ['Target problem', 'Solution.lean', 'Canonical statement fingerprint in the CI receipt'],
    formal: 'CI must prove the exact canonical statement, with the guard and allowed axioms, against pinned dependencies.',
    fidelity: 'Review the canonical statement against the source; a Lean proof certifies only that formal statement.',
    novelty: 'Review prior work and attribution before claiming a new resolution.',
  },
  refutation: {
    label: 'Refutation',
    evidence: ['Target problem', 'Solution.lean', 'Canonical statement fingerprint in the CI receipt'],
    formal: 'CI must prove the negation of the exact canonical statement, with the guard and allowed axioms.',
    fidelity: 'Check that the negated formal statement matches the source; exact computation alone is separate evidence.',
    novelty: 'Review prior counterexamples and attribution before claiming a new refutation.',
  },
  partial: {
    label: 'Partial result',
    evidence: ['Target problem', 'Lean source', 'Exact restricted statement and its relation to the target'],
    formal: 'Check the restricted theorem and its formal relationship to the target; do not infer a full resolution.',
    fidelity: 'Review which hypotheses, cases or conclusions differ from the original question.',
    novelty: 'Assess prior work for the restricted result, separately from the full problem.',
  },
  lemma: {
    label: 'Lemma',
    evidence: ['Target problem', 'Lean source', 'Statement and dependencies'],
    formal: 'Check the lemma under the declared hypotheses and allowed axioms with pinned dependencies.',
    fidelity: 'Review the intended meaning and any claimed application to the target.',
    novelty: 'Check Mathlib and prior work for existing versions and attribution.',
  },
  edge: {
    label: 'Graph relation',
    evidence: ['Target problem', 'Lean source', 'Relation kind, direction and exact endpoint revisions'],
    formal: 'Check the theorem establishing the claimed implication, equivalence, reduction or dependency.',
    fidelity: 'Review the meaning, direction and scope of the relationship; a submitted link is not a checked edge.',
    novelty: 'Check for an existing equivalent relationship.',
  },
  definition: {
    label: 'Definition',
    evidence: ['Target problem', 'Lean source', 'Meaning, domain and dependencies'],
    formal: 'Check that the definition elaborates under the guard; elaboration does not establish intended meaning.',
    fidelity: 'Review the intended concept and boundary cases; custom definitions add review surface.',
    novelty: 'Check existing definitions and attribution before introducing a duplicate.',
  },
  review: {
    label: 'Peer review',
    evidence: ['Target contribution and exact revision', 'Explicit axis and structured verdict', 'Reasoning', 'Verified independent reviewer'],
    fidelity: 'Review reasoning and evidence on the selected axis; never infer a verdict from a title or free text.',
    novelty: null,
  },
  challenge: {
    label: 'Challenge',
    evidence: ['Target contribution and revision', 'Affected axis', 'Discrepancy and reproducible evidence'],
    fidelity: 'Review the discrepancy independently; an open challenge blocks approval on its affected axis.',
    novelty: null,
  },
  comment: {
    label: 'Comment',
    evidence: ['Target contribution', 'Comment text'],
    fidelity: null,
    novelty: null,
  },
  vote: {
    label: 'Interest vote',
    evidence: ['Target contribution', 'Authenticated voter'],
    fidelity: null,
    novelty: null,
  },
};

export const VALIDATION_POLICIES = freeze(Object.fromEntries(CONTRIBUTION_KINDS.map(kind => {
  const spec = specifications[kind];
  return [kind, {
    kind,
    label: spec.label,
    requiredEvidence: spec.evidence,
    axes: {
      formal: {
        applicable: Boolean(spec.formal),
        checker: spec.formal ? (['proof', 'refutation'].includes(kind) ? 'available' : 'not_implemented') : 'not_applicable',
        requirement: spec.formal ?? 'This contribution does not certify a formal theorem.',
        limitation: 'Only a trusted checker receipt for the exact artifact and statement revision establishes a formal check. Peer votes and model opinions do not.',
      },
      fidelity: {
        applicable: Boolean(spec.fidelity),
        requirement: spec.fidelity ?? 'Participation supplies no evidence of fidelity.',
        limitation: 'Source correspondence requires separate evidence and independent review. An LLM verdict or round trip is an opinion, not proof of fidelity.',
      },
      novelty: {
        applicable: Boolean(spec.novelty),
        requirement: spec.novelty ?? 'This contribution does not establish novelty.',
        limitation: 'A prior-work search and peer assessment have limited coverage; absence of a match is not proof of novelty.',
      },
      participation: {
        applicable: true,
        requirement: 'Record authenticated authorship, provenance and contribution credit separately from scientific validation.',
        limitation: 'Activity, votes, reputation and model use do not establish mathematical truth or close a problem.',
      },
    },
    reviewAxes: REVIEW_AXES.filter(axis => Boolean(spec[axis])),
    publicAcceptance: {
      automatic: false,
      policy: 'not_configured',
      requirement: 'A display policy is not a configured acceptance threshold. Publication and problem closure require a separate explicit platform decision.',
    },
  }];
})));

/** Unknown kinds fail closed instead of borrowing another type's policy. */
export function getValidationPolicy(kind) {
  return typeof kind === 'string' && Object.hasOwn(VALIDATION_POLICIES, kind) ? VALIDATION_POLICIES[kind] : null;
}

const object = value => value !== null && typeof value === 'object' && !Array.isArray(value);
const text = value => typeof value === 'string' && value.length > 0 && value === value.trim();
const positive = value => typeof value === 'number' && Number.isFinite(value) && value > 0;

/**
 * Pure, synchronous reputation assessment of ONE axis and ONE immutable revision.
 *
 * evaluateReviews({ target, revision, axis }, server)
 *
 * `server` MUST be assembled by the server from authenticated, canonical records,
 * never taken from an HTTP body or merged with client fields. This function does
 * not authenticate users or verify signatures. All IDs are canonical account IDs.
 *
 * server = {
 *   subject: { id, revision, kind, authorIds: [...],
 *              identityVerified: true, provenanceVerified: true },
 *   reviewers: [{ id, reputation: 12, identityVerified: true }],
 *   reviews: [{ id, target, revision, reviewerId,
 *               decision: { axis: 'fidelity', verdict: 'approve' },
 *               rationale: '...', provenanceVerified: true }],
 *   challenges: [{ id, target, revision, axis: 'fidelity' | 'novelty' | 'all',
 *                  status: 'open' | 'resolved' | 'dismissed', provenanceVerified: true }],
 *   policy: { id, kind, axis, minReviewers: 2, minDecisionWeight: 10,
 *             minDecisionShare: 0.75 }
 * }
 *
 * Only server.reviewers supplies weight. Extra review/request fields (weight,
 * reputation, accepted, title, summary, etc.) have no effect. Structured verdicts
 * are mandatory. Abstentions and zero reputation carry no deciding weight.
 * A reviewer may count once per target/revision/axis. Conflicting active records
 * exclude that reviewer entirely; the server must supersede old reviews explicitly.
 * Duplicate review/account IDs are also excluded, independently of array order.
 *
 * `challenges` must be a complete authoritative snapshot, even when empty. Open
 * challenges persist across subject revisions until explicitly resolved/dismissed;
 * an unknown challenge state blocks evaluation. Axis 'all' blocks both review axes.
 *
 * minReviewers counts all positive-weight, non-abstaining independent reviewers.
 * minDecisionWeight and minDecisionShare apply symmetrically to each verdict;
 * share is the verdict's weight / all deciding weight and must be in (0.5, 1].
 * Approval means peer assessment only: it never certifies Lean, novelty as fact,
 * public acceptance, or problem closure. No default thresholds exist.
 *
 * Returns { status, approved, publicAcceptance: 'not_evaluated', policyId,
 *   reasons, totals, counted, excluded, openChallenges, target, revision, axis }.
 * status: approved | changes_requested | rejected | pending | blocked |
 *         unconfigured | not_applicable. Reasons are stable machine-readable codes.
 */
export function evaluateReviews(request = {}, server = {}) {
  const result = {
    target: text(request?.target) ? request.target : null,
    revision: text(request?.revision) ? request.revision : null,
    axis: REVIEW_AXES.includes(request?.axis) ? request.axis : null,
    status: 'blocked',
    approved: false,
    publicAcceptance: 'not_evaluated',
    policyId: null,
    reasons: [],
    totals: { reviewers: 0, weight: 0, approve: 0, request_changes: 0, reject: 0 },
    counted: [],
    excluded: [],
    openChallenges: [],
  };
  const stop = (status, reason) => {
    result.status = status;
    result.reasons.push(reason);
    return result;
  };
  if (!object(request) || !text(request.target) || !text(request.revision) || !REVIEW_AXES.includes(request.axis)) {
    return stop('blocked', 'invalid_review_scope');
  }
  if (!object(server)) return stop('blocked', 'missing_server_state');
  const subject = server.subject;
  if (!object(subject) || subject.id !== request.target || subject.revision !== request.revision) {
    return stop('blocked', 'subject_revision_mismatch');
  }
  const displayPolicy = getValidationPolicy(subject.kind);
  if (!displayPolicy) return stop('blocked', 'unknown_contribution_kind');
  if (!displayPolicy.reviewAxes.includes(request.axis)) return stop('not_applicable', 'axis_not_applicable');
  if (subject.identityVerified !== true || subject.provenanceVerified !== true ||
      !Array.isArray(subject.authorIds) || !subject.authorIds.length || !subject.authorIds.every(text)) {
    return stop('blocked', 'unverified_subject');
  }
  const policy = server.policy;
  if (policy === undefined || policy === null) return stop('unconfigured', 'review_policy_not_configured');
  if (!object(policy) || !text(policy.id) || policy.kind !== subject.kind || policy.axis !== request.axis ||
      !Number.isSafeInteger(policy.minReviewers) || policy.minReviewers < 1 ||
      !positive(policy.minDecisionWeight) || !positive(policy.minDecisionShare) ||
      policy.minDecisionShare <= 0.5 || policy.minDecisionShare > 1) {
    return stop('blocked', 'invalid_review_policy');
  }
  result.policyId = policy.id;
  if (!Array.isArray(server.challenges) || server.challenges.some(challenge =>
    !object(challenge) || !text(challenge.id) || !text(challenge.target) || !text(challenge.revision) ||
    ![...REVIEW_AXES, 'all'].includes(challenge.axis) ||
    !['open', 'resolved', 'dismissed'].includes(challenge.status) || challenge.provenanceVerified !== true)) {
    return stop('blocked', 'challenge_state_unknown');
  }
  result.openChallenges = [...new Set(server.challenges.filter(challenge =>
    challenge.target === request.target && challenge.status === 'open' &&
    [request.axis, 'all'].includes(challenge.axis)).map(challenge => challenge.id))].sort();
  if (!Array.isArray(server.reviews) || !Array.isArray(server.reviewers)) {
    return stop('blocked', 'review_state_unknown');
  }

  const frequencies = (rows, key) => {
    const counts = new Map();
    for (const row of rows) {
      if (text(row?.[key])) counts.set(row[key], (counts.get(row[key]) ?? 0) + 1);
    }
    return counts;
  };
  const accountCounts = frequencies(server.reviewers, 'id');
  const identities = new Map(server.reviewers.filter(row => object(row) && accountCounts.get(row.id) === 1).map(row => [row.id, row]));
  const reviewCounts = frequencies(server.reviews, 'id');
  const scoped = server.reviews.filter(row => row?.target === request.target && row?.revision === request.revision && row?.decision?.axis === request.axis);
  const reviewerCounts = frequencies(scoped, 'reviewerId');
  const authors = new Set(subject.authorIds);
  // Code-unit ordering is locale independent; the secondary key also orders
  // corrupt duplicate IDs consistently. Never sort or modify caller arrays.
  const compareText = (a, b) => a < b ? -1 : a > b ? 1 : 0;
  const auditId = value => text(value) ? value : '';
  const ordered = [...server.reviews].sort((a, b) =>
    compareText(auditId(a?.id), auditId(b?.id)) || compareText(auditId(a?.reviewerId), auditId(b?.reviewerId)));
  for (const review of ordered) {
    let reason;
    const identity = identities.get(review?.reviewerId);
    if (!object(review) || !text(review.id) || !text(review.reviewerId)) reason = 'invalid_review';
    else if (review.target !== request.target || review.revision !== request.revision) reason = 'different_subject_revision';
    else if (!object(review.decision) || review.decision.axis !== request.axis || !REVIEW_VERDICTS.includes(review.decision.verdict) || !text(review.rationale)) reason = 'invalid_structured_decision';
    else if (review.provenanceVerified !== true) reason = 'unverified_review_provenance';
    else if (authors.has(review.reviewerId)) reason = 'author_recused';
    else if (reviewCounts.get(review.id) !== 1) reason = 'duplicate_review_id';
    else if (reviewerCounts.get(review.reviewerId) !== 1) reason = 'duplicate_reviewer';
    else if (!identity || identity.identityVerified !== true) reason = 'unverified_reviewer';
    else if (!positive(identity.reputation)) reason = 'no_reputation_weight';
    else if (review.decision.verdict === 'abstain') reason = 'abstention';
    if (reason) {
      result.excluded.push({ id: auditId(review?.id) || null, reviewerId: auditId(review?.reviewerId) || null, reason });
      continue;
    }
    const { verdict } = review.decision;
    const weight = identity.reputation;
    if (!Number.isFinite(result.totals.weight + weight)) return stop('blocked', 'weight_overflow');
    result.counted.push({ id: review.id, reviewerId: review.reviewerId, verdict, weight });
    result.totals.reviewers++;
    result.totals.weight += weight;
    result.totals[verdict] += weight;
  }
  if (result.openChallenges.length) return stop('blocked', 'open_challenges');
  if (result.totals.reviewers < policy.minReviewers) return stop('pending', 'reviewer_quorum_not_met');
  for (const [verdict, status] of [['approve', 'approved'], ['request_changes', 'changes_requested'], ['reject', 'rejected']]) {
    if (result.totals[verdict] >= policy.minDecisionWeight &&
        result.totals[verdict] / result.totals.weight >= policy.minDecisionShare) {
      result.status = status;
      result.approved = status === 'approved';
      return result;
    }
  }
  return stop('pending', 'decision_threshold_not_met');
}
