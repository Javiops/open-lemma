const claimLabels = new Map([
  ['proof', 'Proof'],
  ['refutation', 'Refutation'],
  ['partial', 'Partial result'],
]);

function describeProof(manifest, status) {
  const { kind, files } = manifest ?? {};
  const claim = claimLabels.get(kind) ?? 'Submission';

  switch (status) {
    case 'checked': {
      if (kind !== 'proof' && kind !== 'refutation') {
        return `${claim} has no verified proof or refutation of the canonical formal statement.`;
      }
      if (!Array.isArray(files) || !files.some(file => file?.name === 'Solution.lean')
          || files.some(file => /^statement\.lean$/i.test(file?.name))) {
        return `${claim} lacks a confirmed check against the canonical formal statement.`;
      }
      return kind === 'proof'
        ? 'CI verified a Lean proof of the canonical formal statement.'
        : 'CI verified a Lean proof of the negation of the canonical formal statement.';
    }
    case 'failed':
      return `${claim} failed formal verification.`;
    case 'pending':
      return `${claim} is pending formal verification.`;
    case 'declared':
      return `${claim} is declared by the submitter.`;
    default:
      return `${claim} has unknown verification status.`;
  }
}

// The platform assigns "checked" after CI verifies against the canonical statement.
export function describeEdition(record, catalogHash) {
  if (record?.status !== 'checked') return 'The formal checker has not confirmed this edition for this submission.';
  const digest = /\bStatement SHA-256 ([0-9a-f]{64})\./.exec(record.message || '')?.[1];
  if (!digest) return 'This checker receipt contains no statement fingerprint to compare.';
  return digest === catalogHash
    ? 'The formal checker verified this exact edition of Statement.lean.'
    : 'The formal checker verified a different edition. Its Statement.lean SHA-256 is ' + digest + '.';
}

export function describeTrust(record) {
  return {
    proof: describeProof(record?.manifest, record?.status),
    fidelity: 'Fidelity to the source text awaits independent peer review.',
    novelty: 'Novelty has not been independently assessed.',
    opinions: 'No independently verified LLM run is recorded.',
    closed: false,
  };
}
