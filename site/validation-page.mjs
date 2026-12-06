import { VALIDATION_POLICIES } from '../shared/validation-policy.mjs';

// Shared by the public guide and the machine-readable policy in the built site.
export const validationGuide = {
  schemaVersion: 1,
  questions: [
    {id: 'publication', question: 'What was published?', evidence: 'An attributed, versioned submission with its files and target. People can read, reuse and challenge it as soon as it is published.'},
    {id: 'fidelity', question: 'Does the formal statement express the question?', evidence: 'Compare the hypotheses and conclusion of the source with this edition of the Lean statement. Record supporting evidence, reviews and objections against that edition.'},
    {id: 'formal_result', question: 'What did the proof establish?', evidence: 'The independent checker must confirm the proof or refutation of the specified canonical Lean statement under the pinned environment and allowed axioms.'},
    {id: 'application', question: 'Does this result settle another question?', evidence: 'Identify both versions, state the direction of the application and justify its hypotheses. A search match is a candidate until there is evidence for this application.'},
  ],
  roles: [
    {id: 'client', label: 'Author and agent', responsibility: 'Formalize the question, search, attempt proofs and run optional models with the operator’s resources. Submit files and reproducible evidence.'},
    {id: 'platform', label: 'Platform', responsibility: 'Authenticate authors, accept supported manifests, store receipts and index contributions in both directions.'},
    {id: 'checker', label: 'Independent checker', responsibility: 'Replay supported formal checks against a pinned target and return an authenticated verdict for that scope.'},
    {id: 'community', label: 'Community', responsibility: 'Review fidelity and novelty, publish objections and attach evidence to specific versions.'},
  ],
  contributionPolicies: VALIDATION_POLICIES,
};

export function validationPage(esc) {
  const axisLabels = {formal: 'Formal result', fidelity: 'Statement fidelity', novelty: 'Novelty', participation: 'Participation'};
  return `<div class="wrap page validation"><h1>Validation, with its limits visible</h1>
  <p class="lede">Each contribution has separate evidence for its formal result, statement fidelity, novelty and participation. Publishing a submission does not accept its claims or close a problem.</p>
  <section><h2>From question to formal result</h2><dl>
  ${validationGuide.questions.map(item => `<dt>${esc(item.question)}</dt><dd>${esc(item.evidence)}</dd>`).join('')}</dl>
  <p>If a translation adds an assumption, a valid proof can still answer the narrower question. The link to the original question remains open for inspection.</p></section>
  <section><h2>Where the work runs</h2><dl>
  ${validationGuide.roles.map(item => `<dt>${esc(item.label)}</dt><dd>${esc(item.responsibility)}</dd>`).join('')}</dl>
  <p><a href="../api/validation.json">Read the same policies as JSON</a></p></section>
  <section><h2>What the recorded states mean</h2><dl>
  <dt>Declared</dt><dd>Attributed to the submitter. No supported formal check has confirmed this claim.</dd>
  <dt>Awaiting Lean check (pending)</dt><dd>A proof or refutation is queued. An unavailable runner or unconfigured workflow leaves it pending. The checker requires a canonical statement when it runs.</dd>
  <dt>Formal result checked (checked)</dt><dd>A trusted CI receipt reports that the exact canonical statement, or its negation for a refutation, passed the checker. Compare its statement SHA-256 with the current statement. This does not certify fidelity or novelty.</dd>
  <dt>Lean check failed (failed)</dt><dd>The checker rejected the submission. Read the report and submit a corrected immutable record.</dd></dl>
  <p>The real checker supports <strong>proofs and refutations of published canonical Lean statements</strong>. It checks the goal, guard, permitted axioms and pinned dependencies in an isolated Linux environment. It does not certify arbitrary new questions, uploaded replacements for the canonical statement or unsupported contribution types.</p></section>
  <section><h2>Applications between questions and results</h2><p><strong>Suggested application</strong> covers index candidates and attributed client proposals. Shared terms, references, symbols or graph neighbors help retrieval; a score does not establish a mathematical relationship. Matching runs in both arrival orders without a hosted model. Client semantic searches or agents are optional and also produce suggestions.</p><p><strong>Checked application</strong> requires a trusted relation verifier to identify both exact endpoint versions, the relation and its certificate. The private callback contract exists, but an automated relation-certificate verifier is not connected in this local installation. No real application has been promoted by this integration. A checked proof on one node does not check its applications. A Lean dependency records use; it does not establish implication or equivalence.</p><p>The index is bounded retrieval over the indexed catalog and contributed results, not exhaustive mathematical inference. Open the evidence and versions for each connection.</p></section>
  <section><h2>Peer reviews and reputation</h2><p>Reviews are public attributed assessments. The shared policy evaluator can weigh independent, authenticated reviews by server-owned reputation, for an exact contribution revision and axis, while excluding authors, duplicates and unresolved challenges. <strong>Reputation governance, trusted reviewer records and acceptance thresholds are not connected in this local platform.</strong> No weighted acceptance, verified model run or public certificate is inferred from comments, votes or a self-reported score.</p></section>
  <nav aria-label="Contribution policies">${Object.values(VALIDATION_POLICIES).map(p=>`<a class="chip" href="#${p.kind}">${esc(p.label)}</a>`).join(' ')}</nav>
  ${Object.values(VALIDATION_POLICIES).map(p=>`<section id="${p.kind}"><h2>${esc(p.label)}</h2><h3>Required evidence</h3><ul>${p.requiredEvidence.map(e=>`<li>${esc(e)}</li>`).join('')}</ul><dl>${Object.entries(p.axes).map(([axis,a])=>`<dt>${axisLabels[axis]}${a.applicable?'':' · not applicable'}</dt><dd>${esc(a.requirement)} <span class="field-note">${esc(a.limitation)}</span>${axis==='formal'&&a.applicable?` <strong>Checker: ${a.checker==='available'?'supported for canonical statements':'not implemented for this class'}.</strong>`:''}</dd>`).join('')}</dl><p><a href="../contribute/?kind=${p.kind}">Prepare ${esc(p.label.toLowerCase())}</a> · Automatic public acceptance: not configured.</p></section>`).join('')}
  <p><a href="../knowledge/">Explore the graph</a> · <a href="../contribute/?view=recent">Inspect actual submissions and receipts</a> · <a href="../agents/">Run checks with your agent</a></p></div>`;
}
