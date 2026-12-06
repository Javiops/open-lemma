---
name: closedmath-discover-links
description: Find possible applications between ClosedMath questions and results, inspect their explanations and versioned endpoints, rank new pairs locally, and submit an attributed suggestion or a direct Lean declaration reference.
---

# Discover mathematical connections

Use Node.js 22+ in the extracted ClosedMath agent kit or checkout. Set `CLOSEDMATH_SITE` and `CLOSEDMATH_API` from the instance's agents page. The following commands need no model or external key. Run them with the operator's selected problem or result ID as `$ENTITY`.

## Read or propose a connection

1. Read the endpoint using `node scripts/closedmath.mjs match-entity "$ENTITY"`. The descriptor identifies a question or result, its source, signals and its immutable version at the time of this read.
2. Run `node scripts/closedmath.mjs matches "$ENTITY"` for known links or omit the ID for the global feed. Use `node scripts/closedmath.mjs match "$PAIR"` to inspect a pair's direction, reasons, status and provenance. Preserve these distinctions when describing the evidence.
3. Compute a new shortlist with `node scripts/closedmath.mjs match-suggest "$ENTITY" --limit 5 > shortlist.json`. The client reads opposite-role descriptors, ranks shared terms by corpus frequency, and reports matching references, symbols and neighbors. The output includes coverage. If a community cursor remains, use a larger `--pages` budget. An empty shortlist means this retrieval found insufficient overlap. A question retrieves results; starting with a result retrieves questions. In both cases the proposed application runs from result to question.
4. Examine the actual statements, scopes, hypotheses and citations for a selected pair. The candidate's score orders this run. An overlap proposes where to look. A user-supplied model may review these candidates in its own local environment. Its opinion should carry an explicit client method and rationale.
5. For an authorized publication, set the instance account key in `CLOSEDMATH_TOKEN`. Run `node scripts/closedmath.mjs match-submit shortlist.json --pick 1` for the first candidate. The selected proposal contains both IDs and exact versions, method and reason. To publish an independent review, save the selected `proposal` object, set `method` to an attributed identifier such as `manual.review.v1`, write the mathematical rationale in `reason`, and submit that object. The service authenticates the author. Read back the returned pair ID. If an endpoint changed, retrieve it again and reassess the evidence before reissuing a proposal.

## Search by mathematical content

Use `node scripts/closedmath.mjs search "torus packing" --role result` for free text. Use repeated `--symbol`, `--hypothesis` or `--neighbor` flags for explicit clues, for example `search "prime" --hypothesis "prime modulus" --symbol "∣"`. The lexical method uses shared occurrences, explicit neighbors and phrases introduced by words such as “assuming.” A match on a condition does not establish that the full assumptions hold. Free-text searches return candidates. Choose a real, versioned endpoint with `match-entity` before proposing a connection. Run `node scripts/closedmath.mjs library --limit 5` to discover indexed Lean declarations. Use `library "$ID"` for a declaration's actual incoming/outgoing references.

Optional local LSA embeds the corpus via TF-IDF and truncated SVD with up to 32 dimensions. Install scikit-learn in a Python environment you control, point `CLOSEDMATH_PYTHON` to that environment's Python, then pass `--rank lsa` to `search` or `match-suggest`. Both fitting and cosine scoring run on the client. The response records the corpus fingerprint, seed, dimension and library version. Its scores may vary with the role, corpus and version. The default `--rank overlap` only requires Node.js.

## Inspect Lean evidence locally

From a trusted built Lean project, put its toolchain on PATH and its compiled modules on LEAN_PATH (or run with `lake env node /path/to/scripts/closedmath.mjs ...`). The extractor targets the repository's pinned Lean 4 toolchain.

```sh
node scripts/closedmath.mjs lean-refs "$MODULE" "$DECL"
node scripts/closedmath.mjs match-lean "$QUESTION" "$RESULT" --subject result \
  --module "$MODULE" --declaration "$DECL" --reference "$OTHER_DECL" > reference.json
```

The second command requires an exact constant occurrence in the type or available body of the first declaration. Set `--subject question` when the inspected declaration belongs to the question instead. The report lists fully qualified names, toolchain and hashes of the subject module's local compiled artifacts. A null body means Lean did not supply a value. Direct syntactic occurrence in elaborated expressions supports the reported reference; the operator supplies the mapping between those declarations and platform entities. Mathematical applicability, equivalence and server verification each require additional evidence. Once the operator approves, publish with `node scripts/closedmath.mjs match-submit reference.json`.

## Reproduce the retrieval evaluation in a full checkout

```sh
lean --run scripts/MatchingBenchmark.lean Init.Data.Nat.Basic > nat-types.json
node scripts/evaluate_matching.mjs nat-types.json
node scripts/evaluate_matching.mjs scripts/math_corpus/fixtures/mathlib-sample.json
```

Run with the repository's Lean version and the same Python environment as local LSA. The evaluation hides proof bodies and scored theorem identifiers; only type constants and available grouped binder domains enter ranking. It reports hit@5, recall of observed direct body references and wall-clock time. Other mathematically useful connections remain unlabelled.
