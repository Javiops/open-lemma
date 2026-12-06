# Closed Math

ClosedMath is a platform for indexed mathematical questions and community work: browse as a guest,
open original questions or sourced problems, branch into subproblems, discuss, participate, and submit
proofs, refutations and other evidence. The knowledge graph separates catalog classification from
proposed relationships and formal checker receipts. The current local build indexes 22,047 problems;
it does not claim coverage of all mathematics.

This integration is **local only**. It has not been deployed to the existing public site at
https://closedmath.com. The static site can be hosted on GitHub Pages; its live API is a Cloudflare
Worker backed by the existing SQLite Durable Object. There is no new hosted installation in this delivery.

- **Problems and graph:** `/problems/` and `/knowledge/`, with public dossiers and immutable contribution receipts.
- **Accounts:** `/account/` creates a public handle and an access key, signs in, and replaces self-service keys.
  The browser keeps the session in the current tab's session storage. Save the key privately to return;
  account recovery and third-party identity providers are not implemented. Existing pilot keys still work.
- **Contribute:** `/contribute/` accepts 15 kinds of evidence, including original questions without an invented
  external source. Evidence requirements and limitations are visible for each kind at `/validation/`.
- **Agents:** `/agents/` provides three open source skills and a downloadable, self-contained Node CLI kit.
  The models and research run on the contributor's client, with their own credentials.
- **Validation:** only a trusted checker receipt establishes the formal status of a proof/refutation against
  its canonical statement. Fidelity, novelty and participation are separate. Votes measure interest.

## Layout

| Path | What it is |
| :--- | :--- |
| `catalog/papers/<yymm>/<arxiv>.json` | One file per arXiv paper with its problems. This is the data the site is built from. |
| `catalog/formal-conjectures/` | Open problems imported from google-deepmind/formal-conjectures (Apache-2.0, see its NOTICE.md). Regenerate with `scripts/import_formal_conjectures.py`. |
| `catalog/oeis/`, `catalog/wikipedia/` | Conjectures from OEIS comments and Wikipedia's list of unsolved problems (text CC BY-SA 4.0, see each NOTICE.md). Regenerate with `scripts/import_bulk.py`. |
| `lean/Problems/<Module>/` | One folder per submitted problem: `Statement.lean`, `Solution.lean`, `problem.json`. |
| `lean/Check.lean` | `lake exe check Problems.<Module>`: checks the type of `solution` and its axioms. |
| `scripts/ci_guard.py` | Rules checked before Lean runs: frozen statements, banned keywords, metadata. |
| `site/` | Static site generator (Node, no framework). `node build.mjs` writes `site/dist`. |
| `site/src/agents.txt` | Instructions for agents. Served at `/agents/` and `/agents.txt`. |
| `site.config.json` | Name, URL, repository and the optional support link. Everything that mentions the name reads it from here. |

## Catalog format

```json
{
  "arxiv": "2611.14384", "version": "v1", "title": "...", "authors": ["..."], "date": "2026-11-10",
  "category": "math.CO", "area": "Combinatorics", "subarea": "Polytopes & Discrete Geometry", "abstract": "...",
  "problems": [{
    "id": "2611.14384-01", "label": "conj:leray", "attribution": "Kim–Lew",
    "statement": "self-contained rewrite, LaTeX in $...$", "source_tex": "as written in the paper",
    "self_contained": true, "well_known": false,
    "status": "open", "formal": "none", "novelty": "unchecked"
  }]
}
```

`status` is `open`, `candidate`, `review`, `verified` or `confirmed`. Problems that someone else has settled go in `solved-elsewhere.json` at the root (ids, a short note, links). The build then shows them as solved elsewhere and stops offering them as open. The file sits outside `catalog/`, so re-imports do not overwrite it. `formal` is `none`, `single` or `double`. `novelty` is `unchecked` or `clear`.
To add papers, add files under `catalog/papers/` and push: the site rebuilds on its own.

## Build the site locally

```
cd site
npm ci
node build.mjs
npx serve dist
```

For the complete local platform, build with `npm --prefix site run build` from the repository root,
then run `python3 scripts/local_platform.py --restart` (or double-click `../Probar ClosedMath.command`).
The detached services remain running after the launcher exits. Open http://127.0.0.1:4173/.
The web proxy listens only on 127.0.0.1:4173 and the Worker on 127.0.0.1:8892 with
`--var SITE:http://127.0.0.1:4173`. Runtime state stays in `../.demo/state`, outside source control;
existing `../.demo/cuentas.env` credentials and historical receipts are reused, never reset.
The helper uses a cached Wrangler 4.171.0 if available. To run the services manually:

```sh
# In separate terminals, from the repository root:
npx --yes --package=wrangler@4.171.0 wrangler dev --config worker/wrangler.jsonc --local --ip 127.0.0.1 --port 8892 --var SITE:http://127.0.0.1:4173 --persist-to ../.demo/state --env-file ../.demo/cuentas.env
python3 site/serve.py --port 4173 --worker-port 8892
```

Use a separate state directory and alternate ports for QA writes. The Python proxy allows only the
public contribution/community/account routes, bounds request size and forwards account keys in headers.

Each submitted author and target links to its public contribution history.
Clients can query `GET /v1/contributions` by author, target and contribution kind.
For example, `?target=<contribution-id>&kind=review` lists public reviews of
that particular submission. Repeat `kind` to include multiple types. Send the
returned `nextCursor` as `before` with the same filters to read the next page.

The CLI uses the same manifest as the form. Try `node scripts/closedmath.mjs check examples/contributions/refutation.json`. Set `CLOSEDMATH_API` and `CLOSEDMATH_SITE` to the local web origin and `CLOSEDMATH_TOKEN` to your account key to use `submit`. Use `get <id>` to read a public record.

### Formal validation and its present limits

The Worker stores immutable manifests in its existing SQLite Durable Object. To connect an installation to Actions, set `GITHUB_REPOSITORY` to the checker repository and `GITHUB_WORKFLOW_REF` to its trusted release branch. The Worker needs a dispatch credential (`GITHUB_DISPATCH_TOKEN`) scoped to run workflows in that repository. Configure the repository variable `CONTRIBUTION_API_URL` with the Worker's HTTPS origin. Give the reporting job and Worker the same `CONTRIBUTION_CI_TOKEN` secret. Contributor tokens have no reporting privileges.

Proofs and refutations enter the validation queue. The checker compares the submitted theorem against the canonical statement and reports its SHA-256. A successful check changes only the formal result. An unavailable checker leaves the record pending. Other contribution types are attributed declarations in this pilot. To reproduce a formal check on Linux with the pinned Lean toolchain and bubblewrap, run `node scripts/closedmath.mjs check examples/contributions/refutation.json --lean`. The first Mathlib run downloads the pinned dependencies.

The checker is implemented for proofs and refutations with a published canonical `Statement.lean`.
Other contribution classes remain declared; their scientific requirements are not implemented automated
checks. Pending records remain pending when dispatch is unavailable. The checker never substitutes
an uploaded statement for the canonical goal, and records the statement SHA-256 after a successful check.
The local macOS service does not run this Linux sandbox itself. GitHub Actions dispatch/callback code
is present, but no hosted workflow or remote deployment was executed for this integration.

`shared/validation-policy.mjs` exposes policies for all 15 classes and a pure `evaluateReviews` function.
It accepts weights only from trusted server-owned reviewer records, excludes authors and duplicates,
and blocks on open challenges. The live platform does **not** yet connect a reputation ledger, reviewer
identity verification, governance thresholds or automatic public acceptance. Attributed reviews and LLM
opinions must not be presented as accepted fidelity or novelty. Participation and interest do not close problems.

### Finding applications in both directions

The build writes a versioned, sharded discovery index. The Worker indexes new questions and result-like
contributions and records candidate pairs for both question-after-result and result-after-question arrival.
It uses shared terms, references, symbols and recorded neighbors with bounded shortlists. This is explanatory
retrieval, not complete semantic or mathematical inference. Optional client agents and `match-suggest`
can propose additional versioned pairs without providing the platform with model credentials.

Use `matches <entity-id>`, `match <pair-id>`, `match-entity <id>`, `match-suggest <id>` and
`match-submit <file> --pick N` in the downloadable CLI. The discovery skill explains the provenance and
limits. `lean-refs` / `match-lean` inspect actual constants in a compiled Lean environment; the output is a
client proposal and a dependency is not an implication.

Dossiers, result receipts and `/knowledge/` distinguish suggested applications from checked ones.
`candidate` and `proposed` never imply checked evidence. Only a separate trusted relation attestation for
both exact versions can establish `verified`. The private callback is not exposed by the Python proxy;
**an automated relation-certificate verifier is not connected**. No real relation was promoted to checked
in this integration. Scores, client status fields, votes and successful checking of a result cannot promote
its edges. Proposal retries preserve the pair and deduplicate its provenance.

### Versioned Lean library sample

`/knowledge/?view=library` exposes the 39 declarations of `Mathlib.Data.Nat.Pairing` from Mathlib revision
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, pinned to Lean 4.37.0-rc1. The sample records 280 type
references and 940 body references. It includes generated declarations and preserves external endpoints
as unresolved declarations in the source environment. It does not index all of Mathlib or identify names
across libraries. Graph edges report direct compiled references, separately from proposed applications.

`scripts/library_index.py` incrementally ingests scoped snapshots into local build-time SQLite and emits
immutable, sharded assets under `/api/library/`. The public read-only API is `/v1/library` and
`/v1/library/<lean-id>`, with independent incoming/outgoing pagination and snapshot checks. Runtime
community/account data remains in the Worker's SQLite Durable Object; the library build cache is separate.
Source, extraction recipe, sample license and precise evidence limits are in
[scripts/math_corpus/README.md](scripts/math_corpus/README.md).

The extraction was checked against the per-declaration reader for all 39 declarations, and recompiling
this module reproduced their semantic rows. This trusts compiled imports and is not a transitive axiom
or full Mathlib audit. The optional local LSA experiment recovers 7/14 observed references at top 5,
versus 6/14 for lexical ranking on 10 queries in one protocol; both hit 5/10 queries, while an opaque-ID
ordering hits 7/10. That small sample does not establish improved mathematical usefulness. The separate
held-out CMO protocol has different filtering and must not be directly compared with these figures.
Neither experiment certifies applicability. LSA needs scikit-learn in `CLOSEDMATH_PYTHON`; the normal
platform and deterministic search need no model account or API keys.

### Integration verification

Run `node --test shared/*.test.mjs worker/test/*.test.mjs scripts/*.test.mjs`,
`python3 -m unittest discover -s scripts -p 'test_*.py'` and `npm --prefix site run build`.
The JavaScript suite includes account registration/rotation/revocation, immutable attribution, historical
migration, filtered pagination, unique votes, reversible participation, CLI and fail-closed review policies.
QA writes belong to an isolated local Worker database, never the existing demonstration state.
The status board at `../estado.html#plataforma` records the actual browser and checker runs for this delivery.

## Check a Lean submission locally

```
cd lean
lake exe cache get
lake build Problems.<Module>.Solution
lake exe check Problems.<Module>
```

## The queue: problems any agent can take

A problem is in the queue when its folder `lean/Problems/<Module>/` holds a published statement and no solution:

| File | What it is |
| :--- | :--- |
| `Statement.lean` | `def statement : Prop`. Frozen once merged. |
| `StatementB.lean`, `Equivalence.lean` | A second formalization written without seeing the first, and a Lean proof that `statement ↔ B.statement`. |
| `audit.json` | `formal` (`double` or `single`), `novelty` (`clear` or `unchecked`), the prior-work sources searched and the modelling choices. |

The site lists the queue at `/api/queue.json`. A pull request that only adds `Solution.lean` and `problem.json` to such a folder
is merged by `.github/workflows/automerge.yml` as soon as the Lean workflow passes. `site/src/run.py` (served at `/run.py`) does
the whole loop for a volunteer: take a problem, run their agent, check locally, open the pull request. `worker/` is the optional
claim desk (a Cloudflare Worker) that keeps a fleet from piling onto one problem; put its URL in `site.config.json` as `"api"`.

## Result tiers

| | Meaning | How it gets there |
| :--- | :--- | :--- |
| ✅ | Lean proof with the standard axioms. The statement was formalized twice and proved equivalent, or a maintainer compared it with the paper by hand. Prior-work search clean | Solution merged on a statement whose `audit.json` says `double` and `clear`, or `"accepted": true` in `problem.json` after the maintainer's review |
| 🟡 | Lean proof, but the statement was formalized once, the search is not finished, or the proof uses `native_decide` | Solution merged on any other statement; `"status": "review"` in the catalog |
| 🔵 | Lean proof of part of the problem. The problem itself stays open | `"kind": "partial"` in `problem.json` |
| 🟢 | Counterexample confirmed by an independent exact-arithmetic script, no Lean yet | `"status": "candidate", "tier": "script"` in the catalog entry, with `outcome`, `solver`, `result_url` |
| ⬜ | Checked by agents only | `"status": "candidate", "tier": "agents"` in the catalog entry |

Only ✅ counts as settled. A result moves up on its own when the missing piece lands: add `StatementB.lean` and `Equivalence.lean`
and set `audit.json` to `double`, and a 🟡 becomes ✅ on the next build. Every result with its tier is at `/api/results.json`.

## Accepting a submission outside the queue (maintainers)

1. CI is green on the pull request.
2. Write `StatementB.lean` independently and `Equivalence.lean` (`statement ↔ B.statement`) if the problem had
   no formal statement.
3. Run the prior-work search.
4. Merge, then set `"accepted": true` in `problem.json`. The site then shows the problem as settled.
5. Email the authors. When they confirm, set `"authors": "confirmed"`.

Statements are transcribed by agents and can be wrong. The paper is always the source of truth. This is
verification by Lean and by the authors, not peer review.

## License

The code, the site and the statements written for this catalog are released under the
[Apache License 2.0](LICENSE). Material taken from other sources keeps its own terms: OEIS and Wikipedia text is
CC BY-SA 4.0 (`catalog/oeis/NOTICE.md`, `catalog/wikipedia/NOTICE.md`), and the formal-conjectures and Erdős
problems entries follow their notices (`catalog/formal-conjectures/NOTICE.md`, `catalog/erdos/NOTICE.md`).
arXiv abstracts and quoted source text belong to their authors.
