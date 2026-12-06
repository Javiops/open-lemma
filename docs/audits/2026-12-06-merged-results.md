# Audit of the results merged on 6 December 2026

## Correction of 6 December 2026, 22:00 UTC

The first version of this report missed prior work on two results. The table below is corrected.
What changed after the report was written:

- **2606.12880-03 (Ku, Conjecture 5.3) is prior work.** Issue 6 of this repository, opened on 3 December,
  already pointed to H. Pettersen (rec.puzzles, 2002) and to a Lean proof by mucoucah. The audit did not read
  the repository's own issues. The result is now listed as solved elsewhere.
- **2606.12880-04 (Ku, Conjecture 5.4) is prior work.** The manuscript of D. Mariscal Fernández
  (Zenodo, 30 November 2026) was downloaded and read: Proposition 11 gives a 14-point set for k = 6.
  Pull request 4 (AtTheGallows, 3 December) also precedes the merged pull request 23 (5 December).
  The result is now listed as solved elsewhere. The merged file still adds the sharp lower bound 2k+2.
- **Double formalization: done for all six.** For each problem a second agent wrote the statement again
  from the paper, and a third proved `statement ↔ B.statement` in Lean with the standard axioms only.
  For 2606.12880-02 the proof needs no extra hypothesis: the existence of the limit is proved too.
  These files are not in the repository yet.
- **Cause.** The continuous integration of this repository runs no prior-work search, and this audit
  queried indexes but not the issues of this repository. Both gaps are open tasks.
- The same manuscript cites 22 OEIS sequences that the catalogue lists as open. They are not matched yet.

Scope: the six problem folders added to `main` by pull requests 8, 9, 22, 23 and 24.
Audited at commit `334f3c2`. Method: the pipeline of the `conjeturas` repository
(`AGENTS.md` and `docs/fuentes-antecedentes.md`): rebuild in a clean environment, statement
audit against the paper, prior-work search. The double formalization is not done yet.

## Summary

| Problem | Kind | Lean rebuild | Statement | Prior work | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| 2605.20831-01 (Willemson, Conjecture 1) | proved | builds, standard axioms | faithful, second formalization proved equivalent | none found | Keep. The only new full result. The manual sources are not consulted yet |
| 2606.12880-03 (Ku, Conjecture 5.3) | proved | builds, standard axioms | faithful | **prior work: Pettersen 2002; Lean by mucoucah** | Not new. Listed as solved elsewhere |
| 2606.12880-04 (Ku, Conjecture 5.4) | disproved | builds, standard axioms | faithful, stronger reading (k ≥ 6) | **prior work: Mariscal Fernández, 30 November; pull request 4, 3 December** | Not new. Listed as solved elsewhere |
| 2611.31067-01 (ternary Legendre pair, ℓ = 35) | partial | builds, standard axioms | faithful | **already done by others on 25 November** | Not new. Credit the earlier work |
| 2611.02760-03 (F-irregular oriented graphs) | partial | builds, standard axioms | faithful | none found for the full conjecture | Keep as partial |
| 2606.12880-02 (Ku, Conjecture 5.2) | partial | builds, standard axioms (354 s) | depends on Proposition 2.8 of the paper | none found | Keep as partial |

## 1. Lean rebuild

Clean clone, Lean `v4.37.0-rc1`, Mathlib from `lake exe cache get`. For each module:
`lake build Problems.<Module>.Solution` and `lake exe check Problems.<Module>`.
All six report `OK` with axioms `propext`, `Quot.sound`, `Classical.choice`.

Two results were also checked outside Lean with exact integer arithmetic:

- 2606.12880-04: the 14-point set of pull request 4 on the 6 × 6 torus meets all 24 lines at least twice.
- 2611.31067-01: for the pair `A35`, `B35`, the exponent counts give `PAF(A,s) + PAF(B,s) = -2` for every `s = 1..34`.

The proof of 2606.12880-03 was re-derived by hand: summing `(x+y)^2 + (x-y)^2 = 2x^2 + 2y^2`
over `A` gives `4·Σc² = 0` in `Z/k`, and for `k = 3m` this sum is `2m`, which is not zero.

## 2. Statement audit

- **2605.20831-01.** The paper says the only vertices at distance 3 from the origin are (1,0), (2,0), (2,1)
  and their symmetric counterparts. The statement lists the 16 images and asks that every other non-zero
  vector is a Pythagorean vector or a sum of two. This matches. The catalog text says "12 points" and then
  lists 16: the catalog count is wrong, the Lean statement is right.
- **2606.12880-03.** Matches Conjecture 5.3 word for word (`ZMod k`, `3 ≤ k`, `3 ∣ k`, exactly 2 on every line).
  The paper states that 5.3 is equivalent to Conjecture 5.1 on the plane. That equivalence is the paper's
  claim and was not formalized here.
- **2606.12880-04.** The paper says "for every k ∈ 3N". Taken literally it fails at k = 3. The merged statement
  restricts to `6 ≤ k`, which is the stronger reading, and the witness is at k = 6. Pull request 4 used the
  literal reading (`0 < k`) with the same kind of witness. Both readings are refuted.
- **2611.31067-01.** The statement is the full conjecture. The solution proves only the case ℓ = 35.
- **2611.02760-03.** Counts labelled copies, which differ from subgraph counts by the factor `|Aut(F)|`, so
  irregularity is the same. "Infinitely many" is written as unbounded order. Weak connectivity is the cut condition.
- **2606.12880-02.** The plane density is replaced by finite squares, using Proposition 2.8 of the paper.
  This reading was not checked independently.

## 3. Prior work

Sources queried on 6 December 2026: DataCite, Semantic Scholar (citations), OpenAlex (citations and text),
arXiv (authors and text), and full-text search in `the-omega-institute/trureturing`,
`PrincipiaMathOrg/math-solutions` and `1337isnot1337/solved-conjectures`.

### 2611.31067-01: prior resolutions found

| Server date | Who | What | Link |
| :--- | :--- | :--- | :--- |
| 2026-11-25 09:31 UTC | E.-J. Moreno-Mejía, H. Jiménez-Hernández | Pairs of lengths 35, 41 and 44 | https://doi.org/10.5281/zenodo.24526883 |
| 2026-11-25 12:02 UTC | Qianghao Wu | A pair of length 35 with a Lean 4 certificate, invariant under `j ↦ 6j (mod 35)` | https://doi.org/10.5281/zenodo.24531165 |
| 2026-11-27 | Michael Hamor | Length 38 | https://doi.org/10.5281/zenodo.24601263 |
| 2026-11-28 | Mike Cannon | Lengths 35, 38, 41 and 44, with a priority correction that also names an Omega Institute witness of 26 November | https://doi.org/10.5281/zenodo.24630538 |

The commit of pull request 22 is dated 4 December. The length-35 case was settled nine days earlier, with the same
symmetry. Existence is now known for every admissible length up to 44.

### 2606.12880 (Ku)

- `trureturing` refutes **Conjecture 5.6** of the same paper (`KuNearLineRefutation.lean`). That is a different
  conjecture. Nothing there on 5.2, 5.3 or 5.4.
- Lead not resolved: D. Mariscal Fernández, "Counterexamples to Selected Publicly Stated Mathematical
  Conjectures", Zenodo, 30 November 2026, https://doi.org/10.5281/zenodo.24672602. OpenAlex returns it for
  the title of Ku's paper. The record page does not list the conjectures and the manuscript could not be
  downloaded. Someone must read it before 2606.12880-04 is called new.
- Internal priority for 5.4: the commit of pull request 4 is dated 3 December and that of pull request 23 is dated
  5 December. Pull request 23 was merged. Confirm with the creation dates of the pull requests.
- 5.3: the proof is Pólya's 1918 argument for toroidal queens with two points per line. No earlier statement of
  this exact case was found.

### 2605.20831-01 (Willemson)

No citation and no later paper in any source. The author's publication list shows only the preprint.
The paper says that leading AI models made no progress on the conjecture.

### 2611.02760-03 (Dovzhenok, Lukashenko, Filiuta)

One citing paper (arXiv:2612.05704, totally colored irregular graphs), on another question.
No resolution of the oriented conjecture found.

### Not consulted

Left to Solve (API and `lefttosolve2/open-math-agents`), Palomar, hexagonmath.org, Lee Marshall's
`ai-math-results`, Google Scholar, MathDB. GitHub issue and pull-request search needs a logged-in `gh`.

## 4. What is missing for ✅

1. `StatementB.lean` written by an agent that has not seen `Statement.lean`, and `Equivalence.lean`.
   The person who did this audit read every statement, so they cannot write the second formalization.
2. The manual prior-work sources above.
3. `audit.json`. It is frozen once merged (`ci_guard.py`), so it should be added only when steps 1 and 2 are final.
4. Email to the authors.

## 5. Actions

1. **2611.31067-01:** change the summary in `problem.json` to say that the case was settled on 25 November by
   Moreno-Mejía and Jiménez-Hernández and by Wu, and that this entry is an independent Lean check. Do not announce it as a result.
2. **2606.12880-04:** read the Mariscal Fernández manuscript. Decide how to credit pull request 4.
3. **2605.20831-01:** run the double formalization first. It is the only complete, apparently new result.
4. Fix the "12 points" count in the catalog entry of 2605.20831-01.
