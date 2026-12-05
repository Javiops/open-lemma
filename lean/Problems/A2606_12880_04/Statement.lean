import Mathlib

/-!
# arXiv 2606.12880, problem 04

Kuo-Han Ku, *Monochromatic $k$ in a row*, Section 5, Conjecture `conj:ult`.
-/

namespace Problems.A2606_12880_04

/-- **No set of at most $2k+2$ points meets every line of the torus $(\mathbb Z/k\mathbb Z)^2$
at least twice when $3 \mid k$.** Original text: "For every $k\in 3\mathbb N$, there is no subset
$A\subseteq (\mathbb Z/k\mathbb Z)^2$ with $|A|\leq 2k+2$ satisfying $|L\cap A|\geq 2$ for every
axis-parallel or diagonal line $L$."

Modelling choices: the board is `ZMod k × ZMod k`. Its lines, all taken with wrap-around, are
the `4k` sets `{p | p.1 = c}` (columns), `{p | p.2 = c}` (rows), `{p | p.1 - p.2 = c}`
(diagonals) and `{p | p.1 + p.2 = c}` (anti-diagonals), for `c : ZMod k`. Taken literally the
statement already fails at `k = 3` (the torus minus one point has `8 = 2k + 2` points and meets
every 3-point line at least twice), and the paper's discussion just before it concerns
`k ∈ 3ℕ \ {3}`. So `k` ranges over the multiples of `3` with `k ≥ 6`; this is the stronger reading
of the conjecture. -/
def statement : Prop :=
  ∀ k : ℕ, 6 ≤ k → 3 ∣ k →
    ¬ ∃ A : Finset (ZMod k × ZMod k), A.card ≤ 2 * k + 2 ∧ ∀ c : ZMod k,
      2 ≤ (A.filter (fun p => p.1 = c)).card ∧
      2 ≤ (A.filter (fun p => p.2 = c)).card ∧
      2 ≤ (A.filter (fun p => p.1 - p.2 = c)).card ∧
      2 ≤ (A.filter (fun p => p.1 + p.2 = c)).card

end Problems.A2606_12880_04
