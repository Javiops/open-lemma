import Mathlib

/-!
# arXiv 2606.12880, problem 03

Kuo-Han Ku, *Monochromatic $k$ in a row*, Section 5, "Restatement of Conjecture
`conj:D(k,Z2)`".
-/

namespace Problems.A2606_12880_03

/-- **No set meets every line of the torus $(\mathbb Z/k\mathbb Z)^2$ exactly twice when
$3 \mid k$.** Original text: "For every $k\in 3\mathbb N$, there is no subset
$A\subseteq (\mathbb Z/k\mathbb Z)^2$ satisfying $|L\cap A|=2$ for every axis-parallel or diagonal
line $L$."

Modelling choices: $3\mathbb N = \{3, 6, 9, \dots\}$, so `k` is a natural number with `3 ≤ k` and
`3 ∣ k`. The board is `ZMod k × ZMod k`. Its lines, all taken with wrap-around, are the `4k` sets
`{p | p.1 = c}` (columns), `{p | p.2 = c}` (rows), `{p | p.1 - p.2 = c}` (diagonals) and
`{p | p.1 + p.2 = c}` (anti-diagonals), for `c : ZMod k`. -/
def statement : Prop :=
  ∀ k : ℕ, 3 ≤ k → 3 ∣ k →
    ¬ ∃ A : Finset (ZMod k × ZMod k), ∀ c : ZMod k,
      (A.filter (fun p => p.1 = c)).card = 2 ∧
      (A.filter (fun p => p.2 = c)).card = 2 ∧
      (A.filter (fun p => p.1 - p.2 = c)).card = 2 ∧
      (A.filter (fun p => p.1 + p.2 = c)).card = 2

end Problems.A2606_12880_03
