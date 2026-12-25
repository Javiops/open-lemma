import Mathlib

namespace Problems.A2610_30975_01

/-- `π` contains the pattern `σ` (given in one-line notation): some subsequence of the word
`π 0, π 1, ...` is order isomorphic to `σ`. -/
def Contains {k n : ℕ} (σ : Fin k → ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ f : Fin k → Fin n, StrictMono f ∧ ∀ i j, σ i < σ j ↔ π (f i) < π (f j)

/-- The descent top set `{π_i : 1 ≤ i < n, π_i > π_{i+1}}` of a permutation of `[n]`, as a set of
values in `{1, ..., n}`. (Positions and values of `Fin n` start at `0`, hence the `+ 1`.) -/
def Destop {n : ℕ} (π : Equiv.Perm (Fin n)) : Set ℕ :=
  {x | ∃ (i : ℕ) (h : i + 1 < n), π ⟨i + 1, h⟩ < π ⟨i, by omega⟩ ∧ x = (π ⟨i, by omega⟩ : ℕ) + 1}

/-- Patterns `σ` and `τ` are Destop-Wilf-equivalent: for every `n` and every set `S` of values, the
number of `σ`-avoiding permutations of `[n]` with descent top set `S` equals the number of
`τ`-avoiding ones. -/
def DestopWilf {k : ℕ} (σ τ : Fin k → ℕ) : Prop :=
  ∀ (n : ℕ) (S : Set ℕ),
    Nat.card {π : Equiv.Perm (Fin n) // ¬ Contains σ π ∧ Destop π = S} =
    Nat.card {π : Equiv.Perm (Fin n) // ¬ Contains τ π ∧ Destop π = S}

/-- The two equivalences of Burstein's Conjecture 11 (arXiv:2306.08065; restated as Conjecture 1.1 of
arXiv:2610.30975) that remained open: the patterns 2314 and 3124 are Destop-Wilf-equivalent, and the
patterns 2431 and 3241 are Destop-Wilf-equivalent. -/
def statement : Prop :=
  DestopWilf ![2, 3, 1, 4] ![3, 1, 2, 4] ∧ DestopWilf ![2, 4, 3, 1] ![3, 2, 4, 1]

end Problems.A2610_30975_01
