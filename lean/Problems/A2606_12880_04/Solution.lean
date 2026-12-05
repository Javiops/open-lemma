import Mathlib
import Problems.A2606_12880_04.Statement

/-!
# Solution of arXiv 2606.12880, problem 04

**Disproved.** For `k = 6` the 14 = 2k + 2 points

  `(0,0) (0,5) (1,2) (1,5) (2,0) (2,4) (3,1) (3,3) (3,4) (4,0) (4,1) (5,2) (5,3) (5,4)`

meet every column, row, diagonal and anti-diagonal of `(ℤ/6ℤ)^2` at least twice (`solution`).
`counterexample_nine` and `counterexample_twelve` do the same for `k = 9` and `k = 12`.

The bound is sharp: `card_lower_bound` shows that for every `k` divisible by `3` a set meeting
every line at least twice has at least `2k + 2` points. So the conjecture holds with `2k + 1` in
place of `2k + 2` and fails as stated. The proof is Pólya's argument for the modular `n`-queens
problem: each family of parallel lines meets `A` in `2` points per line plus an excess of
`|A| - 2k ≤ 1`, and summing `(x + y)^2 + (x - y)^2 = 2x^2 + 2y^2`, `x + y` and `x - y` over `A`
forces `4 ∑_{c : ZMod k} c^2 = 0` in `ZMod k`, while this sum is `2k/3` there.

*Remark (not formalized here).* `2k + 2` is attained for every `k = 3m`, `m ≥ 2`, `m ≠ 8`, by
six length-`m` segments `{(x₀ + t, y₀ + 2t) : 0 ≤ t < m}` starting at `(-2, 1)`, `(0, 0)`,
`(m - 3, 2m + 1)`, `(m + 1, 2m)`, `(2m - 2, m + 1)`, `(2m, m)`, plus the points `(m, -1)` and
`(2m - 3, 0)`. The rows of the segments pair up into `[0, 2m)`, `[2m, 4m)` and `[m, 3m)`. Each
segment meets every anti-diagonal of one residue class mod `3` once, and the classes are
`2, 0, 1, 1, 2, 0`. Columns and diagonals are covered twice by the segments except at one column
and one diagonal each, which the two extra points fill. For `k = 24` (and every `k ≥ 9` divisible
by 3) the segments starting at `(-1, m - 3)`, `(0, 0)`, `(m - 2, -3)`, `(m - 1, 2m - 1)`,
`(2m - 1, m)`, `(2m - 1, 2m - 2)` with the points `(-1, 2m - 3)`, `(2m - 2, m - 2)` work. With
`card_lower_bound` this gives `D(k, (ℤ/kℤ)^2) = 1 - 2/k - 2/k^2` for every `k` divisible by `3`.
-/

namespace Problems.A2606_12880_04

open Finset

theorem solution : ¬ statement := by
  intro h
  refine h 6 le_rfl ⟨2, rfl⟩ ⟨{(0, 0), (0, 5), (1, 2), (1, 5), (2, 0), (2, 4), (3, 1), (3, 3),
    (3, 4), (4, 0), (4, 1), (5, 2), (5, 3), (5, 4)}, ?_⟩
  decide

/-- The conjecture also fails for `k = 9`: twenty points (`2k + 2 = 20`). -/
theorem counterexample_nine : ∃ A : Finset (ZMod 9 × ZMod 9), A.card ≤ 2 * 9 + 2 ∧
    ∀ c : ZMod 9,
      2 ≤ (A.filter (fun p => p.1 = c)).card ∧
      2 ≤ (A.filter (fun p => p.2 = c)).card ∧
      2 ≤ (A.filter (fun p => p.1 - p.2 = c)).card ∧
      2 ≤ (A.filter (fun p => p.1 + p.2 = c)).card :=
  ⟨{(0, 0), (0, 5), (0, 7), (1, 0), (1, 2), (2, 2), (2, 4), (3, 0), (3, 8), (4, 4), (4, 6),
    (5, 6), (5, 8), (6, 1), (6, 3), (6, 8), (7, 1), (7, 5), (8, 3), (8, 7)}, by decide⟩

/-- The conjecture also fails for `k = 12`: twenty-six points (`2k + 2 = 26`). -/
theorem counterexample_twelve : ∃ A : Finset (ZMod 12 × ZMod 12), A.card ≤ 2 * 12 + 2 ∧
    ∀ c : ZMod 12,
      2 ≤ (A.filter (fun p => p.1 = c)).card ∧
      2 ≤ (A.filter (fun p => p.2 = c)).card ∧
      2 ≤ (A.filter (fun p => p.1 - p.2 = c)).card ∧
      2 ≤ (A.filter (fun p => p.1 + p.2 = c)).card :=
  ⟨{(0, 0), (0, 5), (1, 2), (1, 7), (1, 9), (2, 4), (2, 11), (3, 1), (3, 6), (4, 3), (4, 11),
    (5, 0), (5, 8), (6, 5), (6, 10), (7, 0), (7, 7), (8, 2), (8, 4), (8, 9), (9, 6), (9, 11),
    (10, 1), (10, 8), (11, 3), (11, 10)}, by decide⟩

/-! ### The sharp lower bound `2k + 2 ≤ |A|` for every `k` divisible by `3` -/

/-- `6 ∑_{i < n} i^2 + 3 n^2 = 2 n^3 + n`. -/
private lemma six_mul_sum_sq (n : ℕ) :
    6 * ∑ i ∈ range n, i ^ 2 + 3 * n ^ 2 = 2 * n ^ 3 + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

/-- The sum of the squares of all elements of `ZMod k`, computed through `ℕ`. -/
private lemma sum_sq_zmod (k : ℕ) [NeZero k] :
    ∑ c : ZMod k, c ^ 2 = ((∑ i ∈ range k, i ^ 2 : ℕ) : ZMod k) := by
  push_cast
  symm
  refine Finset.sum_nbij' (fun i : ℕ => (i : ZMod k)) (fun c => c.val) ?_ ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro c _
    exact Finset.mem_range.2 (ZMod.val_lt c)
  · intro i hi
    exact ZMod.val_cast_of_lt (Finset.mem_range.1 hi)
  · intro c _
    exact ZMod.natCast_zmod_val c
  · intro _ _
    rfl

/-- For `k = 3m`, four times the sum of the squares of `ZMod k` is `2m`. -/
private lemma four_mul_sum_sq (m : ℕ) [NeZero (3 * m)] :
    4 * ∑ c : ZMod (3 * m), c ^ 2 = ((2 * m : ℕ) : ZMod (3 * m)) := by
  rw [sum_sq_zmod]
  have e : 4 * (∑ i ∈ range (3 * m), i ^ 2) + (3 * m) * (6 * m) =
      (3 * m) * (12 * m ^ 2) + 2 * m := by
    have := six_mul_sum_sq (3 * m)
    nlinarith [this]
  have h := congrArg (Nat.cast : ℕ → ZMod (3 * m)) e
  simp only [Nat.cast_add, Nat.cast_mul (3 * m), ZMod.natCast_self, zero_mul, add_zero,
    zero_add] at h
  rw [← h]
  push_cast
  ring

/-- The elements of `ZMod k` add up to an element of order at most `2`. -/
private lemma two_mul_sum_id (k : ℕ) [NeZero k] : 2 * ∑ c : ZMod k, c = 0 := by
  have h : ∑ c : ZMod k, c = ∑ c : ZMod k, -c :=
    (Fintype.sum_equiv (Equiv.neg (ZMod k)) _ _ (fun _ => rfl)).symm
  rw [Finset.sum_neg_distrib] at h
  linear_combination h

/-- A weight `e` of total mass at most `1` is concentrated at one point. -/
private lemma excess_sum {k : ℕ} [NeZero k] (e : ZMod k → ℕ) (he : ∑ c, e c ≤ 1) :
    ∃ c₀ : ZMod k, ∀ f : ZMod k → ZMod k,
      ∑ c, (e c : ZMod k) * f c = ((∑ c, e c : ℕ) : ZMod k) * f c₀ := by
  by_cases h : ∃ c₀, e c₀ ≠ 0
  · obtain ⟨c₀, hc₀⟩ := h
    have hrest : ∀ c, c ≠ c₀ → e c = 0 := by
      intro c hc
      by_contra hne
      have h2 : e c + e c₀ ≤ ∑ c, e c := by
        have := Finset.sum_le_sum_of_subset (f := e) (Finset.subset_univ {c, c₀})
        rwa [Finset.sum_pair hc] at this
      omega
    refine ⟨c₀, fun f => ?_⟩
    rw [Finset.sum_eq_single c₀ (fun c _ hc => by rw [hrest c hc]; simp) (by simp),
      Finset.sum_eq_single c₀ (fun c _ hc => hrest c hc) (by simp)]
  · push Not at h
    refine ⟨0, fun f => ?_⟩
    simp [h]

/-- If every line of a parallel family meets `A` at least twice and `|A| ≤ 2k + 1`, then summing
`f` of the line index over `A` gives twice the sum of `f`, plus `|A| - 2k` times one value of `f`
(the excess line). -/
private lemma sum_comp_excess {k : ℕ} [NeZero k] (A : Finset (ZMod k × ZMod k))
    (g : ZMod k × ZMod k → ZMod k) (hg : ∀ c, 2 ≤ (A.filter (fun p => g p = c)).card)
    (hA : A.card ≤ 2 * k + 1) :
    ∃ c₀ : ZMod k, ∀ f : ZMod k → ZMod k,
      ∑ p ∈ A, f (g p) = 2 * ∑ c : ZMod k, f c + ((A.card - 2 * k : ℕ) : ZMod k) * f c₀ := by
  have hcard : A.card = ∑ c, (A.filter (fun p => g p = c)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  set e : ZMod k → ℕ := fun c => (A.filter (fun p => g p = c)).card - 2 with he_def
  have hne : ∀ c, (A.filter (fun p => g p = c)).card = e c + 2 := fun c => by
    have := hg c
    simp only [he_def]
    omega
  have hsum : ∑ c, e c = A.card - 2 * k := by
    have : A.card = ∑ c, e c + 2 * k := by
      rw [hcard]
      simp_rw [hne]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul,
        mul_comm]
    omega
  obtain ⟨c₀, hc₀⟩ := excess_sum e (by omega)
  refine ⟨c₀, fun f => ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to' (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  simp_rw [Finset.sum_const, nsmul_eq_mul]
  rw [← hsum, ← hc₀ f, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [hne c]
  push_cast
  ring

/-- **The true part of the conjecture.** For every `k` divisible by `3`, a set meeting every
column, row, diagonal and anti-diagonal of `(ℤ/kℤ)^2` at least twice has at least `2k + 2`
points. With `solution`, the least size of such a set is exactly `2 · 6 + 2 = 14` for `k = 6`. -/
theorem card_lower_bound (k : ℕ) (hk : 3 ≤ k) (h3 : 3 ∣ k) (A : Finset (ZMod k × ZMod k))
    (hA : ∀ c : ZMod k,
      2 ≤ (A.filter (fun p => p.1 = c)).card ∧
      2 ≤ (A.filter (fun p => p.2 = c)).card ∧
      2 ≤ (A.filter (fun p => p.1 - p.2 = c)).card ∧
      2 ≤ (A.filter (fun p => p.1 + p.2 = c)).card) :
    2 * k + 2 ≤ A.card := by
  obtain ⟨m, rfl⟩ := h3
  have hm : 0 < m := by omega
  have : NeZero (3 * m) := ⟨by omega⟩
  by_contra hlt
  have hle : A.card ≤ 2 * (3 * m) + 1 := by omega
  obtain ⟨cC, hC⟩ := sum_comp_excess A (fun p => p.1) (fun c => (hA c).1) hle
  obtain ⟨cR, hR⟩ := sum_comp_excess A (fun p => p.2) (fun c => (hA c).2.1) hle
  obtain ⟨cD, hD⟩ := sum_comp_excess A (fun p => p.1 - p.2) (fun c => (hA c).2.2.1) hle
  obtain ⟨cN, hN⟩ := sum_comp_excess A (fun p => p.1 + p.2) (fun c => (hA c).2.2.2) hle
  set e : ZMod (3 * m) := ((A.card - 2 * (3 * m) : ℕ) : ZMod (3 * m)) with he
  have hee : e * e = e := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (by omega : A.card - 2 * (3 * m) ≤ 1) with h | h <;>
      simp [he, h]
  have hS : 2 * ∑ c : ZMod (3 * m), c = 0 := two_mul_sum_id _
  have hT : 4 * ∑ c : ZMod (3 * m), c ^ 2 = ((2 * m : ℕ) : ZMod (3 * m)) := four_mul_sum_sq m
  -- the two linear identities
  have lin1 : ∑ p ∈ A, (p.1 + p.2) = ∑ p ∈ A, p.1 + ∑ p ∈ A, p.2 := Finset.sum_add_distrib
  have lin2 : ∑ p ∈ A, (p.1 - p.2) = ∑ p ∈ A, p.1 - ∑ p ∈ A, p.2 := Finset.sum_sub_distrib _ _
  rw [hN (fun c => c), hC (fun c => c), hR (fun c => c)] at lin1
  rw [hD (fun c => c), hC (fun c => c), hR (fun c => c)] at lin2
  -- Pólya's quadratic identity
  have quad : ∑ p ∈ A, ((p.1 + p.2) ^ 2 + (p.1 - p.2) ^ 2) =
      ∑ p ∈ A, (2 * p.1 ^ 2 + 2 * p.2 ^ 2) :=
    Finset.sum_congr rfl (fun p _ => by ring)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at quad
  rw [hN (fun c => c ^ 2), hD (fun c => c ^ 2), hC (fun c => c ^ 2), hR (fun c => c ^ 2)] at quad
  have l1 : e * cN = e * cC + e * cR := by linear_combination lin1 + hS
  have l2 : e * cD = e * cC - e * cR := by linear_combination lin2 - hS
  have q : 4 * ∑ c : ZMod (3 * m), c ^ 2 = e * cN ^ 2 + e * cD ^ 2 - 2 * e * cC ^ 2 - 2 * e * cR ^ 2 := by
    linear_combination -quad
  have h4 : 4 * ∑ c : ZMod (3 * m), c ^ 2 = 0 := by
    linear_combination q - (cN ^ 2 + cD ^ 2 - (cC + cR) ^ 2 - (cC - cR) ^ 2) * hee
      + (e * cN + e * cC + e * cR) * l1 + (e * cD + e * cC - e * cR) * l2
  rw [hT, ZMod.natCast_eq_zero_iff] at h4
  have := Nat.le_of_dvd (by omega) h4
  omega

end Problems.A2606_12880_04
