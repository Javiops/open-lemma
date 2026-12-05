import Mathlib
import Problems.A2606_12880_03.Statement

/-!
# Solution of arXiv 2606.12880, problem 03

The proof is Pólya's argument for the modular `n`-queens problem (1918), run with two points on
every line instead of one. For `p = (x, y)` one has, in any commutative ring,

  `(x + y)^2 + (x - y)^2 = 2 x^2 + 2 y^2`.

Sum this over `A`. If every line of a family meets `A` exactly twice, then the sum over `A` of
`c^2`, where `c` is the line of `p` in that family, is `2 T` with `T = ∑_{c : ZMod k} c^2`.
So `2T + 2T = 2 (2T) + 2 (2T)` in `ZMod k`, that is `4 T = 0`. But for `k = 3m`,
`4 T = 2m` in `ZMod (3m)`, which is not zero.
-/

namespace Problems.A2606_12880_03

open Finset

/-- If every fibre of `g` in `A` has exactly two points, then summing `f ∘ g` over `A` gives twice
the sum of `f`. -/
private lemma sum_comp_eq_two_mul {k : ℕ} (A : Finset (ZMod k × ZMod k)) [Fintype (ZMod k)]
    (g : ZMod k × ZMod k → ZMod k) (hg : ∀ c, (A.filter (fun p => g p = c)).card = 2)
    (f : ZMod k → ZMod k) :
    ∑ p ∈ A, f (g p) = 2 * ∑ c : ZMod k, f c := by
  rw [← Finset.sum_fiberwise_of_maps_to' (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.sum_const, hg c, two_nsmul, two_mul]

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
  have e : 4 * (∑ i ∈ range (3 * m), i ^ 2) + (3 * m) * (6 * m) = (3 * m) * (12 * m ^ 2) + 2 * m := by
    have := six_mul_sum_sq (3 * m)
    nlinarith [this]
  have h := congrArg (Nat.cast : ℕ → ZMod (3 * m)) e
  simp only [Nat.cast_add, Nat.cast_mul (3 * m), ZMod.natCast_self, zero_mul, add_zero,
    zero_add] at h
  rw [← h]
  push_cast
  ring

theorem solution : statement := by
  rintro k hk ⟨m, rfl⟩ ⟨A, hA⟩
  have hm : 0 < m := by omega
  have : NeZero (3 * m) := ⟨by omega⟩
  have hC := sum_comp_eq_two_mul A (fun p => p.1) (fun c => (hA c).1) (fun c => c ^ 2)
  have hR := sum_comp_eq_two_mul A (fun p => p.2) (fun c => (hA c).2.1) (fun c => c ^ 2)
  have hD := sum_comp_eq_two_mul A (fun p => p.1 - p.2) (fun c => (hA c).2.2.1) (fun c => c ^ 2)
  have hN := sum_comp_eq_two_mul A (fun p => p.1 + p.2) (fun c => (hA c).2.2.2) (fun c => c ^ 2)
  -- Pólya's identity, summed over `A`.
  have key : ∑ p ∈ A, ((p.1 + p.2) ^ 2 + (p.1 - p.2) ^ 2) =
      ∑ p ∈ A, (2 * p.1 ^ 2 + 2 * p.2 ^ 2) :=
    Finset.sum_congr rfl (fun p _ => by ring)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at key
  rw [hC, hR, hD, hN] at key
  have h4 : 4 * ∑ c : ZMod (3 * m), c ^ 2 = 0 := by linear_combination -key
  rw [four_mul_sum_sq, ZMod.natCast_eq_zero_iff] at h4
  have := Nat.le_of_dvd (by omega) h4
  omega

end Problems.A2606_12880_03
