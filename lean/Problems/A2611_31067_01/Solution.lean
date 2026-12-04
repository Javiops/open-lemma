import Problems.A2611_31067_01.Statement

namespace Problems.A2611_31067_01

open Finset

theorem xi3_prim : IsPrimitiveRoot xi3 3 := by
  have h := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  simpa [xi3] using h

theorem xi3_pow_three : xi3 ^ 3 = 1 := xi3_prim.pow_eq_one

theorem one_add_xi3_add_sq : 1 + xi3 + xi3 ^ 2 = 0 := by
  have h := xi3_prim.geom_sum_eq_zero (by norm_num)
  simpa [Finset.sum_range_succ, add_assoc] using h

theorem conj_xi3 : starRingEnd ℂ xi3 = xi3 ^ 2 := by
  have hn : xi3 * starRingEnd ℂ xi3 = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have : xi3 = Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
      unfold xi3; congr 1; push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]; norm_num
  calc starRingEnd ℂ xi3 = (xi3 * starRingEnd ℂ xi3) * xi3 ^ 2 := by
        rw [mul_comm xi3, mul_assoc, ← pow_succ', xi3_pow_three, mul_one]
    _ = xi3 ^ 2 := by rw [hn, one_mul]

theorem xi3_pow_mod (n : ℕ) : xi3 ^ n = xi3 ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, xi3_pow_three, one_pow, one_mul]

/-- Exponent of the `j`-th term of `PAF(r, s)`. -/
def ex (ℓ : ℕ) (r : ℕ → Fin 3) (s j : ℕ) : ℕ := ((r j : ℕ) + 2 * (r ((j + s) % ℓ) : ℕ)) % 3

theorem term_eq (ℓ : ℕ) (r : ℕ → Fin 3) (s j : ℕ) :
    xi3 ^ (r j : ℕ) * starRingEnd ℂ (xi3 ^ (r ((j + s) % ℓ) : ℕ)) = xi3 ^ ex ℓ r s j := by
  rw [map_pow, conj_xi3, ← pow_mul, ← pow_add, ex, ← xi3_pow_mod, mul_comm 2]

theorem pow_lt_three (e : ℕ) (he : e < 3) :
    xi3 ^ e = (if e = 0 then (1 : ℂ) else 0) + (if e = 1 then (1 : ℂ) else 0) * xi3
      + (if e = 2 then (1 : ℂ) else 0) * xi3 ^ 2 := by
  interval_cases e <;> simp

/-- Number of `j < ℓ` whose term in `PAF(r, s)` is `ξ₃ ^ k`. -/
def cnt (ℓ : ℕ) (r : ℕ → Fin 3) (s k : ℕ) : ℕ :=
  ((range ℓ).filter (fun j => ex ℓ r s j = k)).card

theorem paf_eq (ℓ : ℕ) (r : ℕ → Fin 3) (s : ℕ) :
    paf ℓ r s = (cnt ℓ r s 0 : ℂ) + (cnt ℓ r s 1 : ℂ) * xi3 + (cnt ℓ r s 2 : ℂ) * xi3 ^ 2 := by
  unfold paf cnt
  simp_rw [term_eq]
  rw [Finset.sum_congr rfl (fun j _ => pow_lt_three (ex ℓ r s j) (Nat.mod_lt _ (by norm_num)))]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole]

/-- A finite, decidable certificate for a Legendre pair. -/
def Cert (ℓ : ℕ) (A B : ℕ → Fin 3) : Prop :=
  ∀ s ∈ Finset.Ico 1 ℓ,
    cnt ℓ A s 0 + cnt ℓ B s 0 + 2 = cnt ℓ A s 2 + cnt ℓ B s 2 ∧
    cnt ℓ A s 1 + cnt ℓ B s 1 = cnt ℓ A s 2 + cnt ℓ B s 2

instance (ℓ : ℕ) (A B : ℕ → Fin 3) : Decidable (Cert ℓ A B) := by
  unfold Cert; infer_instance

theorem of_cert (ℓ : ℕ) (A B : ℕ → Fin 3) (h : Cert ℓ A B) : IsTernaryLegendrePair ℓ A B := by
  intro s hs1 hs2
  obtain ⟨h0, h1⟩ := h s (Finset.mem_Ico.2 ⟨hs1, hs2⟩)
  rw [paf_eq, paf_eq]
  have h0' : ((cnt ℓ A s 0 : ℂ) + cnt ℓ B s 0) = (cnt ℓ A s 2 + cnt ℓ B s 2 : ℂ) - 2 := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast h0
  have h1' : ((cnt ℓ A s 1 : ℂ) + cnt ℓ B s 1) = (cnt ℓ A s 2 + cnt ℓ B s 2 : ℂ) := by
    exact_mod_cast h1
  have key := one_add_xi3_add_sq
  linear_combination h0' + xi3 * h1' + ((cnt ℓ A s 2 : ℂ) + cnt ℓ B s 2) * key

/-- Exponent word from a list (zero outside the list). -/
def ofList (l : List (Fin 3)) (j : ℕ) : Fin 3 := l.getD j 0

/-- First sequence of the pair (exponent word, length 35). -/
def A35 : ℕ → Fin 3 := ofList [0,0,1,2,1,2,0,0,1,0,1,2,1,1,0,2,1,0,2,0,2,0,2,2,1,1,1,2,0,1,2,2,0,2,1]

/-- Second sequence of the pair (exponent word, length 35). -/
def B35 : ℕ → Fin 3 := ofList [0,0,0,0,1,2,0,0,2,2,2,2,0,2,0,1,1,1,0,2,1,0,1,1,1,2,1,1,0,2,2,2,1,1,2]

/-- **Partial result.** A ternary Legendre pair of length `35` exists (`35 ≡ 2 (mod 3)`; this is
the first length left open by the source paper, which constructs pairs for every admissible
`ℓ ≤ 32`). Both sequences are invariant under the multiplier `j ↦ 6j (mod 35)`. -/
theorem solution : ∃ A B : ℕ → Fin 3, IsTernaryLegendrePair 35 A B :=
  ⟨A35, B35, of_cert _ _ _ (by decide)⟩

end Problems.A2611_31067_01
