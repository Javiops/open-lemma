import Problems.A2609_38243_01.Statement

namespace Problems.A2609_38243_01

open Finset

/-! ### ℕ-indexed setting: vectors `p, q : ℕ → ℝ` read on `{0, …, m}` -/

/-- The convolution on `{0, …, 2m}` of two vectors read on `{0, …, m}`. -/
noncomputable def cv (m : ℕ) (p q : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1), if i + j = k then p i * q j else 0

/-- The bilinear form `∑_{i,j} p_i q_j s(i+j) = ∑_k s_k (p*q)_k`. -/
noncomputable def bil (m : ℕ) (p q s : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1), p i * q j * s (i + j)

/-- The uniform mass `u = 1/(2m+1)`. -/
noncomputable def U (m : ℕ) : ℝ := 1 / (2 * (m : ℝ) + 1)

theorem U_pos (m : ℕ) : 0 < U m := by unfold U; positivity

theorem U_mul (m : ℕ) : U m * (2 * (m : ℝ) + 1) = 1 := by
  unfold U; rw [div_mul_cancel₀]; positivity

theorem U_le (m : ℕ) (hm : 2 ≤ m) : U m ≤ 1 / 4 := by
  have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 := U_mul m
  have h2 := U_pos m
  nlinarith [mul_nonneg (sub_nonneg.2 h) h2.le]

theorem sum_mul_cv (m : ℕ) (p q s : ℕ → ℝ) :
    ∑ k ∈ range (2 * m + 1), s k * cv m p q k = bil m p q s := by
  unfold cv bil
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  have : i + j ∈ range (2 * m + 1) := by
    simp only [Finset.mem_range] at hi hj ⊢; omega
  rw [ite_eq_left this]; ring

/-- The basic test-function bound: `‖p*q - u‖₁ ≥ ∑_k s_k ((p*q)_k - u)` for `|s| ≤ 1`. -/
theorem l1_ge_test (m : ℕ) (p q s : ℕ → ℝ) (u : ℝ) (hs : ∀ k, |s k| ≤ 1) :
    bil m p q s - u * ∑ k ∈ range (2 * m + 1), s k ≤
      ∑ k ∈ range (2 * m + 1), |cv m p q k - u| := by
  have h1 : ∀ k, s k * (cv m p q k - u) ≤ |cv m p q k - u| := fun k => by
    calc s k * (cv m p q k - u) ≤ |s k * (cv m p q k - u)| := le_abs_self _
      _ = |s k| * |cv m p q k - u| := abs_mul _ _
      _ ≤ 1 * |cv m p q k - u| :=
          mul_le_mul_of_nonneg_right (hs k) (abs_nonneg _)
      _ = _ := one_mul _
  calc bil m p q s - u * ∑ k ∈ range (2 * m + 1), s k
      = ∑ k ∈ range (2 * m + 1), s k * (cv m p q k - u) := by
        rw [← sum_mul_cv, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ ≤ _ := Finset.sum_le_sum fun k _ => h1 k

/-- Split a sum over `{0, …, m}` into the endpoints and the interior. -/
theorem sum_split3 (m : ℕ) (hm : 1 ≤ m) (f : ℕ → ℝ) :
    ∑ j ∈ range (m + 1), f j =
      f 0 + ∑ j ∈ range (m + 1), (if 0 < j ∧ j < m then f j else 0) + f m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ',
    Finset.sum_range_succ (fun j => if 0 < j ∧ j < k + 1 then f j else 0),
    Finset.sum_range_succ']
  have h : ∑ j ∈ range k, (if 0 < j + 1 ∧ j + 1 < k + 1 then f (j + 1) else 0) =
      ∑ j ∈ range k, f (j + 1) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    rw [ite_eq_left (by omega)]
  rw [h]
  simp only [lt_self_iff_false, false_and, and_false, ↓reduceIte, add_zero]
  ring

theorem sum_reflect (m : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (m + 1), f (m - i) = ∑ i ∈ range (m + 1), f i := by
  rw [← Finset.sum_range_reflect f (m + 1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1

theorem bil_comm (m : ℕ) (p q s : ℕ → ℝ) : bil m p q s = bil m q p s := by
  unfold bil
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [add_comm j i]; ring

theorem bil_eq_sum_q (m : ℕ) (p q s : ℕ → ℝ) :
    bil m p q s = ∑ j ∈ range (m + 1), q j * ∑ i ∈ range (m + 1), p i * s (i + j) := by
  unfold bil
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem bil_reflect (m : ℕ) (p q s : ℕ → ℝ) :
    bil m (fun i => p (m - i)) (fun j => q (m - j)) s = bil m p q (fun k => s (2 * m - k)) := by
  unfold bil
  conv_rhs => rw [← sum_reflect m]
  refine Finset.sum_congr rfl fun i hi => ?_
  conv_rhs => rw [← sum_reflect m]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hi hj
  have e : 2 * m - (m - i + (m - j)) = i + j := by omega
  simp only [e]

/-- Sum of a `±1` window. -/
theorem sum_window (m a b : ℕ) (hb : b ≤ 2 * m + 1) :
    ∑ k ∈ range (2 * m + 1), (if a ≤ k ∧ k < b then (1 : ℝ) else -1) =
      2 * ((b - a : ℕ) : ℝ) - (2 * m + 1) := by
  have h1 : ∀ k, (if a ≤ k ∧ k < b then (1 : ℝ) else -1) =
      2 * (if a ≤ k ∧ k < b then (1 : ℝ) else 0) - 1 := by
    intro k; split_ifs <;> norm_num
  simp only [h1]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    Finset.card_range]
  have h2 : (range (2 * m + 1)).filter (fun k => a ≤ k ∧ k < b) = Finset.Ico a b := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [h2, Nat.card_Ico]
  simp

theorem abs_pm_le (c : Prop) [Decidable c] : |(if c then (1 : ℝ) else -1)| ≤ 1 := by
  split_ifs <;> norm_num

/-! ### Convolution entries -/

theorem cv_inner (m i k : ℕ) (p q : ℕ → ℝ) :
    (∑ j ∈ range (m + 1), if i + j = k then p i * q j else 0) =
      if i ≤ k ∧ k - i ≤ m then p i * q (k - i) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (k - i)]
    · rw [ite_eq_left (by omega)]
    · intro b _ hb; rw [ite_eq_right (by omega)]
    · intro hk; simp only [Finset.mem_range] at hk; omega
  · refine Finset.sum_eq_zero fun j hj => ?_
    simp only [Finset.mem_range] at hj
    rw [ite_eq_right (by omega)]

theorem cv_eq (m : ℕ) (p q : ℕ → ℝ) (k : ℕ) :
    cv m p q k = ∑ i ∈ range (m + 1), if i ≤ k ∧ k - i ≤ m then p i * q (k - i) else 0 := by
  unfold cv
  exact Finset.sum_congr rfl fun i _ => cv_inner m i k p q

theorem cv_zero (m : ℕ) (p q : ℕ → ℝ) : cv m p q 0 = p 0 * q 0 := by
  rw [cv_eq, Finset.sum_eq_single 0]
  · simp
  · intro b _ hb; rw [ite_eq_right (by omega)]
  · intro h; simp at h

theorem cv_top (m : ℕ) (p q : ℕ → ℝ) : cv m p q (2 * m) = p m * q m := by
  rw [cv_eq, Finset.sum_eq_single m]
  · rw [ite_eq_left (by omega)]
    have : 2 * m - m = m := by omega
    rw [this]
  · intro b hb hbm
    simp only [Finset.mem_range] at hb
    rw [ite_eq_right (by omega)]
  · intro h; simp at h

theorem cv_mid (m : ℕ) (hm : 1 ≤ m) (p q : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    p 0 * q m + p m * q 0 ≤ cv m p q m := by
  rw [cv_eq]
  have hsub : ({0, m} : Finset ℕ) ⊆ range (m + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_range]; omega
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun i => if i ≤ m ∧ m - i ≤ m then p i * q (m - i) else 0) hsub (fun i _ _ => by
    split_ifs
    · exact mul_nonneg (hp _) (hq _)
    · exact le_refl 0)
  rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ m)] at h
  rw [ite_eq_left (by omega), ite_eq_left (by omega), Nat.sub_zero, Nat.sub_self] at h
  exact h

theorem cv_congr (m : ℕ) (p p' q q' : ℕ → ℝ) (hp : ∀ i < m + 1, p i = p' i)
    (hq : ∀ i < m + 1, q i = q' i) (k : ℕ) : cv m p q k = cv m p' q' k := by
  unfold cv
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hi hj
  rw [hp i hi, hq j hj]

/-! ### Certificates -/

/-- `p, q` admit a test function certifying `‖p*q - u‖₁ ≥ u`. -/
def Good (m : ℕ) (p q : ℕ → ℝ) : Prop :=
  ∃ s : ℕ → ℝ, (∀ k, |s k| ≤ 1) ∧ U m ≤ bil m p q s - U m * ∑ k ∈ range (2 * m + 1), s k

theorem good_of_window (m : ℕ) (p q : ℕ → ℝ)
    (h : ∃ s : ℕ → ℝ, (∀ k, |s k| ≤ 1) ∧ 0 ≤ bil m p q s ∧
      ∑ k ∈ range (2 * m + 1), s k = -1) : Good m p q := by
  obtain ⟨s, hs, h0, h1⟩ := h
  exact ⟨s, hs, by rw [h1]; linarith⟩

theorem endpoints_le (m : ℕ) (hm : 1 ≤ m) (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i ∈ range (m + 1), p i = 1) : p 0 + p m ≤ 1 := by
  have h := sum_split3 m hm p
  have : 0 ≤ ∑ j ∈ range (m + 1), (if 0 < j ∧ j < m then p j else 0) :=
    Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact hp j
      · exact le_refl 0
  linarith

/-- Case `(p₀ - p_m)(q₀ - q_m) ≤ 0`: the three-point test function `δ_m - δ_0 - δ_{2m}`. -/
theorem mixed_good (m : ℕ) (hm : 1 ≤ m) (p q : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (h : (p 0 - p m) * (q 0 - q m) ≤ 0) : Good m p q := by
  refine ⟨fun k => (if k = m then (1 : ℝ) else 0) - (if k = 0 then 1 else 0) -
    (if k = 2 * m then 1 else 0), ?_, ?_⟩
  · intro k
    beta_reduce
    split_ifs <;> first | (exfalso; omega) | norm_num
  · have hsum : ∑ k ∈ range (2 * m + 1), ((if k = m then (1 : ℝ) else 0) -
        (if k = 0 then 1 else 0) - (if k = 2 * m then 1 else 0)) = -1 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq', Finset.sum_ite_eq']
      rw [ite_eq_left (Finset.mem_range.2 (by omega)), ite_eq_left (Finset.mem_range.2 (by omega)),
        ite_eq_left (Finset.mem_range.2 (by omega))]
      norm_num
    have hbil : bil m p q (fun k => (if k = m then (1 : ℝ) else 0) - (if k = 0 then 1 else 0) -
        (if k = 2 * m then 1 else 0)) = cv m p q m - cv m p q 0 - cv m p q (2 * m) := by
      rw [← sum_mul_cv]
      simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq']
      rw [ite_eq_left (Finset.mem_range.2 (by omega)), ite_eq_left (Finset.mem_range.2 (by omega)),
        ite_eq_left (Finset.mem_range.2 (by omega))]
    rw [hbil, hsum, cv_zero, cv_top]
    have := cv_mid m hm p q hp hq
    nlinarith [U_pos m]

/-- Case `p₀ > 1/2`, `q₀ > 1/2`: the window `[0, m]`. -/
theorem heavy_good (m : ℕ) (hm : 2 ≤ m) (p q : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i ∈ range (m + 1), p i = 1) (hq : ∀ i, 0 ≤ q i)
    (hq1 : ∑ i ∈ range (m + 1), q i = 1) (hp0 : 1 / 2 < p 0) (hq0 : 1 / 2 < q 0) :
    Good m p q := by
  refine ⟨fun k => if 0 ≤ k ∧ k < m + 1 then (1 : ℝ) else -1, fun k => abs_pm_le _, ?_⟩
  rw [sum_window m 0 (m + 1) (by omega), bil_eq_sum_q, Finset.sum_range_succ']
  have hH0 : ∑ i ∈ range (m + 1), p i * (if 0 ≤ i + 0 ∧ i + 0 < m + 1 then (1 : ℝ) else -1)
      = 1 := by
    refine (Finset.sum_congr rfl fun i hi => ?_).trans hp1
    simp only [Finset.mem_range] at hi
    rw [ite_eq_left (by omega)]; ring
  have hHj : ∀ j < m, 2 * p 0 - 1 ≤ ∑ i ∈ range (m + 1),
      p i * (if 0 ≤ i + (j + 1) ∧ i + (j + 1) < m + 1 then (1 : ℝ) else -1) := by
    intro j hj
    have e : ∑ i ∈ range (m + 1), (2 * (if i = 0 then p i else 0) - p i) = 2 * p 0 - 1 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', hp1,
        ite_eq_left (by simp)]
    rw [← e]
    refine Finset.sum_le_sum fun i hi => ?_
    split_ifs <;> first | (exfalso; omega) | linarith [hp i]
  have hq' : ∑ j ∈ range m, q (j + 1) = 1 - q 0 := by
    rw [Finset.sum_range_succ'] at hq1; linarith
  have hlow : (2 * p 0 - 1) * (1 - q 0) ≤ ∑ j ∈ range m, q (j + 1) *
      ∑ i ∈ range (m + 1), p i *
        (if 0 ≤ i + (j + 1) ∧ i + (j + 1) < m + 1 then (1 : ℝ) else -1) := by
    rw [← hq', Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    simp only [Finset.mem_range] at hj
    have := mul_le_mul_of_nonneg_left (hHj j hj) (hq (j + 1))
    linarith
  rw [hH0]
  have hU := U_le m hm
  have hq0' : q 0 ≤ 1 := by
    have := endpoints_le m (by omega) q hq hq1
    linarith [hq m]
  simp only [Nat.sub_zero, Nat.cast_add, Nat.cast_one]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * p 0 - 1) (by linarith : (0 : ℝ) ≤ 1 - q 0)]

/-! ### The negacyclic window -/

noncomputable def Tge (m : ℕ) (p : ℕ → ℝ) (c : ℕ) : ℝ :=
  ∑ i ∈ range (m + 1), if c ≤ i then p i else 0

theorem Tge_anti (m : ℕ) (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) {a b : ℕ} (hab : a ≤ b) :
    Tge m p b ≤ Tge m p a := by
  unfold Tge
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs <;> first | (exfalso; omega) | exact le_refl _ | exact hp i

theorem lt_add_Tge (m : ℕ) (p : ℕ → ℝ) (c : ℕ) :
    (∑ i ∈ range (m + 1), if i < c then p i else 0) + Tge m p c =
      ∑ i ∈ range (m + 1), p i := by
  unfold Tge
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> first | (exfalso; omega) | ring

theorem Tge_top (m : ℕ) (p : ℕ → ℝ) : Tge m p m = p m := by
  unfold Tge
  rw [Finset.sum_eq_single m]
  · simp
  · intro b hb hbm
    simp only [Finset.mem_range] at hb
    rw [ite_eq_right (by omega)]
  · intro h; simp at h

noncomputable def kap (m t k : ℕ) : ℝ := if t ≤ k ∧ k < t + m then 1 else -1

noncomputable def Wf (m t : ℕ) (p : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ range (m + 1), if t ≤ i + j ∧ i + j < t + m then p i else 0

theorem H_kap (m t : ℕ) (p : ℕ → ℝ) (hp1 : ∑ i ∈ range (m + 1), p i = 1) (j : ℕ) :
    (∑ i ∈ range (m + 1), p i * kap m t (i + j)) = 2 * Wf m t p j - 1 := by
  have h : ∀ i, p i * kap m t (i + j) =
      2 * (if t ≤ i + j ∧ i + j < t + m then p i else 0) - p i := by
    intro i; unfold kap; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib, ← Finset.mul_sum, hp1]
  rfl

theorem H_kap_m (m t : ℕ) (p : ℕ → ℝ) (ht1 : 1 ≤ t) (htm : t ≤ m) :
    (∑ i ∈ range (m + 1), p i * kap m t (i + m)) =
      -∑ i ∈ range (m + 1), p i * kap m t (i + 0) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range] at hi
  unfold kap
  split_ifs <;> first | (exfalso; omega) | ring

theorem Wf_ge_zero (m t : ℕ) (p : ℕ → ℝ) (ht : 1 ≤ t) :
    Tge m p t ≤ Wf m t p 0 := by
  unfold Tge Wf
  refine Finset.sum_le_sum fun i hi => ?_
  simp only [Finset.mem_range] at hi
  split_ifs <;> first | (exfalso; omega) | exact le_refl _

theorem Wf_ge_left (m t j : ℕ) (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hj1 : 1 ≤ j) (hjt : j < t) :
    Tge m p (t - 1) ≤ Wf m t p j := by
  unfold Tge Wf
  refine Finset.sum_le_sum fun i hi => ?_
  simp only [Finset.mem_range] at hi
  split_ifs <;> first | (exfalso; omega) | exact le_refl _ | exact hp i

theorem Wf_ge_right (m t j : ℕ) (p : ℕ → ℝ) (htj : t ≤ j) :
    (∑ i ∈ range (m + 1), if i < t + m - j then p i else 0) ≤ Wf m t p j := by
  unfold Wf
  refine Finset.sum_le_sum fun i hi => ?_
  split_ifs <;> first | (exfalso; omega) | exact le_refl _

/-- The key lemma: if `p_m ≤ 1/2` and `q_m ≤ q_0 ≤ 1/2`, a negacyclic window certifies. -/
theorem window_good (m : ℕ) (hm : 2 ≤ m) (p q : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i ∈ range (m + 1), p i = 1) (hpm : p m ≤ 1 / 2)
    (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i ∈ range (m + 1), q i = 1)
    (hqm : q m ≤ q 0) (hq0 : q 0 ≤ 1 / 2) :
    ∃ s : ℕ → ℝ, (∀ k, |s k| ≤ 1) ∧ 0 ≤ bil m p q s ∧
      ∑ k ∈ range (2 * m + 1), s k = -1 := by
  classical
  obtain ⟨t, ht1, htm, hPt, hmax⟩ : ∃ t, 1 ≤ t ∧ t ≤ m - 1 ∧
      1 ≤ Tge m p (t - 1) + Tge m p t ∧
      ∀ c, t < c → c ≤ m - 1 → Tge m p (c - 1) + Tge m p c < 1 := by
    have hP1 : (fun t => 1 ≤ t ∧ 1 ≤ Tge m p (t - 1) + Tge m p t) 1 := by
      refine ⟨le_refl _, ?_⟩
      have h0 : Tge m p 0 = 1 := by
        unfold Tge; simp only [Nat.zero_le, ↓reduceIte]; exact hp1
      have h1 : 0 ≤ Tge m p 1 := Finset.sum_nonneg fun i _ => by
        split_ifs
        · exact hp i
        · exact le_refl 0
      show 1 ≤ Tge m p 0 + Tge m p 1
      linarith
    have hs := Nat.findGreatest_spec
      (P := fun t => 1 ≤ t ∧ 1 ≤ Tge m p (t - 1) + Tge m p t) (n := m - 1) (by omega) hP1
    refine ⟨Nat.findGreatest (fun t => 1 ≤ t ∧ 1 ≤ Tge m p (t - 1) + Tge m p t) (m - 1),
      hs.1, Nat.findGreatest_le _, hs.2, ?_⟩
    intro c hc hcm
    have h := Nat.findGreatest_is_greatest hc hcm
    simp only [not_and, not_le] at h
    exact h (by omega)
  refine ⟨kap m t, ?_, ?_, ?_⟩
  · intro k; unfold kap; exact abs_pm_le _
  · have hW0 : Tge m p t ≤ Wf m t p 0 := Wf_ge_zero m t p ht1
    have hG : ∀ j, 0 < j → j < m → 1 / 2 ≤ Wf m t p j ∧ 1 ≤ Wf m t p 0 + Wf m t p j := by
      intro j hj0 hjm
      rcases lt_or_ge j t with hjt | htj
      · have h1 := Wf_ge_left m t j p hp hj0 hjt
        have h2 := Tge_anti m p hp (Nat.sub_le t 1)
        constructor <;> linarith
      · have h1 := Wf_ge_right m t j p htj
        have h3 := lt_add_Tge m p (t + m - j)
        rw [hp1] at h3
        have h4 := Tge_anti m p hp (show t ≤ t + m - j by omega)
        have h5 : Tge m p (t + m - j) ≤ 1 / 2 := by
          rcases Nat.lt_or_ge (t + m - j) m with hc | hc
          · have h6 := hmax (t + m - j) (by omega) (by omega)
            have h7 := Tge_anti m p hp (show t + m - j - 1 ≤ t + m - j by omega)
            linarith
          · have : t + m - j = m := by omega
            rw [this, Tge_top]; exact hpm
        constructor <;> linarith
    have hA0 : 0 ≤ ∑ j ∈ range (m + 1), (if 0 < j ∧ j < m then
        q j * ∑ i ∈ range (m + 1), p i * kap m t (i + j) else 0) := by
      refine Finset.sum_nonneg fun j _ => ?_
      split_ifs with h
      · rw [H_kap m t p hp1 j]
        have := (hG j h.1 h.2).1
        exact mul_nonneg (hq j) (by linarith)
      · exact le_refl 0
    have hAM : 0 ≤ (∑ j ∈ range (m + 1), (if 0 < j ∧ j < m then
        q j * ∑ i ∈ range (m + 1), p i * kap m t (i + j) else 0)) +
        (∑ i ∈ range (m + 1), p i * kap m t (i + 0)) *
          ∑ j ∈ range (m + 1), (if 0 < j ∧ j < m then q j else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_nonneg fun j _ => ?_
      split_ifs with h
      · rw [H_kap m t p hp1 j, H_kap m t p hp1 0]
        have := (hG j h.1 h.2).2
        nlinarith [mul_nonneg (hq j) (sub_nonneg.2 this)]
      · simp
    have hsq := sum_split3 m (by omega) q
    rw [hq1] at hsq
    rw [bil_eq_sum_q, sum_split3 m (by omega), H_kap_m m t p ht1 (by omega)]
    rcases le_or_gt 0 (∑ i ∈ range (m + 1), p i * kap m t (i + 0)) with h | h
    · nlinarith [mul_nonneg (sub_nonneg.2 hqm) h]
    · have hle : q 0 - q m ≤ ∑ j ∈ range (m + 1), (if 0 < j ∧ j < m then q j else 0) := by
        linarith
      nlinarith [mul_le_mul_of_nonpos_right hle h.le]
  · have := sum_window m t (t + m) (by omega)
    unfold kap
    rw [this]
    have e : t + m - t = m := by omega
    rw [e]; ring

/-! ### Assembling the lower bound -/

theorem good_plus (m : ℕ) (hm : 2 ≤ m) (p q : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i ∈ range (m + 1), p i = 1) (hq : ∀ i, 0 ≤ q i)
    (hq1 : ∑ i ∈ range (m + 1), q i = 1) (hpm : p m < p 0) (hqm : q m < q 0) :
    Good m p q := by
  have ep := endpoints_le m (by omega) p hp hp1
  have eq' := endpoints_le m (by omega) q hq hq1
  by_cases hq0 : q 0 ≤ 1 / 2
  · exact good_of_window m p q
      (window_good m hm p q hp hp1 (by linarith) hq hq1 hqm.le hq0)
  · by_cases hp0 : p 0 ≤ 1 / 2
    · obtain ⟨s, hs, h0, h1⟩ := window_good m hm q p hq hq1 (by linarith) hp hp1 hpm.le hp0
      exact good_of_window m p q ⟨s, hs, by rw [bil_comm]; exact h0, h1⟩
    · exact heavy_good m hm p q hp hp1 hq hq1 (by linarith) (by linarith)

theorem good_reflect (m : ℕ) (p q : ℕ → ℝ)
    (h : Good m (fun i => p (m - i)) (fun j => q (m - j))) : Good m p q := by
  obtain ⟨s, hs, hle⟩ := h
  refine ⟨fun k => s (2 * m - k), fun k => hs _, ?_⟩
  rw [← bil_reflect, sum_reflect (2 * m) s]
  exact hle

theorem good_all (m : ℕ) (hm : 2 ≤ m) (p q : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i ∈ range (m + 1), p i = 1) (hq : ∀ i, 0 ≤ q i)
    (hq1 : ∑ i ∈ range (m + 1), q i = 1) : Good m p q := by
  rcases le_or_gt ((p 0 - p m) * (q 0 - q m)) 0 with h | h
  · exact mixed_good m (by omega) p q hp hq h
  · rcases lt_or_ge (p m) (p 0) with hpm | hpm
    · have hqm : q m < q 0 := by
        by_contra hc; rw [not_lt] at hc
        nlinarith [mul_nonneg (sub_nonneg.2 hpm.le) (sub_nonneg.2 hc)]
      exact good_plus m hm p q hp hp1 hq hq1 hpm hqm
    · have hpm' : p 0 < p m := by
        rcases hpm.lt_or_eq with e | e
        · exact e
        · rw [e, sub_self, zero_mul] at h; exact absurd h (lt_irrefl 0)
      have hqm' : q 0 < q m := by
        by_contra hc; rw [not_lt] at hc
        nlinarith [mul_nonneg (sub_nonneg.2 hpm'.le) (sub_nonneg.2 hc)]
      apply good_reflect
      refine good_plus m hm _ _ (fun i => hp _) ?_ (fun i => hq _) ?_ ?_ ?_
      · rw [sum_reflect m p]; exact hp1
      · rw [sum_reflect m q]; exact hq1
      · show p (m - m) < p (m - 0)
        rw [Nat.sub_self, Nat.sub_zero]; exact hpm'
      · show q (m - m) < q (m - 0)
        rw [Nat.sub_self, Nat.sub_zero]; exact hqm'

theorem lower (m : ℕ) (hm : 2 ≤ m) (p q : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i ∈ range (m + 1), p i = 1) (hq : ∀ i, 0 ≤ q i)
    (hq1 : ∑ i ∈ range (m + 1), q i = 1) :
    U m ≤ ∑ k ∈ range (2 * m + 1), |cv m p q k - U m| := by
  obtain ⟨s, hs, h⟩ := good_all m hm p q hp hp1 hq hq1
  exact h.trans (l1_ge_test m p q s (U m) hs)

/-! ### The extremal pair -/

noncomputable def exP (m i : ℕ) : ℝ := if i = 0 ∨ i = m then 1 / 2 else 0
noncomputable def exQ (m i : ℕ) : ℝ := if i = 0 then U m else 2 * U m

theorem exP_sum (m : ℕ) (hm : 1 ≤ m) : ∑ i ∈ range (m + 1), exP m i = 1 := by
  rw [sum_split3 m hm]
  have : ∑ j ∈ range (m + 1), (if 0 < j ∧ j < m then exP m j else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · unfold exP; rw [ite_eq_right (by omega)]
    · rfl
  rw [this]; norm_num [exP]

theorem exQ_sum (m : ℕ) : ∑ i ∈ range (m + 1), exQ m i = 1 := by
  rw [Finset.sum_range_succ']
  have : ∀ i ∈ range m, exQ m (i + 1) = 2 * U m := fun i _ => by unfold exQ; simp
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h0 : exQ m 0 = U m := by simp [exQ]
  rw [h0]
  linarith [U_mul m]

theorem ex_cv (m : ℕ) (hm : 2 ≤ m) (k : ℕ) (hk : k ≤ 2 * m) :
    cv m (exP m) (exQ m) k =
      (if k ≤ m then exQ m k / 2 else 0) + (if m ≤ k then exQ m (k - m) / 2 else 0) := by
  rw [cv_eq, sum_split3 m (by omega)]
  have hmid : ∑ j ∈ range (m + 1), (if 0 < j ∧ j < m then
      (if j ≤ k ∧ k - j ≤ m then exP m j * exQ m (k - j) else 0) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h1 h2
    · have : exP m j = 0 := by unfold exP; rw [ite_eq_right (by omega)]
      rw [this, zero_mul]
    · rfl
    · rfl
  rw [hmid]
  have h0 : exP m 0 = 1 / 2 := by unfold exP; simp
  have hm' : exP m m = 1 / 2 := by unfold exP; simp
  rw [h0, hm', Nat.sub_zero]
  split_ifs <;> first | (exfalso; omega) | ring

theorem ex_abs (m : ℕ) (hm : 2 ≤ m) (k : ℕ) (hk : k ≤ 2 * m) :
    |cv m (exP m) (exQ m) k - U m| =
      (if k = 0 then U m / 2 else 0) + (if k = m then U m / 2 else 0) := by
  rw [ex_cv m hm k hk]
  have hU := U_pos m
  unfold exQ
  split_ifs <;> first
    | (exfalso; omega)
    | (rw [abs_eq (by linarith)]; first | (left; ring1) | (right; ring1))

/-! ### Transfer to `Fin`-indexed vectors -/

noncomputable def extn {n : ℕ} (p : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i < n then p ⟨i, h⟩ else 0

theorem extn_nonneg {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (i : ℕ) : 0 ≤ extn p i := by
  unfold extn; split_ifs
  · exact hp _
  · exact le_refl 0

theorem sum_extn {n : ℕ} (p : Fin n → ℝ) : ∑ i, p i = ∑ i ∈ range n, extn p i := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [extn, i.isLt]

theorem conv_extn (m : ℕ) (p q : Fin (m + 1) → ℝ) (k : Fin (2 * (m + 1) - 1)) :
    conv (m + 1) p q k = cv m (extn p) (extn q) k := by
  unfold conv cv
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi := i.isLt
  have hj := j.isLt
  simp [extn, hi, hj]

theorem U_eq (m : ℕ) : (1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) - 1) = U m := by
  unfold U; congr 1; push_cast; ring

theorem dist_extn (m : ℕ) (p q : Fin (m + 1) → ℝ) :
    distToUniform (m + 1) (conv (m + 1) p q) =
      ∑ k ∈ range (2 * m + 1), |cv m (extn p) (extn q) k - U m| := by
  unfold distToUniform
  rw [U_eq]
  simp only [conv_extn]
  rw [Fin.sum_univ_eq_sum_range (fun k => |cv m (extn p) (extn q) k - U m|) (2 * (m + 1) - 1)]
  have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [h2]

theorem mem_simplex {n : ℕ} (p : Fin n → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) :
    p ∈ simplex n := by
  simp only [simplex, Set.mem_ofPred_eq]; exact ⟨h0, h1⟩

theorem solution : statement := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  rw [U_eq]
  constructor
  · refine ⟨fun i => exP m i, ?_, fun i => exQ m i, ?_, ?_⟩
    · refine mem_simplex _ (fun i => ?_) ?_
      · unfold exP; split_ifs <;> norm_num
      · rw [Fin.sum_univ_eq_sum_range (fun i => exP m i) (m + 1)]
        exact exP_sum m (by omega)
    · refine mem_simplex _ (fun i => ?_) ?_
      · have := U_pos m
        unfold exQ; split_ifs <;> linarith
      · rw [Fin.sum_univ_eq_sum_range (fun i => exQ m i) (m + 1)]
        exact exQ_sum m
    · rw [dist_extn]
      have hc : ∀ k, cv m (extn fun i : Fin (m + 1) => exP m i)
          (extn fun i : Fin (m + 1) => exQ m i) k = cv m (exP m) (exQ m) k := by
        intro k
        apply cv_congr
        · intro i hi; simp [extn, hi]
        · intro i hi; simp [extn, hi]
      simp only [hc]
      rw [Finset.sum_congr rfl (fun k hk => ex_abs m hm k
        (by have := Finset.mem_range.1 hk; omega))]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_range.2 (by omega)), ite_eq_left (Finset.mem_range.2 (by omega))]
      ring
  · rintro d ⟨p, ⟨hp0, hp1⟩, q, ⟨hq0, hq1⟩, rfl⟩
    rw [dist_extn]
    exact lower m hm (extn p) (extn q) (extn_nonneg p hp0) (by rw [← sum_extn]; exact hp1)
      (extn_nonneg q hq0) (by rw [← sum_extn]; exact hq1)

end Problems.A2609_38243_01
