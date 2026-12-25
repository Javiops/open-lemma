import Problems.A2609_09366_03.Statement

open Filter Asymptotics Finset Topology

namespace Problems.A2609_09366_03

/-- The counterexample kernel: `1` everywhere except `G(2,1) = 0`, and for `n ≥ 3`,
`G(n,1) = 1 - n^{-3}`, `G(n,2) = 1 - n^{-2}`. -/
noncomputable def Gc (n k : ℕ) : ℝ :=
  if k = 1 then (if n = 2 then 0 else if 3 ≤ n then 1 - ((n : ℝ) ^ 3)⁻¹ else 1)
  else if k = 2 ∧ 3 ≤ n then 1 - ((n : ℝ) ^ 2)⁻¹ else 1

lemma Gc_diag (n : ℕ) (hn : 1 ≤ n) : Gc n n ≠ 0 := by
  unfold Gc
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n <;> simp
  · have h1 : n ≠ 1 := by omega
    have h2 : ¬ (n = 2 ∧ 3 ≤ n) := by omega
    simp [h1, h2]

lemma sum_Gc (a : ℕ → ℝ) (n : ℕ) (hn : 3 ≤ n) :
    ∑ k ∈ Icc 1 n, a k * Gc n k = partialSum a n - a 1 * ((n : ℝ) ^ 3)⁻¹
      - a 2 * ((n : ℝ) ^ 2)⁻¹ := by
  have hG : ∀ k ∈ Icc 1 n, a k * Gc n k = a k - (if k = 1 then a 1 * ((n : ℝ) ^ 3)⁻¹ else 0)
      - (if k = 2 then a 2 * ((n : ℝ) ^ 2)⁻¹ else 0) := by
    intro k _
    unfold Gc
    have hn2 : n ≠ 2 := by omega
    by_cases h1 : k = 1
    · subst h1; simp [hn2, hn]; ring
    · by_cases h2 : k = 2
      · subst h2; simp [hn]; ring
      · simp [h1, h2]
  rw [sum_congr rfl hG, sum_sub_distrib, sum_sub_distrib, sum_ite_eq', sum_ite_eq']
  have m1 : 1 ∈ Icc 1 n := by simp; omega
  have m2 : 2 ∈ Icc 1 n := by simp; omega
  simp [m1, m2, partialSum]

/-- Every solution has explicit partial sums for `n ≥ 3`. -/
lemma partialSum_of_solves (r a : ℕ → ℝ) (h : SolvesDefiningEq Gc r a) (n : ℕ) (hn : 3 ≤ n) :
    partialSum a n = r n + r 1 * ((n : ℝ) ^ 3)⁻¹ + r 2 * ((n : ℝ) ^ 2)⁻¹ := by
  have h1 := h 1 le_rfl
  have h2 := h 2 (by norm_num)
  have h3 := h n (by omega)
  have e1 : a 1 = r 1 := by simpa [Gc] using h1
  have e2 : a 2 = r 2 := by
    have : Icc 1 2 = {1, 2} := by decide
    rw [this, sum_pair (by norm_num)] at h2
    simpa [Gc] using h2
  rw [sum_Gc a n hn, e1, e2] at h3
  linarith

/-- The explicit partial sums of a solution. -/
noncomputable def Aform (r : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else if n = 1 then r 1 else if n = 2 then r 1 + r 2 else
    r n + r 1 * ((n : ℝ) ^ 3)⁻¹ + r 2 * ((n : ℝ) ^ 2)⁻¹

/-- An explicit solution. -/
noncomputable def solOf (r : ℕ → ℝ) (k : ℕ) : ℝ := Aform r k - Aform r (k - 1)

lemma partialSum_solOf (r : ℕ → ℝ) (n : ℕ) : partialSum (solOf r) n = Aform r n := by
  induction n with
  | zero => simp [partialSum, Aform]
  | succ m ih =>
    unfold partialSum at *
    rw [sum_Icc_succ_top (by omega), ih]
    simp [solOf]

lemma solves_solOf (r : ℕ → ℝ) : SolvesDefiningEq Gc r (solOf r) := by
  intro n hn
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n
    · simp [Gc, solOf, Aform]
    · have : Icc 1 2 = {1, 2} := by decide
      rw [this, sum_pair (by norm_num)]
      simp [Gc, solOf, Aform]
  · rw [sum_Gc _ n h, partialSum_solOf]
    have e1 : solOf r 1 = r 1 := by simp [solOf, Aform]
    have e2 : solOf r 2 = r 2 := by simp [solOf, Aform]
    rw [e1, e2]
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    simp [Aform, h0, h1, h2]
    ring

lemma inv_pow_eq_rpow (n m : ℕ) : ((n : ℝ) ^ m)⁻¹ = (n : ℝ) ^ (-(m : ℝ)) := by
  rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_natCast]

lemma rpow_isLittleO {a b : ℝ} (h : a < b) :
    (fun n : ℕ => (n : ℝ) ^ a) =o[atTop] (fun n : ℕ => (n : ℝ) ^ b) := by
  rw [isLittleO_iff_tendsto']
  · have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(b - a))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← Real.rpow_sub hpos]
    ring_nf
  · filter_upwards [eventually_ge_atTop 1] with n hn h0
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    exact absurd h0 (Real.rpow_pos_of_pos hpos b).ne'

lemma rpow_isBigO {a b : ℝ} (h : a ≤ b) :
    (fun n : ℕ => (n : ℝ) ^ a) =O[atTop] (fun n : ℕ => (n : ℝ) ^ b) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hpos h

/-- Partial sums for the power forcing. -/
lemma partialSum_pow (β : ℝ) (a : ℕ → ℝ) (h : SolvesDefiningEq Gc (powForcing β) a) :
    (fun n : ℕ => partialSum a n) =ᶠ[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-β) + (n : ℝ) ^ (-(3 : ℝ)) + (2 : ℝ) ^ (-β) * (n : ℝ) ^ (-(2 : ℝ))) := by
  filter_upwards [eventually_ge_atTop 3] with n hn
  rw [partialSum_of_solves _ a h n hn]
  have h3 := inv_pow_eq_rpow n 3
  have h2 := inv_pow_eq_rpow n 2
  push_cast at h3 h2
  simp only [powForcing, h3, h2, Nat.cast_one, Real.one_rpow, one_mul]
  norm_num

lemma transparent_lt (β : ℝ) (hβ : β < 2) : Transparent Gc β := by
  refine ⟨1, fun a h => ?_⟩
  have e := partialSum_pow β a h
  have : (fun n : ℕ => partialSum a n - 1 * (n : ℝ) ^ (-β)) =ᶠ[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-(3 : ℝ)) + (2 : ℝ) ^ (-β) * (n : ℝ) ^ (-(2 : ℝ))) := by
    filter_upwards [e] with n hn
    rw [hn]; ring
  refine IsLittleO.congr' ?_ this.symm EventuallyEq.rfl
  exact (rpow_isLittleO (by linarith)).add ((rpow_isLittleO (by linarith)).const_mul_left _)

lemma not_transparent_gt (β : ℝ) (hβ : 2 < β) : ¬ Transparent Gc β := by
  rintro ⟨Ξ, hΞ⟩
  have hs := hΞ _ (solves_solOf _)
  have e := partialSum_pow β _ (solves_solOf (powForcing β))
  -- partialSum = o(n^{-2})
  have h1 : (fun n : ℕ => partialSum (solOf (powForcing β)) n) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ))) := by
    have hlo : (fun n : ℕ => (n : ℝ) ^ (-β)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ))) :=
      rpow_isLittleO (by linarith)
    have := (hs.trans hlo).add (hlo.const_mul_left Ξ)
    refine this.congr' ?_ EventuallyEq.rfl
    exact Eventually.of_forall (fun n => by simp)
  have c0 : (0 : ℝ) < (2 : ℝ) ^ (-β) := Real.rpow_pos_of_pos (by norm_num) _
  have hb := h1.def (half_pos c0)
  have hev := (hb.and e).and (eventually_ge_atTop 1)
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := hev.exists
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn3
  have p1 := Real.rpow_pos_of_pos hpos (-β)
  have p2 := Real.rpow_pos_of_pos hpos (-(3 : ℝ))
  have p3 := Real.rpow_pos_of_pos hpos (-(2 : ℝ))
  simp only at hn2
  rw [hn2, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg p3.le] at hn1
  nlinarith

lemma threshold_eq : transparencyThreshold Gc = ((2 : ℝ) : EReal) := by
  unfold transparencyThreshold
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨2, fun β hβ => transparent_lt β hβ, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    by_contra hlt
    rw [not_le] at hlt
    simp only at hlt
    have hlt' : (2 : ℝ) < x := by exact_mod_cast hlt
    exact not_transparent_gt ((2 + x) / 2) (by linarith) (hx _ (by linarith))

lemma isRAF_Gc : IsRAF Gc := by
  refine ⟨2, threshold_eq, fun β hβ ε hε a h => ?_⟩
  refine IsBigO.congr' ?_ (partialSum_pow β a h).symm EventuallyEq.rfl
  exact ((rpow_isBigO (by linarith)).add (rpow_isBigO (by linarith))).add
    ((rpow_isBigO (by linarith)).const_mul_left _)

/-- The homogeneous solution. -/
noncomputable def hom : ℕ → ℝ := solOf (fun n => if n = 1 then 1 else 0)

lemma hom_one : hom 1 = 1 := by simp [hom, solOf, Aform]

lemma hom_eq (n : ℕ) (hn : 2 ≤ n) : ∑ k ∈ Icc 1 n, hom k * Gc n k = 0 := by
  have := solves_solOf (fun n => if n = 1 then 1 else 0) n (by omega)
  unfold hom; rw [this]; simp; omega

lemma hom_equiv : (partialSum hom) ~[atTop] (fun n : ℕ => (1 : ℝ) * (n : ℝ) ^ (-(3 : ℝ))) := by
  refine (IsEquivalent.refl).congr_left ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have h1 : n ≠ 1 := by omega
  rw [partialSum_of_solves _ hom (solves_solOf _) n hn, inv_pow_eq_rpow]
  simp [h1]

lemma hasDerivAt_cpow_pos {y : ℝ} (hy : 0 < y) (r : ℂ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ r) (r * (y : ℂ) ^ (r - 1)) y := by
  have h := (hasDerivAt_id (y : ℂ)).cpow_const (c := r) (Complex.ofReal_mem_slitPlane.2 hy)
  simp only [id, mul_one] at h
  exact h.comp_ofReal

lemma taylor_bound (s : ℂ) (a : ℝ) (ha : 2 ≤ a) (B : ℝ)
    (hB : ∀ y : ℝ, a - 1 ≤ y → y ≤ a → y ^ (s.re - 2) ≤ B) :
    ‖(a : ℂ) ^ s - ((a : ℂ) - 1) ^ s - s * (a : ℂ) ^ (s - 1)‖ ≤ ‖s‖ * ‖s - 1‖ * B := by
  have hBpos : 0 ≤ B := le_trans (Real.rpow_nonneg (by linarith) _) (hB a (by linarith) le_rfl)
  have hC : 0 ≤ ‖s‖ * ‖s - 1‖ * B := by positivity
  -- inner estimate
  have inner : ∀ x ∈ Set.Icc (a - 1) a,
      ‖s * (x : ℂ) ^ (s - 1) - s * (a : ℂ) ^ (s - 1)‖ ≤ ‖s‖ * ‖s - 1‖ * B := by
    intro x hx
    have key := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun y : ℝ => s * (y : ℂ) ^ (s - 1)) (f' := fun y : ℝ => s * ((s - 1) * (y : ℂ) ^ (s - 1 - 1)))
      (a := x) (b := a) (C := ‖s‖ * ‖s - 1‖ * B)
      (fun y hy => ((hasDerivAt_cpow_pos (by linarith [hy.1, hx.1]) (s - 1)).const_mul s).hasDerivWithinAt)
      (fun y hy => by
        have hy0 : 0 < y := by linarith [hy.1, hx.1]
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
        have : (s - 1 - 1).re = s.re - 2 := by simp; ring
        rw [this, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hB y (by linarith [hy.1, hx.1]) hy.2.le) (by positivity))
      a ⟨hx.2, le_rfl⟩
    rw [norm_sub_rev]
    calc _ ≤ ‖s‖ * ‖s - 1‖ * B * (a - x) := key
      _ ≤ ‖s‖ * ‖s - 1‖ * B * 1 := mul_le_mul_of_nonneg_left (by linarith [hx.1]) hC
      _ = _ := mul_one _
  have outer := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun y : ℝ => (y : ℂ) ^ s - s * (a : ℂ) ^ (s - 1) * (y : ℂ))
    (f' := fun y : ℝ => s * (y : ℂ) ^ (s - 1) - s * (a : ℂ) ^ (s - 1) * 1)
    (a := a - 1) (b := a) (C := ‖s‖ * ‖s - 1‖ * B)
    (fun y hy => ((hasDerivAt_cpow_pos (by linarith [hy.1]) s).sub
      (((hasDerivAt_id y).ofReal_comp).const_mul (s * (a : ℂ) ^ (s - 1)))).hasDerivWithinAt)
    (fun y hy => by rw [mul_one]; exact inner y ⟨hy.1, hy.2.le⟩)
    a ⟨by linarith, le_rfl⟩
  have e : (fun y : ℝ => (y : ℂ) ^ s - s * (a : ℂ) ^ (s - 1) * (y : ℂ)) a
      - (fun y : ℝ => (y : ℂ) ^ s - s * (a : ℂ) ^ (s - 1) * (y : ℂ)) (a - 1)
      = (a : ℂ) ^ s - ((a : ℂ) - 1) ^ s - s * (a : ℂ) ^ (s - 1) := by
    simp only; push_cast; ring
  rw [e] at outer
  simpa using outer

lemma telescope (s : ℂ) (hs : s ≠ 0) (n : ℕ) :
    ∑ k ∈ Icc 1 n, ((k : ℂ) ^ s - ((k : ℂ) - 1) ^ s) = (n : ℂ) ^ s := by
  induction n with
  | zero => simp [Complex.zero_cpow hs]
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    push_cast; ring

lemma sum_bound (s : ℂ) (hs : 0 < s.re) (n : ℕ) (hn : 1 ≤ n) :
    ‖s * ∑ k ∈ Icc 1 n, (k : ℂ) ^ (s - 1) - (n : ℂ) ^ s‖ ≤
      ‖s - 1‖ + ‖s‖ * ‖s - 1‖ * ((n : ℝ) ^ (max 0 (s.re - 1 / 2)) *
        (2 ^ ((3 : ℝ) / 2) * ∑' k : ℕ, (k : ℝ) ^ (-((3 : ℝ) / 2)))) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  set θ := max 0 (s.re - 1 / 2) with hθ
  set S := ∑' k : ℕ, (k : ℝ) ^ (-((3 : ℝ) / 2))
  have hsum : Summable (fun k : ℕ => (k : ℝ) ^ (-((3 : ℝ) / 2))) :=
    Real.summable_nat_rpow.2 (by norm_num)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← telescope s hs0 n, mul_sum, ← sum_sub_distrib]
  have term : ∀ k ∈ Icc 1 n, ‖s * (k : ℂ) ^ (s - 1) - ((k : ℂ) ^ s - ((k : ℂ) - 1) ^ s)‖ ≤
      (if k = 1 then ‖s - 1‖ else 0) +
        ‖s‖ * ‖s - 1‖ * ((n : ℝ) ^ θ * (2 ^ ((3 : ℝ) / 2) * (k : ℝ) ^ (-((3 : ℝ) / 2)))) := by
    intro k hk
    rw [mem_Icc] at hk
    have hK : 0 ≤ ‖s‖ * ‖s - 1‖ * ((n : ℝ) ^ θ * (2 ^ ((3 : ℝ) / 2) * (k : ℝ) ^ (-((3 : ℝ) / 2)))) := by
      positivity
    by_cases h1 : k = 1
    · subst h1
      have hn' : ‖(1 : ℂ) - s‖ = ‖s - 1‖ := norm_sub_rev _ _
      simp [Complex.zero_cpow hs0]
      simpa using hK
    · simp only [h1, ite_false, zero_add]
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk.2
      have tb := taylor_bound s k hk2 ((n : ℝ) ^ θ * (2 ^ ((3 : ℝ) / 2) * (k : ℝ) ^ (-((3 : ℝ) / 2))))
        (fun y hy1 hy2 => by
          have hy0 : 0 < y := by linarith
          have hy1' : 1 ≤ y := by linarith
          have split : y ^ (s.re - 2) = y ^ (s.re - 1 / 2) * y ^ (-((3 : ℝ) / 2)) := by
            rw [← Real.rpow_add hy0]; ring_nf
          rw [split]
          apply mul_le_mul
          · calc y ^ (s.re - 1 / 2) ≤ y ^ θ :=
                  Real.rpow_le_rpow_of_exponent_le hy1' (le_max_right _ _)
              _ ≤ (n : ℝ) ^ θ := Real.rpow_le_rpow hy0.le (by linarith) (le_max_left _ _)
          · have h2 : y ^ (-((3 : ℝ) / 2)) ≤ ((k : ℝ) / 2) ^ (-((3 : ℝ) / 2)) :=
              Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
            have h3 : ((k : ℝ) / 2) ^ (-((3 : ℝ) / 2)) = 2 ^ ((3 : ℝ) / 2) * (k : ℝ) ^ (-((3 : ℝ) / 2)) := by
              rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
              field_simp
            linarith
          · exact Real.rpow_nonneg hy0.le _
          · exact Real.rpow_nonneg (by linarith) _)
      rw [show s * (k : ℂ) ^ (s - 1) - ((k : ℂ) ^ s - ((k : ℂ) - 1) ^ s)
          = -((k : ℂ) ^ s - ((k : ℂ) - 1) ^ s - s * (k : ℂ) ^ (s - 1)) by ring, norm_neg]
      simpa using tb
  refine (norm_sum_le _ _).trans ((sum_le_sum term).trans ?_)
  rw [sum_add_distrib, sum_ite_eq' (Icc 1 n) 1, if_pos (by simp; omega)]
  gcongr
  rw [← mul_sum, ← mul_sum]
  gcongr
  rw [← mul_sum]
  gcongr
  exact hsum.sum_le_tsum _ (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg i) _)

lemma riemann_main (z : ℂ) (hz : z.re < 0) :
    Tendsto (fun n : ℕ => -z / (n : ℂ) * ∑ k ∈ Icc 1 n, ((k : ℂ) / (n : ℂ)) ^ (-z - 1))
      atTop (𝓝 1) := by
  set s := -z with hsdef
  have hs : 0 < s.re := by simp [hsdef]; linarith
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  set θ := max 0 (s.re - 1 / 2)
  set K := ‖s‖ * ‖s - 1‖ * (2 ^ ((3 : ℝ) / 2) * ∑' k : ℕ, (k : ℝ) ^ (-((3 : ℝ) / 2)))
  have hθ : θ < s.re := max_lt hs (by linarith)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun n : ℕ => ‖s - 1‖ * (n : ℝ) ^ (-s.re) + K * (n : ℝ) ^ (-(s.re - θ)))
      atTop (𝓝 0) := by
    have t1 := (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop
    have t2 := (tendsto_rpow_neg_atTop (sub_pos.2 hθ)).comp tendsto_natCast_atTop_atTop
    simpa using (t1.const_mul ‖s - 1‖).add (t2.const_mul K)
  refine squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) ?_ hb
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hns : (n : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  have hdiv : ∀ k : ℕ, ((k : ℂ) / (n : ℂ)) ^ (-z - 1) = (k : ℂ) ^ (s - 1) / (n : ℂ) ^ (s - 1) := by
    intro k
    have := Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n) (s - 1)
    simp only [Complex.ofReal_natCast] at this
    rw [show -z - 1 = s - 1 by simp [hsdef]]
    exact this
  have hn1 : (n : ℂ) ^ (s - 1) = (n : ℂ) ^ s / n := by
    rw [Complex.cpow_sub _ _ hnC, Complex.cpow_one]
  have expr : -z / (n : ℂ) * ∑ k ∈ Icc 1 n, ((k : ℂ) / (n : ℂ)) ^ (-z - 1) - 1
      = (s * ∑ k ∈ Icc 1 n, (k : ℂ) ^ (s - 1) - (n : ℂ) ^ s) / (n : ℂ) ^ s := by
    simp_rw [hdiv, ← sum_div, hn1]
    rw [← hsdef]
    field_simp
  rw [expr, norm_div, Complex.norm_natCast_cpow_of_pos hn]
  have sb := sum_bound s hs n hn
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hnR _)]
  refine sb.trans (le_of_eq ?_)
  have e1 : (n : ℝ) ^ (-s.re) * (n : ℝ) ^ s.re = 1 := by
    rw [← Real.rpow_add hnR]; simp
  have e2 : (n : ℝ) ^ (-(s.re - θ)) * (n : ℝ) ^ s.re = (n : ℝ) ^ θ := by
    rw [← Real.rpow_add hnR]; ring_nf
  calc _ = ‖s - 1‖ * ((n : ℝ) ^ (-s.re) * (n : ℝ) ^ s.re)
        + K * ((n : ℝ) ^ (-(s.re - θ)) * (n : ℝ) ^ s.re) := by
          rw [e1, e2]; simp only [K]; ring
    _ = _ := by ring

lemma sum_Gc_complex (b : ℕ → ℂ) (n : ℕ) (hn : 3 ≤ n) :
    ∑ k ∈ Icc 1 n, (Gc n k : ℂ) * b k = ∑ k ∈ Icc 1 n, b k - ((n : ℂ) ^ 3)⁻¹ * b 1
      - ((n : ℂ) ^ 2)⁻¹ * b 2 := by
  have hG : ∀ k ∈ Icc 1 n, (Gc n k : ℂ) * b k = b k - (if k = 1 then ((n : ℂ) ^ 3)⁻¹ * b 1 else 0)
      - (if k = 2 then ((n : ℂ) ^ 2)⁻¹ * b 2 else 0) := by
    intro k _
    unfold Gc
    have hn2 : n ≠ 2 := by omega
    by_cases h1 : k = 1
    · subst h1; simp [hn2, hn]; ring
    · by_cases h2 : k = 2
      · subst h2; simp [hn]; ring
      · simp [h1, h2]
  rw [sum_congr rfl hG, sum_sub_distrib, sum_sub_distrib, sum_ite_eq', sum_ite_eq']
  have m1 : 1 ∈ Icc 1 n := by simp; omega
  have m2 : 2 ∈ Icc 1 n := by simp; omega
  simp [m1, m2]

lemma extra_tendsto (z : ℂ) (hz : z.re < 0) (c j : ℕ) (hc : 1 ≤ c) (hj : 1 ≤ j) :
    Tendsto (fun n : ℕ => -z / (n : ℂ) * (((n : ℂ) ^ j)⁻¹ * ((c : ℂ) / (n : ℂ)) ^ (-z - 1)))
      atTop (𝓝 0) := by
  set r := -z.re - 1 with hr
  have hb : Tendsto (fun n : ℕ => ‖z‖ * (c : ℝ) ^ r * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (‖z‖ * (c : ℝ) ^ r)
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hcn : ‖((c : ℂ) / (n : ℂ)) ^ (-z - 1)‖ = (c : ℝ) ^ r / (n : ℝ) ^ r := by
    have : (c : ℂ) / (n : ℂ) = (((c : ℝ) / n : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hc0 hn0)]
    have hre : (-z - 1).re = r := by simp [hr]
    rw [hre, Real.div_rpow hc0.le hn0.le]
  rw [norm_mul, norm_mul, norm_div, norm_neg, Complex.norm_natCast, norm_inv, norm_pow,
    Complex.norm_natCast, hcn]
  have hX : 1 ≤ (n : ℝ) ^ j * (n : ℝ) ^ r := by
    calc (1 : ℝ) ≤ (n : ℝ) ^ (r + 1) := Real.one_le_rpow hn1 (by rw [hr]; linarith)
      _ = (n : ℝ) ^ r * n := Real.rpow_add_one hn0.ne' r
      _ ≤ (n : ℝ) ^ r * (n : ℝ) ^ j := by
          gcongr; exact le_self_pow₀ hn1 (by omega)
      _ = _ := mul_comm _ _
  have hXpos : 0 < (n : ℝ) ^ j * (n : ℝ) ^ r := by linarith
  have hnr : 0 < (n : ℝ) ^ r := Real.rpow_pos_of_pos hn0 r
  have e : ‖z‖ / n * (((n : ℝ) ^ j)⁻¹ * ((c : ℝ) ^ r / (n : ℝ) ^ r))
      = (‖z‖ * (c : ℝ) ^ r * (n : ℝ)⁻¹) * (1 / ((n : ℝ) ^ j * (n : ℝ) ^ r)) := by
    field_simp
  rw [e]
  apply mul_le_of_le_one_right (by positivity)
  rw [div_le_one hXpos]; exact hX

lemma transform_Gc : HasConstantTransform Gc 1 := by
  intro z hz
  have main := riemann_main z hz
  have e1 := extra_tendsto z hz 1 3 le_rfl (by norm_num)
  have e2 := extra_tendsto z hz 2 2 (by norm_num) (by norm_num)
  have lim := (main.sub e1).sub e2
  rw [sub_zero, sub_zero] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  rw [sum_Gc_complex _ n hn]
  push_cast
  ring

/-- Conjecture 7.12 is false: `Gc` is a counterexample (`α(Gc) = 2`, `γ = 3`). -/
theorem solution : ¬ statement := by
  intro h
  have := h Gc (fun n hn => Gc_diag n hn) isRAF_Gc ⟨1, one_ne_zero, transform_Gc⟩ 3 1
    (by norm_num) one_ne_zero hom hom_one hom_eq hom_equiv
  rw [threshold_eq] at this
  have h23 : (2 : ℝ) = 3 := EReal.coe_injective this
  norm_num at h23

end Problems.A2609_09366_03
