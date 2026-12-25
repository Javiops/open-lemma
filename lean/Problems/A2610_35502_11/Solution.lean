import Problems.A2610_35502_11.Statement

namespace Problems.A2610_35502_11

open MeasureTheory Set Metric Filter Topology

open scoped ENNReal NNReal RealInnerProductSpace

/-! ### A one-dimensional covering lemma -/

lemma vit {X : Type*} [MeasurableSpace X] (μ : Measure X) (Y : Set X) (g r : X → ℝ) (T : Set ℝ)
    (R L C : ℝ) (hC : 0 ≤ C)
    (hr : ∀ y ∈ Y, 0 < r y ∧ r y ≤ R) (hT : ∀ y ∈ Y, closedBall (g y) (r y) ⊆ T)
    (hL : volume T ≤ ENNReal.ofReal L)
    (hμ : ∀ y ∈ Y, μ {z ∈ Y | |g z - g y| ≤ 5 * r y} ≤ ENNReal.ofReal (C * r y)) :
    μ Y ≤ ENNReal.ofReal (C * L) := by
  obtain ⟨u, huY, hdis, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    Y g r R (fun a ha => (hr a ha).2) 5 (by norm_num)
  have hcount : u.Countable := by
    apply hdis.countable_of_nonempty_interior
    intro a ha
    rw [interior_closedBall _ (hr a (huY ha)).1.ne']
    exact ⟨g a, mem_ball_self (hr a (huY ha)).1⟩
  have hsub : Y ⊆ ⋃ y ∈ u, {z ∈ Y | |g z - g y| ≤ 5 * r y} := by
    intro z hz
    obtain ⟨b, hb, hzb⟩ := hcov z hz
    simp only [mem_iUnion]
    refine ⟨b, hb, hz, ?_⟩
    have := hzb (mem_closedBall_self (hr z hz).1.le)
    simpa [Real.dist_eq] using this
  have hsum : ∑' y : u, ENNReal.ofReal (r y) ≤ ENNReal.ofReal L := by
    calc ∑' y : u, ENNReal.ofReal (r y) ≤ ∑' y : u, volume (closedBall (g y) (r y)) := by
          refine tsum_le_tsum (fun y => ?_)
          rw [Real.volume_closedBall]
          exact ENNReal.ofReal_le_ofReal (by linarith [(hr y (huY y.2)).1])
      _ = volume (⋃ y ∈ u, closedBall (g y) (r y)) :=
          (measure_biUnion hcount hdis (fun _ _ => measurableSet_closedBall)).symm
      _ ≤ volume T := measure_mono (iUnion₂_subset fun y hy => hT y (huY hy))
      _ ≤ _ := hL
  calc μ Y ≤ μ (⋃ y ∈ u, {z ∈ Y | |g z - g y| ≤ 5 * r y}) := measure_mono hsub
    _ ≤ ∑' y : u, μ {z ∈ Y | |g z - g y| ≤ 5 * r y} := measure_biUnion_le _ hcount _
    _ ≤ ∑' y : u, ENNReal.ofReal C * ENNReal.ofReal (r y) := by
          refine tsum_le_tsum (fun y => ?_)
          rw [← ENNReal.ofReal_mul hC]
          exact hμ y (huY y.2)
    _ = ENNReal.ofReal C * ∑' y : u, ENNReal.ofReal (r y) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal L := by gcongr
    _ = _ := (ENNReal.ofReal_mul hC).symm

/-! ### The functionals -/

/-- unnormalised projection -/
noncomputable def R (θ : ℝ) (w : E3) : ℝ :=
  w 0 * Real.cos (2 * Real.pi * θ) + w 1 * Real.sin (2 * Real.pi * θ) + w 2

/-- first boosted coordinate -/
noncomputable def Fa (θ s : ℝ) (w : E3) : ℝ := R θ w / s ^ 2

/-- second boosted coordinate -/
noncomputable def Fb (θ s : ℝ) (w : E3) : ℝ :=
  (- w 0 * Real.sin (2 * Real.pi * θ) + w 1 * Real.cos (2 * Real.pi * θ)) / s

/-- third boosted coordinate -/
noncomputable def Fk (θ : ℝ) (w : E3) : ℝ :=
  w 2 - w 0 * Real.cos (2 * Real.pi * θ) - w 1 * Real.sin (2 * Real.pi * θ)

/-- boosted max-norm -/
noncomputable def N (θ s : ℝ) (w : E3) : ℝ := max |Fa θ s w| (max |Fb θ s w| |Fk θ w|)

/-- the height functional -/
noncomputable def H (θ s : ℝ) (w : E3) : ℝ := Fa θ s w + Fk θ w

lemma quad_root (a b k n : ℝ) (hn : n = max |a| (max |b| |k|)) (h : |a + k| ≤ n / 4) :
    ∃ v : ℝ, |v| ≤ 2 ∧ a + 2 * b * v + k * v ^ 2 = 0 := by
  have hcont : Continuous fun v : ℝ => a + 2 * b * v + k * v ^ 2 := by fun_prop
  have key : ∀ p q : ℝ, -2 ≤ p → p ≤ q → q ≤ 2 →
      (a + 2 * b * p + k * p ^ 2) * (a + 2 * b * q + k * q ^ 2) ≤ 0 →
      ∃ v : ℝ, |v| ≤ 2 ∧ a + 2 * b * v + k * v ^ 2 = 0 := by
    intro p q hp hpq hq hm
    rcases mul_nonpos_iff.1 hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc' hpq hcont.continuousOn ⟨h2, h1⟩
      exact ⟨v, abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩, hv0⟩
    · obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc hpq hcont.continuousOn ⟨h1, h2⟩
      exact ⟨v, abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩, hv0⟩
  have hn0 : 0 ≤ n := by rw [hn]; positivity
  have ha : |a| ≤ n := by rw [hn]; exact le_max_left _ _
  have hk : |k| ≤ n := by rw [hn]; exact (le_max_right _ _).trans (le_max_right _ _)
  by_cases hb : n / 4 ≤ |b|
  · apply key (-1) 1 (by norm_num) (by norm_num) (by norm_num)
    have h1 : (a + k) ^ 2 ≤ (n / 4) ^ 2 := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
    have h2 : (n / 4) ^ 2 ≤ b ^ 2 := by rw [← sq_abs b]; gcongr
    nlinarith [sq_nonneg b]
  · push Not at hb
    apply key 0 2 (by norm_num) (by norm_num) (by norm_num)
    have ha3 : 3 * n / 4 ≤ |a| := by
      rcases max_choice |a| (max |b| |k|) with h1 | h1
      · rw [h1] at hn; linarith
      rcases max_choice |b| |k| with h2 | h2
      · rw [h1, h2] at hn; linarith [abs_nonneg b]
      · rw [h1, h2] at hn
        have : |k| ≤ |a + k| + |a| := by
          calc |k| = |(a + k) - a| := by ring_nf
            _ ≤ _ := abs_sub _ _
        linarith
    have h3 : |a * (4 * (a + k) + 4 * b)| ≤ |a| * (2 * n) := by
      rw [abs_mul]; gcongr
      calc |4 * (a + k) + 4 * b| ≤ |4 * (a + k)| + |4 * b| := abs_add_le _ _
        _ = 4 * |a + k| + 4 * |b| := by simp [abs_mul]
        _ ≤ _ := by linarith
    have h4 := (abs_le.1 h3).2
    have h5 : a ^ 2 = |a| * |a| := by rw [← sq, sq_abs]
    nlinarith [abs_nonneg a]

lemma R_eq (θ s : ℝ) (hs : 0 < s) (w : E3) (τ : ℝ) :
    R (θ + τ) w = (s ^ 2 * Fa θ s w - Fk θ w) / 2 * Real.cos (2 * Real.pi * τ)
      + s * Fb θ s w * Real.sin (2 * Real.pi * τ) + (s ^ 2 * Fa θ s w + Fk θ w) / 2 := by
  have h1 : s ^ 2 * Fa θ s w = R θ w := by unfold Fa; field_simp
  have h2 : s * Fb θ s w =
    (- w 0 * Real.sin (2 * Real.pi * θ) + w 1 * Real.cos (2 * Real.pi * θ)) := by
    unfold Fb; field_simp
  rw [h1, h2]
  unfold R Fk
  rw [mul_add, Real.cos_add, Real.sin_add]
  ring

lemma R_root (θ s : ℝ) (hs : 0 < s) (w : E3) (h : |H θ s w| ≤ N θ s w / 4) :
    ∃ t : ℝ, |t - θ| ≤ s ∧ R t w = 0 := by
  obtain ⟨v, hv, hv0⟩ := quad_root (Fa θ s w) (Fb θ s w) (Fk θ w) _ rfl h
  set u := s * v with hu
  have hpi := Real.pi_pos
  refine ⟨θ + Real.arctan u / Real.pi, ?_, ?_⟩
  · have h1 : |Real.arctan u| ≤ |u| := Real.abs_arctan_le_abs
    have h2 : |u| ≤ s * 2 := by
      rw [hu, abs_mul, abs_of_pos hs]; gcongr
    rw [add_sub_cancel_left, abs_div, abs_of_pos hpi, div_le_iff₀ hpi]
    nlinarith [Real.pi_gt_three]
  · rw [R_eq θ s hs]
    have e : 2 * Real.pi * (Real.arctan u / Real.pi) = 2 * Real.arctan u := by field_simp
    have hc := Real.cos_sq_arctan u
    have hp : (0:ℝ) < 1 + u ^ 2 := by positivity
    have hsn : Real.sin (Real.arctan u) = u * Real.cos (Real.arctan u) := by
      have := Real.tan_arctan u
      rw [Real.tan_eq_sin_div_cos, div_eq_iff (Real.cos_arctan_pos u).ne'] at this
      exact this
    rw [e, Real.cos_two_mul, Real.sin_two_mul, hsn]
    have hc' : Real.cos (Real.arctan u) ^ 2 * (1 + u ^ 2) = 1 := by rw [hc]; field_simp
    set c := Real.cos (Real.arctan u)
    have hu2 : u ^ 2 = s ^ 2 * v ^ 2 := by rw [hu]; ring
    have : (s ^ 2 * Fa θ s w - Fk θ w) / 2 * (2 * c ^ 2 - 1) + s * Fb θ s w * (2 * (u * c) * c) +
        (s ^ 2 * Fa θ s w + Fk θ w) / 2
        = c ^ 2 * s ^ 2 * (Fa θ s w + 2 * Fb θ s w * v + Fk θ w * v ^ 2)
          + Fk θ w * (1 - c ^ 2 * (1 + u ^ 2)) := by
      rw [hu]; ring
    rw [this, hv0, hc']; ring

lemma R_lip (θ s h : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (w : E3) (hw : N θ s w ≤ h) (t t' : ℝ)
    (ht : |t - θ| ≤ 2 * s) (ht' : |t' - θ| ≤ 2 * s) :
    |R t w - R t' w| ≤ 100 * s * h * |t - t'| := by
  have h0 : 0 ≤ h := le_trans (by unfold N; positivity) hw
  have ha : |Fa θ s w| ≤ h := (le_max_left _ _).trans hw
  have hb : |Fb θ s w| ≤ h := ((le_max_left _ _).trans (le_max_right _ _)).trans hw
  have hk : |Fk θ w| ≤ h := ((le_max_right _ _).trans (le_max_right _ _)).trans hw
  have e1 : R t w = R (θ + (t - θ)) w := by ring_nf
  have e2 : R t' w = R (θ + (t' - θ)) w := by ring_nf
  rw [e1, e2, R_eq θ s hs, R_eq θ s hs]
  set x := t - θ
  set y := t' - θ
  have exy : t - t' = x - y := by simp [x, y]
  rw [exy]
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have hA : |(s ^ 2 * Fa θ s w - Fk θ w) / 2| ≤ h := by
    have : |s ^ 2 * Fa θ s w| ≤ h := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < s ^ 2)]
      nlinarith [abs_nonneg (Fa θ s w)]
    rw [abs_le] at *
    constructor <;> linarith [this.1, this.2, hk.1, hk.2]
  have hB : |s * Fb θ s w| ≤ s * h := by
    rw [abs_mul, abs_of_pos hs]; gcongr
  have hsin : |Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y)|
      ≤ 2 * Real.pi * |x - y| := by
    have := Real.lipschitzWith_sin.dist_le_mul (2 * Real.pi * x) (2 * Real.pi * y)
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at this
    simpa using this
  have hcos : |Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y)|
      ≤ (4 * Real.pi * s) * (2 * Real.pi * |x - y|) := by
    rw [Real.cos_sub_cos, abs_mul, abs_mul]
    have a1 : |Real.sin ((2 * Real.pi * x + 2 * Real.pi * y) / 2)| ≤ 4 * Real.pi * s := by
      refine Real.abs_sin_le_abs.trans ?_
      have : (2 * Real.pi * x + 2 * Real.pi * y) / 2 = Real.pi * (x + y) := by ring
      rw [this, abs_mul, abs_of_pos hpi]
      nlinarith [abs_add_le x y]
    have a2 : |Real.sin ((2 * Real.pi * x - 2 * Real.pi * y) / 2)| ≤ Real.pi * |x - y| := by
      refine Real.abs_sin_le_abs.trans ?_
      have : (2 * Real.pi * x - 2 * Real.pi * y) / 2 = Real.pi * (x - y) := by ring
      rw [this, abs_mul, abs_of_pos hpi]
    calc |(-2:ℝ)| * |Real.sin ((2 * Real.pi * x + 2 * Real.pi * y) / 2)| *
          |Real.sin ((2 * Real.pi * x - 2 * Real.pi * y) / 2)|
        ≤ 2 * (4 * Real.pi * s) * (Real.pi * |x - y|) := by
          rw [show |(-2:ℝ)| = 2 by norm_num]; gcongr
      _ = _ := by ring
  set A := (s ^ 2 * Fa θ s w - Fk θ w) / 2
  set B := s * Fb θ s w
  calc _ = |A * (Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y))
        + B * (Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y))| := by ring_nf
    _ ≤ |A| * |Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y)|
        + |B| * |Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y)| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
    _ ≤ h * ((4 * Real.pi * s) * (2 * Real.pi * |x - y|)) + (s * h) * (2 * Real.pi * |x - y|) := by
          gcongr
    _ = (8 * Real.pi ^ 2 + 2 * Real.pi) * (s * h * |x - y|) := by ring
    _ ≤ 100 * (s * h * |x - y|) := by
          gcongr
          nlinarith
    _ = _ := by ring

/-! ### Mass of a spacelike cone -/

lemma strip (μ : Measure E3) (K : Set ℝ) (hKc : IsCompact K) (θ s h M η : ℝ) (x : E3)
    (hs : 0 < s) (hs1 : s ≤ 1) (hh : 0 < h) (hM : 0 ≤ M) (hη1 : η ≤ 1)
    (hKv : volume (closedBall θ (2 * s) \ K) ≤ ENNReal.ofReal (η * s))
    (hKs : K ⊆ closedBall θ (2 * s))
    (hi : ∀ t ∈ K, ∀ w : ℝ, 0 < w → μ {y | |R t (y - x)| < w} ≤ ENNReal.ofReal (M * w))
    (Y : Set E3)
    (hY : ∀ y ∈ Y, N θ s (y - x) ≤ h ∧ |H θ s (y - x)| ≤ N θ s (y - x) / 4 ∧
      ∀ t ∈ K, R t (y - x) ≠ 0) :
    μ Y ≤ ENNReal.ofReal (M * (800 * s * h) * (η * s)) := by
  have hKne : K.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, sdiff_empty, Real.volume_closedBall,
      ENNReal.ofReal_le_ofReal_iff' ] at hKv
    rcases hKv with h1 | h1 <;> nlinarith
  have hex : ∀ y, ∃ t, y ∈ Y → |t - θ| ≤ s ∧ R t (y - x) = 0 := by
    intro y
    by_cases hy : y ∈ Y
    · obtain ⟨t, ht⟩ := R_root θ s hs (y - x) (hY y hy).2.1
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose g hg using hex
  have hpos : ∀ y ∈ Y, 0 < infDist (g y) K := by
    intro y hy
    rw [← hKc.isClosed.notMem_iff_infDist_pos hKne]
    intro hmem
    exact (hY y hy).2.2 _ hmem (hg y hy).2
  have hle : ∀ y ∈ Y, infDist (g y) K ≤ s := by
    intro y hy
    by_contra hlt
    push Not at hlt
    have hsub : closedBall (g y) s ⊆ closedBall θ (2 * s) \ K := by
      intro t ht
      rw [mem_closedBall, Real.dist_eq] at ht
      refine ⟨?_, fun htK => ?_⟩
      · rw [mem_closedBall, Real.dist_eq]
        have := abs_sub_le t (g y) θ
        linarith [(hg y hy).1]
      · have := infDist_le_dist_of_mem (x := g y) htK
        rw [Real.dist_eq, abs_sub_comm] at this
        linarith
    have := (measure_mono hsub).trans hKv
    rw [Real.volume_closedBall, ENNReal.ofReal_le_ofReal_iff'] at this
    rcases this with h1 | h1 <;> nlinarith
  refine vit μ Y g (fun y => infDist (g y) K / 2) (closedBall θ (2 * s) \ K) s (η * s)
    (M * (800 * s * h)) (by positivity) ?_ ?_ hKv ?_
  · intro y hy
    exact ⟨by linarith [hpos y hy], by linarith [hle y hy, hpos y hy]⟩
  · intro y hy t ht
    rw [mem_closedBall, Real.dist_eq] at ht
    refine ⟨?_, fun htK => ?_⟩
    · rw [mem_closedBall, Real.dist_eq]
      have := abs_sub_le t (g y) θ
      linarith [(hg y hy).1, hle y hy]
    · have := infDist_le_dist_of_mem (x := g y) htK
      rw [Real.dist_eq, abs_sub_comm] at this
      linarith [hpos y hy]
  · intro y hy
    obtain ⟨v, hvK, hv⟩ := hKc.exists_infDist_eq_dist hKne (g y)
    have hp := hpos y hy
    set d := infDist (g y) K
    rw [Real.dist_eq] at hv
    have hvb : |v - θ| ≤ 2 * s := by simpa [Real.dist_eq] using hKs hvK
    refine (measure_mono ?_).trans ((hi v hvK (800 * s * h * (d / 2)) (by positivity)).trans
      (le_of_eq (by ring_nf)))
    rintro z ⟨hz, hzd⟩
    have h1 := R_lip θ s h hs hs1 (z - x) (hY z hz).1 v (g z) hvb (by linarith [(hg z hz).1])
    rw [(hg z hz).2, sub_zero] at h1
    have h2 : |v - g z| ≤ 7 * (d / 2) := by
      have := abs_sub_le v (g y) (g z)
      rw [abs_sub_comm v (g y), ← hv, abs_sub_comm (g y) (g z)] at this
      linarith
    calc |R v (z - x)| ≤ 100 * s * h * |v - g z| := h1
      _ ≤ 100 * s * h * (7 * (d / 2)) := by gcongr
      _ < 800 * s * h * (d / 2) := by nlinarith [mul_pos (mul_pos hs hh) hp]

/-! ### Lipschitz graphs -/

lemma graph_null (E B : Set E3) (hE : PurelyUnrectifiable E) (hB : B ⊆ E) (l : E3) (C : ℝ)
    (h : ∀ x ∈ B, ∀ y ∈ B, ‖y - x‖ ≤ C * |⟪l, y - x⟫|) : μH[1] B = 0 := by
  by_cases hl : l = 0
  · have hsub : B.Subsingleton := by
      intro x hx y hy
      have := h y hy x hx
      rw [hl, inner_zero_left, abs_zero, mul_zero] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    have := Measure.nullSingletonClass_hausdorff E3 (d := 1) one_pos
    exact hsub.measure_zero _
  have hl0 : 0 < ‖l‖ := norm_pos_iff.2 hl
  set e : E3 := ‖l‖⁻¹ • l with he
  have he1 : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hl0.ne']
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he1]; norm_num
  set C' : ℝ≥0 := (|C| * ‖l‖).toNNReal
  have hC' : (C' : ℝ) = |C| * ‖l‖ := Real.coe_toNNReal _ (by positivity)
  have h' : ∀ x ∈ B, ∀ y ∈ B, ‖y - x‖ ≤ C' * |⟪e, y⟫ - ⟪e, x⟫| := by
    intro x hx y hy
    refine (h x hx y hy).trans ?_
    rw [← inner_sub_right, he, real_inner_smul_left, abs_mul, abs_inv, abs_norm, hC']
    have : |C| * ‖l‖ * (‖l‖⁻¹ * |⟪l, y - x⟫|) = |C| * |⟪l, y - x⟫| := by field_simp
    rw [this]
    gcongr
    exact le_abs_self C
  let f : E3 → ℝ := fun y => ⟪e, y⟫
  have hinj : InjOn f B := by
    intro x hx y hy hxy
    have := h' y hy x hx
    have h0 : ⟪e, x⟫ - ⟪e, y⟫ = 0 := sub_eq_zero.2 hxy
    rw [h0, abs_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  let G : ℝ → E3 := fun t => Function.invFunOn f B t - t • e
  have hGf : ∀ y ∈ B, G (f y) = y - f y • e := by
    intro y hy
    simp only [G]
    rw [hinj.leftInvOn_invFunOn hy]
  have hG : LipschitzOnWith (C' + 1) G (f '' B) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hGf x hx, hGf y hy, dist_eq_norm, Real.dist_eq]
    have : x - f x • e - (y - f y • e) = (x - y) - (f x - f y) • e := by module
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, he1, mul_one, Real.norm_eq_abs, NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]
    gcongr
    exact h' y hy x hx
  obtain ⟨G', hG', hGG⟩ := hG.extend_finite_dimension
  let P : E3 →L[ℝ] E3 := ContinuousLinearMap.id ℝ E3 - (innerSL ℝ e).smulRight e
  have hP : ∀ v, P v = v - ⟪e, v⟫ • e := fun v => by simp [P]
  have hnull := hE e he1 (fun t => P (G' t)) _ (P.lipschitzWith.comp hG') (by
    intro t
    rw [hP, inner_sub_right, inner_smul_right, hee]; ring)
  refine measure_mono_null ?_ hnull
  intro y hy
  refine ⟨hB hy, f y, ?_⟩
  simp only
  rw [← hGG (mem_image_of_mem f hy), hGf y hy, hP, inner_sub_right, inner_smul_right, hee]
  simp only [f]
  module

/-! ### Algebra of the boosted norm -/

lemma N_nonneg (θ s : ℝ) (w : E3) : 0 ≤ N θ s w := by unfold N; positivity

lemma N_neg (θ s : ℝ) (w : E3) : N θ s (-w) = N θ s w := by
  have h1 : Fa θ s (-w) = - Fa θ s w := by unfold Fa R; simp; ring
  have h2 : Fb θ s (-w) = - Fb θ s w := by unfold Fb; simp; ring
  have h3 : Fk θ (-w) = - Fk θ w := by unfold Fk; simp; ring
  unfold N; rw [h1, h2, h3, abs_neg, abs_neg, abs_neg]

lemma N_add (θ s : ℝ) (v w : E3) : N θ s (v + w) ≤ N θ s v + N θ s w := by
  have h1 : Fa θ s (v + w) = Fa θ s v + Fa θ s w := by unfold Fa R; simp; ring
  have h2 : Fb θ s (v + w) = Fb θ s v + Fb θ s w := by unfold Fb; simp; ring
  have h3 : Fk θ (v + w) = Fk θ v + Fk θ w := by unfold Fk; simp; ring
  have a (w : E3) : |Fa θ s w| ≤ N θ s w := le_max_left _ _
  have b (w : E3) : |Fb θ s w| ≤ N θ s w := (le_max_left _ _).trans (le_max_right _ _)
  have k (w : E3) : |Fk θ w| ≤ N θ s w := (le_max_right _ _).trans (le_max_right _ _)
  unfold N; rw [h1, h2, h3]
  exact max_le ((abs_add_le _ _).trans (add_le_add (a v) (a w)))
    (max_le ((abs_add_le _ _).trans (add_le_add (b v) (b w)))
      ((abs_add_le _ _).trans (add_le_add (k v) (k w))))

lemma N_tri (θ s : ℝ) (x y z : E3) : N θ s (x - z) ≤ N θ s (x - y) + N θ s (y - z) := by
  rw [← sub_add_sub_cancel x y z]; exact N_add _ _ _ _

lemma N_comm (θ s : ℝ) (x y : E3) : N θ s (x - y) = N θ s (y - x) := by
  rw [← neg_sub, N_neg]

lemma H_sub (θ s : ℝ) (v w : E3) : H θ s (v - w) = H θ s v - H θ s w := by
  unfold H Fa Fk R; simp; ring

lemma H_le (θ s : ℝ) (w : E3) : |H θ s w| ≤ 2 * N θ s w := by
  have a : |Fa θ s w| ≤ N θ s w := le_max_left _ _
  have k : |Fk θ w| ≤ N θ s w := (le_max_right _ _).trans (le_max_right _ _)
  unfold H
  linarith [abs_add_le (Fa θ s w) (Fk θ w)]

lemma H_inner (θ s : ℝ) : ∃ l : E3, ∀ w, H θ s w = ⟪l, w⟫ := by
  refine ⟨!₂[(1 / s ^ 2 - 1) * Real.cos (2 * Real.pi * θ),
    (1 / s ^ 2 - 1) * Real.sin (2 * Real.pi * θ), 1 / s ^ 2 + 1], fun w => ?_⟩
  simp only [PiLp.inner_apply, Fin.sum_univ_three]
  simp [H, Fa, Fk, R]
  ring

lemma norm_sq (w : E3) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp

lemma norm_le_N (θ s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (w : E3) : ‖w‖ ≤ 2 * N θ s w := by
  have a : |Fa θ s w| ≤ N θ s w := le_max_left _ _
  have b : |Fb θ s w| ≤ N θ s w := (le_max_left _ _).trans (le_max_right _ _)
  have k : |Fk θ w| ≤ N θ s w := (le_max_right _ _).trans (le_max_right _ _)
  have h1 : s ^ 2 * Fa θ s w = R θ w := by unfold Fa; field_simp
  have h2 : s * Fb θ s w =
    (- w 0 * Real.sin (2 * Real.pi * θ) + w 1 * Real.cos (2 * Real.pi * θ)) := by
    unfold Fb; field_simp
  have n0 := N_nonneg θ s w
  set n := N θ s w
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have h1' : |R θ w| ≤ n := by
    rw [← h1, abs_mul, abs_of_pos (by positivity : 0 < s ^ 2)]
    nlinarith [abs_nonneg (Fa θ s w)]
  have h2' : |- w 0 * Real.sin (2 * Real.pi * θ) + w 1 * Real.cos (2 * Real.pi * θ)| ≤ n := by
    rw [← h2, abs_mul, abs_of_pos hs]
    nlinarith [abs_nonneg (Fb θ s w)]
  have sq1 := sq_le_sq' (abs_le.1 h1').1 (abs_le.1 h1').2
  have sq2 := sq_le_sq' (abs_le.1 h2').1 (abs_le.1 h2').2
  have sq3 := sq_le_sq' (abs_le.1 k).1 (abs_le.1 k).2
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sq]
  unfold R at sq1
  unfold Fk at sq3
  have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * θ)
  set c := Real.cos (2 * Real.pi * θ)
  set S := Real.sin (2 * Real.pi * θ)
  have : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = ((w 0 * c + w 1 * S + w 2) ^ 2
      + (w 2 - w 0 * c - w 1 * S) ^ 2) / 2 + (- w 0 * S + w 1 * c) ^ 2 := by
    linear_combination (-(w 0 ^ 2 + w 1 ^ 2)) * hcs
  rw [this]
  nlinarith

lemma N_le_norm (θ s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (w : E3) : N θ s w ≤ 2 * ‖w‖ / s ^ 2 := by
  have hn := norm_sq w
  have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * θ)
  have n0 := norm_nonneg w
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have hs3 : s ^ 2 ≤ s := by nlinarith
  unfold N Fa Fb Fk R
  set c := Real.cos (2 * Real.pi * θ)
  set S := Real.sin (2 * Real.pi * θ)
  set n := ‖w‖
  have h2 : |w 2| ≤ n := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]) n0
  have h1 : |w 0 * c + w 1 * S| ≤ n :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (w 0 * S - w 1 * c), sq_nonneg (w 2)]) n0
  have h3 : |-w 0 * S + w 1 * c| ≤ n :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (w 0 * c + w 1 * S), sq_nonneg (w 2)]) n0
  have hsp : 0 < s ^ 2 := by positivity
  refine max_le ?_ (max_le ?_ ?_)
  · rw [abs_div, abs_of_pos hsp]
    gcongr
    linarith [abs_add_le (w 0 * c + w 1 * S) (w 2)]
  · rw [abs_div, abs_of_pos hs]
    calc _ ≤ n / s := by gcongr
      _ ≤ n / s ^ 2 := by gcongr
      _ ≤ _ := by gcongr; linarith
  · calc |w 2 - w 0 * c - w 1 * S| = |w 2 - (w 0 * c + w 1 * S)| := by ring_nf
      _ ≤ |w 2| + |w 0 * c + w 1 * S| := abs_sub _ _
      _ ≤ 2 * n := by linarith
      _ ≤ _ := by rw [le_div_iff₀ hsp]; nlinarith

/-! ### The cone lemma -/

/-- The information available at a good point `x`. -/
def Good (E : Set E3) (θ s M η ρ : ℝ) (x : E3) : Prop :=
  ∃ K : Set ℝ, IsCompact K ∧ K ⊆ closedBall θ (2 * s) ∧
    volume (closedBall θ (2 * s) \ K) ≤ ENNReal.ofReal (η * s) ∧
    (∀ t ∈ K, ∀ w : ℝ, 0 < w →
      (μH[1] : Measure E3).restrict E {y | |R t (y - x)| < w} ≤ ENNReal.ofReal (M * w)) ∧
    ∀ t ∈ K, ∀ y ∈ E, y ≠ x → dist y x ≤ ρ → R t (y - x) ≠ 0

lemma cone (E A : Set E3) (hE : PurelyUnrectifiable E) (hAE : A ⊆ E) (θ s M η ρ δ : ℝ)
    (hs : 0 < s) (hs1 : s ≤ 1) (hM : 0 ≤ M) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hδ : 0 < δ)
    (hδρ : 8 * δ ≤ ρ) (hA : ∀ x ∈ A, Good E θ s M η ρ x) (x₀ : E3) :
    (μH[1] : Measure E3).restrict E {y ∈ A | N θ s (y - x₀) ≤ δ}
      ≤ ENNReal.ofReal (1200000 * (M * η) * s ^ 2 * δ) := by
  set μ := (μH[1] : Measure E3).restrict E with hμ
  have := Measure.nullSingletonClass_hausdorff E3 (d := 1) one_pos
  set B := {y ∈ A | N θ s (y - x₀) ≤ δ} with hB
  have hBE : B ⊆ E := fun y hy => hAE hy.1
  have hB2 : ∀ x ∈ B, ∀ y ∈ B, N θ s (y - x) ≤ 2 * δ := by
    intro x hx y hy
    have := N_tri θ s y x₀ x
    rw [N_comm θ s x₀ x] at this
    linarith [hx.2, hy.2]
  let D : E3 → Set ℝ := fun x => (fun y => N θ s (y - x)) '' {y ∈ B | |H θ s (y - x)| ≤ N θ s (y - x) / 16}
  let h : E3 → ℝ := fun x => sSup (D x)
  have hbdd : ∀ x ∈ B, BddAbove (D x) := by
    intro x hx
    refine ⟨2 * δ, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hB2 x hx y hy.1
  have hleh : ∀ x ∈ B, ∀ y ∈ B, |H θ s (y - x)| ≤ N θ s (y - x) / 16 → N θ s (y - x) ≤ h x :=
    fun x hx y hy hxy => le_csSup (hbdd x hx) ⟨y, ⟨hy, hxy⟩, rfl⟩
  have hself : ∀ x ∈ B, (D x).Nonempty := by
    intro x hx
    refine ⟨_, x, ⟨hx, ?_⟩, rfl⟩
    have : H θ s (x - x) = 0 := by rw [H_sub, sub_self]
    rw [this, abs_zero]
    linarith [N_nonneg θ s (x - x)]
  have hh2 : ∀ x ∈ B, h x ≤ 2 * δ := by
    intro x hx
    apply csSup_le (hself x hx)
    rintro _ ⟨y, hy, rfl⟩
    exact hB2 x hx y hy.1
  -- the part lying on a Lipschitz graph
  have hB0 : μ {x ∈ B | h x ≤ 0} = 0 := by
    rw [hμ, Measure.restrict_eq_self _ (show {x ∈ B | h x ≤ 0} ⊆ E from fun x hx => hBE hx.1)]
    obtain ⟨l, hl⟩ := H_inner θ s
    refine graph_null E _ hE (fun x hx => hBE hx.1) l 32 ?_
    intro x hx y hy
    rw [← hl]
    have h1 := norm_le_N θ s hs hs1 (y - x)
    by_cases hc : |H θ s (y - x)| ≤ N θ s (y - x) / 16
    · have := hleh x hx.1 y hy.1 hc
      linarith [hx.2, abs_nonneg (H θ s (y - x))]
    · push Not at hc
      linarith
  -- mass of a spacelike cone at a point of `B`
  have hcone : ∀ x ∈ B, ∀ r, 0 < r → r ≤ 4 * δ →
      μ {y ∈ B | N θ s (y - x) ≤ r ∧ |H θ s (y - x)| ≤ N θ s (y - x) / 4}
        ≤ ENNReal.ofReal (M * (800 * s * r) * (η * s)) := by
    intro x hx r hr hr4
    obtain ⟨K, hKc, hKs, hKv, hi, hii⟩ := hA x hx.1
    have h1 := strip μ K hKc θ s r M η x hs hs1 hr hM hη1 hKv hKs hi
      ({y ∈ B | N θ s (y - x) ≤ r ∧ |H θ s (y - x)| ≤ N θ s (y - x) / 4} \ {x}) (by
        rintro y ⟨⟨hy, hy1, hy2⟩, hyx⟩
        refine ⟨hy1, hy2, fun t ht => hii t ht y (hBE hy) hyx ?_⟩
        rw [dist_eq_norm]
        linarith [norm_le_N θ s hs hs1 (y - x)])
    rwa [measure_sdiff_null (measure_singleton x)] at h1
  have hmain : μ {x ∈ B | 0 < h x} ≤ ENNReal.ofReal (2400 * 80 * (M * η) * s ^ 2 * (6 * δ)) := by
    refine vit μ _ (H θ s) (fun x => h x / 80) (closedBall (H θ s x₀) (3 * δ)) (2 * δ) (6 * δ)
      _ (by positivity) ?_ ?_ ?_ ?_
    · rintro x ⟨hx, hpos⟩
      exact ⟨by positivity, by linarith [hh2 x hx]⟩
    · rintro x ⟨hx, hpos⟩ t ht
      rw [mem_closedBall, Real.dist_eq] at *
      have h1 := H_le θ s (x - x₀)
      rw [H_sub] at h1
      have h2 := abs_sub_le t (H θ s x) (H θ s x₀)
      linarith [hh2 x hx, hx.2]
    · rw [Real.volume_closedBall]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · rintro x ⟨hx, hpos⟩
      obtain ⟨_, ⟨y, ⟨hy, hyH⟩, rfl⟩, hylt⟩ :=
        exists_lt_of_lt_csSup (hself x hx) (show 3 / 4 * h x < h x by linarith)
      have hyle := hleh x hx y hy hyH
      dsimp only at hylt
      have hx2 := hh2 x hx
      have hsub : {z ∈ {x ∈ B | 0 < h x} | |H θ s z - H θ s x| ≤ 5 * (h x / 80)} ⊆
          {z ∈ B | N θ s (z - x) ≤ h x ∧ |H θ s (z - x)| ≤ N θ s (z - x) / 4} ∪
          {z ∈ B | N θ s (z - y) ≤ 2 * h x ∧ |H θ s (z - y)| ≤ N θ s (z - y) / 4} := by
        rintro z ⟨⟨hz, -⟩, hzH⟩
        rw [← H_sub] at hzH
        have hzN : N θ s (z - x) ≤ h x := by
          by_contra hc
          push Not at hc
          have := hleh x hx z hz (by linarith)
          linarith
        have t1 := N_tri θ s z x y
        have t2 := N_tri θ s y z x
        rw [N_comm θ s x y] at t1
        rw [N_comm θ s y z] at t2
        by_cases hc : |H θ s (z - x)| ≤ N θ s (z - x) / 4
        · exact Or.inl ⟨hz, hzN, hc⟩
        · right
          push Not at hc
          refine ⟨hz, by linarith, ?_⟩
          have : |H θ s (z - y)| ≤ |H θ s (z - x)| + |H θ s (y - x)| := by
            have e : H θ s (z - y) = H θ s (z - x) - H θ s (y - x) := by
              simp only [H_sub]; ring
            rw [e]; exact abs_sub _ _
          linarith
      calc _ ≤ _ := measure_mono hsub
        _ ≤ _ := measure_union_le _ _
        _ ≤ ENNReal.ofReal (M * (800 * s * h x) * (η * s))
            + ENNReal.ofReal (M * (800 * s * (2 * h x)) * (η * s)) :=
            add_le_add (hcone x hx _ hpos (by linarith))
              (hcone y hy _ (by linarith) (by linarith))
        _ = _ := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
  calc μ B ≤ μ ({x ∈ B | h x ≤ 0} ∪ {x ∈ B | 0 < h x}) := by
        refine measure_mono fun x hx => ?_
        rcases le_or_gt (h x) 0 with h1 | h1
        · exact Or.inl ⟨hx, h1⟩
        · exact Or.inr ⟨hx, h1⟩
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := by
        rw [hB0, zero_add]
        refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
        have : 0 ≤ M * η * s ^ 2 * δ := by positivity
        nlinarith

/-! ### The density step -/

lemma core (E A : Set E3) (hE : PurelyUnrectifiable E) (hEfin : μH[1] E < ∞)
    (hAE : A ⊆ E) (hAm : MeasurableSet A) (θ s M η ρ : ℝ)
    (hs : 0 < s) (hs1 : s ≤ 1) (hM : 0 ≤ M) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hρ : 0 < ρ)
    (hMη : M * η ≤ 1 / 10000000) (hA : ∀ x ∈ A, Good E θ s M η ρ x) :
    μH[1] A = 0 := by
  have := Measure.nullSingletonClass_hausdorff E3 (d := 1) one_pos
  have key : (2 : ℝ≥0∞) • (μH[1] : Measure E3).restrict A ≤ μH[1] := by
    refine Measure.le_hausdorffMeasure 1 _ (ENNReal.ofReal (ρ * s ^ 2 / 16))
      (ENNReal.ofReal_pos.2 (by positivity)) ?_
    intro U hU
    rw [ENNReal.rpow_one, smul_apply, smul_eq_mul, Measure.restrict_apply' hAm]
    rcases (U ∩ A).eq_empty_or_nonempty with h0 | ⟨x, hxU, hxA⟩
    · rw [h0]; simp
    have hfin : ediam U ≠ ∞ := (hU.trans_lt ENNReal.ofReal_lt_top).ne
    set d := (ediam U).toReal with hd
    have hdU : ediam U = ENNReal.ofReal d := (ENNReal.ofReal_toReal hfin).symm
    have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
    have hdist : ∀ y ∈ U, ‖y - x‖ ≤ d := by
      intro y hy
      have := edist_le_ediam_of_mem hy hxU
      rw [hdU, edist_dist, ENNReal.ofReal_le_ofReal_iff hd0, dist_eq_norm] at this
      exact this
    rcases hd0.eq_or_lt with h0 | hpos
    · have hs' : (U ∩ A) ⊆ {x} := by
        intro y hy
        have := hdist y hy.1
        rw [← h0] at this
        exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
      rw [measure_mono_null hs' (measure_singleton x)]; simp
    have hdle : d ≤ ρ * s ^ 2 / 16 := by
      rwa [hdU, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hU
    have hsp : 0 < s ^ 2 := by positivity
    have hc := cone E A hE hAE θ s M η ρ (2 * d / s ^ 2) hs hs1 hM hη hη1 (by positivity)
      (by rw [← mul_div_assoc, div_le_iff₀ hsp]; linarith) hA x
    have hsub : U ∩ A ⊆ {y ∈ A | N θ s (y - x) ≤ 2 * d / s ^ 2} := by
      intro y hy
      refine ⟨hy.2, (N_le_norm θ s hs hs1 _).trans ?_⟩
      gcongr
      exact hdist y hy.1
    rw [Measure.restrict_eq_self _
      (show {y ∈ A | N θ s (y - x) ≤ 2 * d / s ^ 2} ⊆ E from fun y hy => hAE hy.1)] at hc
    have h2 := (measure_mono hsub).trans hc
    calc 2 * μH[1] (U ∩ A) ≤ ENNReal.ofReal 2 *
          ENNReal.ofReal (1200000 * (M * η) * s ^ 2 * (2 * d / s ^ 2)) := by
          rw [ENNReal.ofReal_ofNat]; gcongr
      _ = ENNReal.ofReal (4800000 * (M * η) * d) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; field_simp; ring
      _ ≤ ediam U := by
          rw [hdU]; apply ENNReal.ofReal_le_ofReal; nlinarith
  have h1 := key A
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply_self] at h1
  have hfin : μH[1] A ≠ ∞ := ((measure_mono hAE).trans_lt hEfin).ne
  by_contra hne
  have : μH[1] A < 2 * μH[1] A := by
    rw [two_mul]; exact ENNReal.lt_add_right hfin hne
  exact absurd h1 (not_le.2 this)

/-! ### Fibres and densities of the push-forward -/

/-- grid cell of side `1/(n+1)` containing `x` -/
noncomputable def cell (n : ℕ) (x : E3) : Fin 3 → ℤ := fun j => ⌊((n : ℝ) + 1) * x j⌋

lemma cell_meas (n : ℕ) : Measurable (cell n) := by
  refine Measurable.of_eval fun j => ?_
  refine Int.measurable_floor.comp ?_
  have : Continuous fun x : E3 => ((n : ℝ) + 1) * x j := by fun_prop
  exact this.measurable

lemma cell_sep (x y : E3) (h : x ≠ y) : ∀ᶠ n in atTop, cell n x ≠ cell n y := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
    by_contra hc
    push Not at hc
    exact h (PiLp.ext hc)
  have hp : 0 < |x j - y j| := abs_pos.2 (sub_ne_zero.2 hj)
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (1 / |x j - y j|)
  filter_upwards [eventually_ge_atTop n₀] with n hn heq
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun heq j)
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0:ℝ) < n + 1)] at h1
  rw [div_lt_iff₀ hp] at hn₀
  have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

lemma fibre_null (E : Set E3) (hEfin : μH[1] E < ∞) (f : E3 → ℝ) (C : ℝ≥0)
    (hf : LipschitzWith C f) :
    volume {t : ℝ | {x ∈ E | f x = t}.Infinite} = 0 := by
  let G : ℕ → (Fin 3 → ℤ) → Set ℝ := fun n i => toMeasurable volume (f '' (cell n ⁻¹' {i} ∩ E))
  let F : ℕ → ℝ → ℝ≥0∞ := fun n t => ∑' i, (G n i).indicator 1 t
  have hGm : ∀ n i, MeasurableSet (G n i) := fun n i => measurableSet_toMeasurable _ _
  have hFm : ∀ n, Measurable (F n) := fun n =>
    Measurable.tsum fun i => measurable_one.indicator (hGm n i)
  have hFi : ∀ n, ∫⁻ t, F n t ≤ C * μH[1] E := by
    intro n
    rw [lintegral_tsum fun i => (measurable_one.indicator (hGm n i)).aemeasurable]
    calc ∑' i, ∫⁻ t, (G n i).indicator 1 t
        ≤ ∑' i, (C : ℝ≥0∞) * (μH[1] : Measure E3).restrict E (cell n ⁻¹' {i}) := by
          refine tsum_le_tsum (fun i => ?_)
          rw [lintegral_indicator_one (hGm n i), measure_toMeasurable,
            Measure.restrict_apply (cell_meas n (measurableSet_singleton i)),
            ← hausdorffMeasure_real]
          simpa using hf.hausdorffMeasure_image_le (d := 1) zero_le_one (cell n ⁻¹' {i} ∩ E)
      _ = C * ∑' i, (μH[1] : Measure E3).restrict E (cell n ⁻¹' {i}) := ENNReal.tsum_mul_left
      _ = C * (μH[1] : Measure E3).restrict E (⋃ i, cell n ⁻¹' {i}) := by
          rw [measure_iUnion (pairwise_disjoint_fiber (cell n))
            fun i => cell_meas n (measurableSet_singleton i)]
      _ ≤ C * (μH[1] : Measure E3).restrict E univ := by
          gcongr
          exact subset_univ _
      _ = C * μH[1] E := by rw [Measure.restrict_apply_univ]
  have hlim : ∫⁻ t, liminf (fun n => F n t) atTop ≤ C * μH[1] E := by
    refine (lintegral_liminf_le hFm).trans ?_
    refine (liminf_le_liminf (Eventually.of_forall hFi)).trans ?_
    simp
  have hae : ∀ᵐ t : ℝ, liminf (fun n => F n t) atTop < ∞ :=
    ae_lt_top (Measurable.liminf hFm)
      (hlim.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hEfin)).ne
  refine measure_mono_null ?_ (ae_iff.1 hae)
  intro t ht
  simp only [mem_ofPred_eq, not_lt, top_le_iff]
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  obtain ⟨m, hm⟩ := exists_nat_ge r
  refine le_trans (by exact_mod_cast hm : (r : ℝ≥0∞) ≤ (m : ℝ≥0∞)) ?_
  obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq ht m
  have hinj : ∀ᶠ n in atTop, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → cell n x ≠ cell n y := by
    rw [Filter.eventually_all_finset]
    intro x _
    rw [Filter.eventually_all_finset]
    intro y _
    by_cases hxy : x = y
    · exact Eventually.of_forall fun n h => absurd hxy h
    · exact (cell_sep x y hxy).mono fun n hn _ => hn
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hinj] with n hn
  classical
  have hinj' : Set.InjOn (cell n) S := by
    intro x hx y hy hxy
    by_contra hne
    exact hn x hx y hy hne hxy
  calc (m : ℝ≥0∞) = ∑ i ∈ S.image (cell n), (1 : ℝ≥0∞) := by
        rw [Finset.sum_const, Finset.card_image_of_injOn hinj', hcard]; simp
    _ = ∑ i ∈ S.image (cell n), (G n i).indicator 1 t := by
        refine Finset.sum_congr rfl fun i hi => ?_
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
        have hx' := hS hx
        have : t ∈ G n (cell n x) :=
          subset_toMeasurable _ _ ⟨x, ⟨rfl, hx'.1⟩, hx'.2⟩
        rw [indicator_of_mem this]; rfl
    _ ≤ F n t := sum_le_tsum _

lemma density_bound (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ∀ᵐ t : ℝ, ∃ M : ℕ, ∀ q : ℝ, 0 < q → ν (closedBall t q) ≤ ENNReal.ofReal (M * q) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν volume, Measure.rnDeriv_lt_top ν volume]
    with t ht hfin
  set c := (ν.rnDeriv volume t).toReal + 1 with hc
  have hc0 : 0 < c := by positivity
  have hlt : ν.rnDeriv volume t < ENNReal.ofReal c := by
    rw [hc]
    nth_rewrite 1 [← ENNReal.ofReal_toReal hfin.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  have hev := ht.eventually (gt_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hev⟩ := hev
  set m := (ν univ).toReal
  have hm : ν univ = ENNReal.ofReal m := (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  obtain ⟨M, hM⟩ := exists_nat_ge (max (2 * c) (m / δ))
  refine ⟨M, fun q hq => ?_⟩
  by_cases hqδ : q < δ
  · have h1 := hev (y := q) (by rw [Real.dist_eq, sub_zero, abs_of_pos hq]; exact hqδ) hq
    rw [Real.volume_closedBall] at h1
    have h2 := (ENNReal.div_le_iff (by simpa using hq) ENNReal.ofReal_ne_top).1 h1.le
    refine h2.trans ?_
    rw [← ENNReal.ofReal_mul hc0.le]
    apply ENNReal.ofReal_le_ofReal
    have := (le_max_left _ _).trans hM
    nlinarith
  · push Not at hqδ
    refine (measure_mono (subset_univ _)).trans ?_
    rw [hm]
    apply ENNReal.ofReal_le_ofReal
    have := (le_max_right _ _).trans hM
    rw [div_le_iff₀ hδ] at this
    have hM0 : (0:ℝ) ≤ M := by positivity
    nlinarith

/-! ### The good set and Fubini -/

lemma R_sub (θ : ℝ) (v w : E3) : R θ (v - w) = R θ v - R θ w := by
  unfold R; simp; ring

lemma R_cont : Continuous fun p : ℝ × E3 => R p.1 p.2 := by
  unfold R; fun_prop

lemma R_lipschitz (θ : ℝ) : LipschitzWith 2 (R θ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, ← R_sub, dist_eq_norm]
  have h := N_le_norm θ 1 one_pos le_rfl (x - y)
  have h1 : |Fa θ 1 (x - y)| ≤ N θ 1 (x - y) := le_max_left _ _
  have h2 : Fa θ 1 (x - y) = R θ (x - y) := by unfold Fa; simp
  rw [h2] at h1
  simpa using h1.trans h

/-- good pairs (point, parameter) -/
def Z (E : Set E3) (M : ℕ) : Set (E3 × ℝ) :=
  {p | p.1 ∈ E ∧ (∀ q : ℚ, 0 < q →
      (μH[1] : Measure E3).restrict E {y | |R p.2 (y - p.1)| < q} ≤ ENNReal.ofReal (M * q)) ∧
    ∀ k : ℕ, ¬ ∃ y ∈ E, 1 / ((k : ℝ) + 1) ≤ dist y p.1 ∧ dist y p.1 ≤ 1 / ((M : ℝ) + 1) ∧
      R p.2 (y - p.1) = 0}

lemma closedC (E : Set E3) (a b : ℝ) :
    IsClosed {z : E × (E3 × ℝ) | a ≤ dist (z.1 : E3) z.2.1 ∧
      dist (z.1 : E3) z.2.1 ≤ b ∧ R z.2.2 ((z.1 : E3) - z.2.1) = 0} := by
  have c1 : Continuous fun z : E × (E3 × ℝ) => (z.1 : E3) :=
    continuous_subtype_val.comp continuous_fst
  have c2 : Continuous fun z : E × (E3 × ℝ) => z.2.1 := continuous_fst.comp continuous_snd
  have c3 : Continuous fun z : E × (E3 × ℝ) => z.2.2 := continuous_snd.comp continuous_snd
  have hdc : Continuous fun z : E × (E3 × ℝ) => dist (z.1 : E3) z.2.1 := c1.dist c2
  have hp : Continuous fun z : E × (E3 × ℝ) => (z.2.2, (z.1 : E3) - z.2.1) :=
    c3.prodMk (c1.sub c2)
  have hR : Continuous fun z : E × (E3 × ℝ) => R z.2.2 ((z.1 : E3) - z.2.1) := by
    have := Continuous.comp (g := fun p : ℝ × E3 => R p.1 p.2) R_cont hp
    simpa only [Function.comp_def] using this
  have e := ((isClosed_Ici (a := a)).preimage hdc).inter
    (((isClosed_Iic (a := b)).preimage hdc).inter ((isClosed_singleton (x := (0:ℝ))).preimage hR))
  have e2 : {z : E × (E3 × ℝ) | a ≤ dist (z.1 : E3) z.2.1 ∧
      dist (z.1 : E3) z.2.1 ≤ b ∧ R z.2.2 ((z.1 : E3) - z.2.1) = 0} =
      (fun z : E × (E3 × ℝ) => dist (z.1 : E3) z.2.1) ⁻¹' Ici a ∩
      ((fun z : E × (E3 × ℝ) => dist (z.1 : E3) z.2.1) ⁻¹' Iic b ∩
      (fun z : E × (E3 × ℝ) => R z.2.2 ((z.1 : E3) - z.2.1)) ⁻¹' {0}) := by
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ici, mem_Iic, mem_singleton_iff]
  rw [e2]
  exact e

lemma Z_meas (E : Set E3) (hE : IsCompact E) (hEfin : μH[1] E < ∞) (M : ℕ) :
    MeasurableSet (Z E M) := by
  have : IsFiniteMeasure ((μH[1] : Measure E3).restrict E) := ⟨by simpa using hEfin⟩
  have : CompactSpace E := isCompact_iff_compactSpace.1 hE
  have e : Z E M = Prod.fst ⁻¹' E ∩ ((⋂ q : ℚ, ⋂ _ : 0 < q, {p : E3 × ℝ |
      (μH[1] : Measure E3).restrict E {y | |R p.2 (y - p.1)| < q} ≤ ENNReal.ofReal (M * q)}) ∩
      ⋂ k : ℕ, {p : E3 × ℝ | ∃ y ∈ E, 1 / ((k : ℝ) + 1) ≤ dist y p.1 ∧
        dist y p.1 ≤ 1 / ((M : ℝ) + 1) ∧ R p.2 (y - p.1) = 0}ᶜ) := by
    ext p
    simp only [Z, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq, mem_preimage]
  rw [e]
  refine MeasurableSet.inter (hE.measurableSet.preimage measurable_fst) (MeasurableSet.inter ?_ ?_)
  · refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => ?_
    have hS : MeasurableSet {z : (E3 × ℝ) × E3 | |R z.1.2 (z.2 - z.1.1)| < q} := by
      apply IsOpen.measurableSet
      refine isOpen_lt ?_ continuous_const
      exact (R_cont.comp (by fun_prop : Continuous fun z : (E3 × ℝ) × E3 =>
        (z.1.2, z.2 - z.1.1))).abs
    exact measurableSet_le (measurable_measure_prodMk_left hS) measurable_const
  · refine MeasurableSet.iInter fun k => MeasurableSet.compl ?_
    apply IsClosed.measurableSet
    have hC := closedC E (1 / ((k : ℝ) + 1)) (1 / ((M : ℝ) + 1))
    convert isClosedMap_snd_of_compactSpace _ hC using 1
    ext p
    constructor
    · rintro ⟨y, hy, h⟩
      exact ⟨(⟨y, hy⟩, p), h, rfl⟩
    · rintro ⟨⟨⟨y, hy⟩, p'⟩, h, rfl⟩
      exact ⟨y, hy, h⟩

lemma Z_null (E : Set E3) (hE : IsCompact E) (hEfin : μH[1] E < ∞) (hU : PurelyUnrectifiable E)
    (M : ℕ) : ∀ᵐ θ : ℝ, (μH[1] : Measure E3).restrict E {x | (x, θ) ∈ Z E M} = 0 := by
  set μ := (μH[1] : Measure E3).restrict E with hμ
  have : IsFiniteMeasure μ := ⟨by simpa [hμ] using hEfin⟩
  have hZ := Z_meas E hE hEfin M
  set η : ℝ := 1 / (10000000 * (2 * M + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hM1 : (0:ℝ) < 2 * M + 1 := by positivity
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    have : (0:ℝ) ≤ M := by positivity
    linarith
  have hMη : (2 * M) * η ≤ 1 / 10000000 := by
    rw [hη, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hs0 : ∀ n, 0 < s n := fun n => by positivity
  have hs1 : ∀ n, s n ≤ 1 := fun n => by
    simp only [s]
    rw [div_le_one (by positivity)]
    linarith [(by positivity : (0:ℝ) ≤ n)]
  let W : ℕ → Set (E3 × ℝ) := fun n => Z E M ∩
    {p | volume (Prod.mk p ⁻¹' {z : (E3 × ℝ) × ℝ | |z.2 - z.1.2| ≤ 2 * s n ∧ (z.1.1, z.2) ∉ Z E M})
      ≤ ENNReal.ofReal (η * s n / 2)}
  have hWm : ∀ n, MeasurableSet (W n) := by
    intro n
    refine hZ.inter (measurableSet_le (measurable_measure_prodMk_left ?_) measurable_const)
    have e : {z : (E3 × ℝ) × ℝ | |z.2 - z.1.2| ≤ 2 * s n ∧ (z.1.1, z.2) ∉ Z E M} =
        {z : (E3 × ℝ) × ℝ | |z.2 - z.1.2| ≤ 2 * s n} ∩
          ((fun z : (E3 × ℝ) × ℝ => (z.1.1, z.2)) ⁻¹' Z E M)ᶜ := by
      ext z
      simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq, mem_preimage]
    rw [e]
    refine MeasurableSet.inter ?_ ?_
    · exact (isClosed_le (by fun_prop) continuous_const).measurableSet
    · exact (hZ.preimage (by fun_prop : Measurable fun z : (E3 × ℝ) × ℝ => (z.1.1, z.2))).compl
  have hWnull : ∀ n, (μ.prod volume) (W n) = 0 := by
    intro n
    rw [Measure.prod_apply_symm (hWm n)]
    refine (lintegral_congr fun θ => ?_).trans lintegral_zero
    set A : Set E3 := (fun x => (x, θ)) ⁻¹' W n with hAdef
    have hAE : A ⊆ E := fun x hx => hx.1.1
    have hAm : MeasurableSet A := (hWm n).preimage (by fun_prop)
    rw [hμ, Measure.restrict_eq_self _ hAE]
    refine core E A hU hEfin hAE hAm θ (s n) (2 * M) η (1 / ((M : ℝ) + 1)) (hs0 n) (hs1 n)
      (by positivity) hη0.le hη1 (by positivity) hMη ?_
    intro x hx
    have hx2 : volume (closedBall θ (2 * s n) \ (Prod.mk x ⁻¹' Z E M))
        ≤ ENNReal.ofReal (η * s n / 2) := by
      refine le_trans (measure_mono ?_) hx.2
      rintro t ⟨ht, htZ⟩
      exact ⟨by simpa [Real.dist_eq] using ht, htZ⟩
    have hSm : MeasurableSet (closedBall θ (2 * s n) ∩ (Prod.mk x ⁻¹' Z E M)) :=
      measurableSet_closedBall.inter (hZ.preimage (by fun_prop))
    have hpos : ENNReal.ofReal (η * s n / 2) ≠ 0 := by
      have := hs0 n
      exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    obtain ⟨K, hKs, hKc, hKv⟩ := hSm.exists_isCompact_sdiff_lt
      (μ := volume) ((measure_mono inter_subset_left).trans_lt measure_closedBall_lt_top).ne hpos
    refine ⟨K, hKc, hKs.trans inter_subset_left, ?_, ?_, ?_⟩
    · have hsub : closedBall θ (2 * s n) \ K ⊆ (closedBall θ (2 * s n) \ (Prod.mk x ⁻¹' Z E M)) ∪
          ((closedBall θ (2 * s n) ∩ (Prod.mk x ⁻¹' Z E M)) \ K) := by
        rintro t ⟨ht, htK⟩
        by_cases h : t ∈ Prod.mk x ⁻¹' Z E M
        · exact Or.inr ⟨⟨ht, h⟩, htK⟩
        · exact Or.inl ⟨ht, h⟩
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans
        ((add_le_add hx2 hKv.le).trans ?_))
      have := hs0 n
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · intro t ht w hw
      have hz := (hKs ht).2
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show w < 2 * w by linarith)
      have hq0 : (0:ℚ) < q := by exact_mod_cast hw.trans hq1
      refine (measure_mono ?_).trans ((hz.2.1 q hq0).trans (ENNReal.ofReal_le_ofReal ?_))
      · intro y hy
        exact lt_trans hy hq1
      · have : (0:ℝ) ≤ M := by positivity
        nlinarith
    · intro t ht y hy hyx hd h0
      have hz := (hKs ht).2
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.2 hyx)
      exact hz.2.2 k ⟨y, hy, hk.le, hd, h0⟩
  have hWU : (μ.prod volume) (⋃ n, W n) = 0 := measure_iUnion_null hWnull
  have h1 := Measure.measure_ae_null_of_prod_null hWU
  have hZ0 : (μ.prod volume) (Z E M) = 0 := by
    rw [Measure.measure_prod_null hZ]
    filter_upwards [h1] with x hx
    have hTm : MeasurableSet (Prod.mk x ⁻¹' Z E M) := hZ.preimage (by fun_prop)
    have hd := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hTm.compl
    have hsub : (Prod.mk x ⁻¹' Z E M) ⊆ (Prod.mk x ⁻¹' ⋃ n, W n) ∪
        {θ | ¬ Tendsto (fun r => volume ((Prod.mk x ⁻¹' Z E M)ᶜ ∩ closedBall θ r) /
          volume (closedBall θ r)) (𝓝[>] 0) (𝓝 (((Prod.mk x ⁻¹' Z E M)ᶜ).indicator 1 θ))} := by
      intro θ hθ
      by_cases ht : Tendsto (fun r => volume ((Prod.mk x ⁻¹' Z E M)ᶜ ∩ closedBall θ r) /
          volume (closedBall θ r)) (𝓝[>] 0) (𝓝 (((Prod.mk x ⁻¹' Z E M)ᶜ).indicator 1 θ))
      swap
      · exact Or.inr ht
      left
      rw [indicator_of_notMem (by simpa using hθ)] at ht
      have hsn : Tendsto (fun n => 2 * s n) atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
        · simpa [s] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
        · have := hs0 n
          simp only [mem_Ioi]; positivity
      have hev := (ht.comp hsn).eventually
        (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity : 0 < η / 8)))
      obtain ⟨n, hn⟩ := hev.exists
      have hsn0 := hs0 n
      simp only [Function.comp, Real.volume_closedBall] at hn
      have h2 := (ENNReal.div_le_iff (by simpa using hsn0) ENNReal.ofReal_ne_top).1 hn.le
      rw [← ENNReal.ofReal_mul (by positivity)] at h2
      refine mem_iUnion.2 ⟨n, hθ, ?_⟩
      refine le_trans (measure_mono ?_) (h2.trans (ENNReal.ofReal_le_ofReal (by linarith)))
      rintro t ⟨ht1, ht2⟩
      exact ⟨ht2, by simpa [Real.dist_eq] using ht1⟩
    exact measure_mono_null hsub (measure_union_null hx (ae_iff.1 hd))
  rw [Measure.prod_apply_symm hZ, lintegral_eq_zero_iff (measurable_measure_prodMk_right hZ)] at hZ0
  filter_upwards [hZ0] with θ hθ
  exact hθ

lemma main (E : Set E3) (hE : IsCompact E) (hEfin : μH[1] E < ∞) (hU : PurelyUnrectifiable E) :
    ∀ᵐ θ : ℝ, volume (R θ '' E) = 0 := by
  set μ := (μH[1] : Measure E3).restrict E with hμ
  have : IsFiniteMeasure μ := ⟨by simpa [hμ] using hEfin⟩
  filter_upwards [ae_all_iff.2 (Z_null E hE hEfin hU)] with θ hθ
  have hRm : Measurable (R θ) := (R_lipschitz θ).continuous.measurable
  have h1 := fibre_null E hEfin (R θ) 2 (R_lipschitz θ)
  have h2 := ae_iff.1 (density_bound (μ.map (R θ)))
  have h3 : ∀ M, volume (R θ '' {x | (x, θ) ∈ Z E M}) = 0 := by
    intro M
    have h4 := hθ M
    rw [Measure.restrict_eq_self _ (show {x | (x, θ) ∈ Z E M} ⊆ E from fun x hx => hx.1)] at h4
    rw [← hausdorffMeasure_real]
    refine le_antisymm ?_ zero_le
    refine ((R_lipschitz θ).hausdorffMeasure_image_le zero_le_one _).trans ?_
    rw [h4, mul_zero]
  refine measure_mono_null ?_ (measure_union_null (measure_iUnion_null h3)
    (measure_union_null h1 h2))
  rintro _ ⟨x, hx, rfl⟩
  by_cases hf : {y ∈ E | R θ y = R θ x}.Infinite
  · exact Or.inr (Or.inl hf)
  by_cases hd : ∃ M : ℕ, ∀ q : ℝ, 0 < q →
      μ.map (R θ) (closedBall (R θ x) q) ≤ ENNReal.ofReal (M * q)
  swap
  · exact Or.inr (Or.inr hd)
  left
  obtain ⟨M₁, hM₁⟩ := hd
  have hfin : {y ∈ E | R θ y = R θ x}.Finite := not_infinite.1 hf
  have hiso : ∃ M₂ : ℕ, ∀ y ∈ E, R θ y = R θ x → y ≠ x → 1 / ((M₂ : ℝ) + 1) < dist y x := by
    have hcl : IsClosed ({y ∈ E | R θ y = R θ x} \ {x}) := (hfin.sdiff).isClosed
    have hnot : x ∈ ({y ∈ E | R θ y = R θ x} \ {x})ᶜ := fun h => h.2 rfl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl x hnot
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨k, fun y hy hyR hyx => ?_⟩
    by_contra hc
    push Not at hc
    exact hball (mem_ball.2 (hc.trans_lt hk)) ⟨⟨hy, hyR⟩, hyx⟩
  obtain ⟨M₂, hM₂⟩ := hiso
  refine mem_iUnion.2 ⟨max M₁ M₂, x, ⟨hx, ?_, ?_⟩, rfl⟩
  · intro q hq
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    have h5 := hM₁ q hq'
    rw [Measure.map_apply hRm measurableSet_closedBall] at h5
    refine (measure_mono ?_).trans (h5.trans (ENNReal.ofReal_le_ofReal ?_))
    · intro y hy
      have hy' : |R θ (y - x)| < q := hy
      rw [R_sub] at hy'
      rw [mem_preimage, mem_closedBall, Real.dist_eq]
      exact hy'.le
    · gcongr
      exact le_max_left _ _
  · rintro k ⟨y, hy, hy1, hy2, hy3⟩
    dsimp only at hy1 hy2 hy3
    have hyx : y ≠ x := by
      rintro rfl
      rw [dist_self] at hy1
      have : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
      linarith
    rw [R_sub, sub_eq_zero] at hy3
    have h6 := hM₂ y hy hy3 hyx
    have h7 : 1 / (((max M₁ M₂ : ℕ) : ℝ) + 1) ≤ 1 / ((M₂ : ℝ) + 1) := by
      gcongr
      exact le_max_right _ _
    linarith

/-! ### The statement -/

theorem solution : statement := by
  intro E hE hU _ hfin
  rw [hausdorffMeasure_real]
  refine ae_restrict_of_ae ?_
  filter_upwards [main E hE hfin hU] with θ hθ
  have hρ : ∀ x, ρ θ x = (1 / √2) * R θ x := by
    intro x
    unfold ρ γ R
    rw [inner_smul_right]
    simp only [PiLp.inner_apply, Fin.sum_univ_three]
    simp
    ring
  have himg : ρ θ '' E = (fun t : ℝ => (1 / √2) * t) '' (R θ '' E) := by
    rw [image_image]
    exact image_congr fun x _ => hρ x
  have hL : LipschitzWith (Real.toNNReal (1 / √2)) fun t : ℝ => (1 / √2) * t := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, Real.coe_toNNReal _ (by positivity),
      abs_of_nonneg (by positivity : 0 ≤ 1 / √2)]
  rw [himg, ← hausdorffMeasure_real]
  rw [← hausdorffMeasure_real] at hθ
  refine le_antisymm ((hL.hausdorffMeasure_image_le zero_le_one _).trans ?_) zero_le
  rw [hθ, mul_zero]

end Problems.A2610_35502_11
