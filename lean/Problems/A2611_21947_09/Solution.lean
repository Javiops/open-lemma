import Problems.A2611_21947_09.Statement

open Set Metric Topology Filter

open scoped RealInnerProductSpace

namespace Problems.A2611_21947_09

variable {n : ℕ}

/-! ### The relation "distance at most `r`" for sets -/

/-- `K ⊆ a(L) ⊆ t + r K` for some affine bijection `a` and some translation vector `t`. -/
def Rel (K L : Set (E n)) (r : ℝ) : Prop :=
  0 < r ∧ ∃ (a : E n ≃ᵃ[ℝ] E n) (t : E n),
    K ⊆ a '' L ∧ a '' L ⊆ (fun p => t + r • p) '' K

/-- The map `p ↦ t + r p` as an affine bijection. -/
noncomputable def scal (t : E n) (r : ℝ) (hr : r ≠ 0) : E n ≃ᵃ[ℝ] E n :=
  (LinearEquiv.smulOfNeZero ℝ (E n) r hr).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (E n) t)

lemma scal_apply (t : E n) (r : ℝ) (hr : r ≠ 0) (p : E n) : scal t r hr p = t + r • p := by
  simp [scal]

lemma affine_smul (a : E n →ᵃ[ℝ] E n) (t p : E n) (r : ℝ) :
    a (t + r • p) = (a t - r • a 0) + r • a p := by
  have h1 := a.map_vadd (0 : E n) (t + r • p)
  have h2 := a.map_vadd (0 : E n) t
  have h3 := a.map_vadd (0 : E n) p
  simp only [vadd_eq_add, add_zero, map_add, map_smul] at h1 h2 h3
  rw [h1, h2, h3]; module

lemma Rel.trans {K L M : Set (E n)} {r s : ℝ} (h1 : Rel K L r) (h2 : Rel L M s) :
    Rel K M (r * s) := by
  obtain ⟨hr, a, t, h1a, h1b⟩ := h1
  obtain ⟨hs, b, u, h2a, h2b⟩ := h2
  refine ⟨mul_pos hr hs, b.trans a, a u - s • a 0 + s • t, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := h1a hx
    obtain ⟨z, hz, rfl⟩ := h2a hy
    exact ⟨z, hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, hyz⟩ := h2b ⟨z, hz, rfl⟩
    obtain ⟨x, hx, hxy⟩ := h1b ⟨y, hy, rfl⟩
    refine ⟨x, hx, ?_⟩
    have := affine_smul (a : E n →ᵃ[ℝ] E n) u y s
    simp only [AffineEquiv.coe_toAffineMap] at this
    change _ = a (b z)
    rw [← hyz]
    change _ = a (u + s • y)
    rw [this, ← hxy]
    simp only
    module

lemma Rel.symm {K L : Set (E n)} {r : ℝ} (h : Rel K L r) : Rel L K r := by
  obtain ⟨hr, a, t, h1, h2⟩ := h
  refine ⟨hr, (scal t r hr.ne').trans a.symm, a.symm t - r • a.symm 0, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := h2 ⟨x, hx, rfl⟩
    refine ⟨y, hy, ?_⟩
    simp only [AffineEquiv.trans_apply, scal_apply]
    simp only at hxy
    rw [hxy]; simp
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := h1 hx
    refine ⟨y, hy, ?_⟩
    have := affine_smul (a.symm : E n →ᵃ[ℝ] E n) t (a y) r
    simp only [AffineEquiv.coe_toAffineMap] at this
    simp only [AffineEquiv.trans_apply, scal_apply]
    rw [this]; simp

lemma Rel.mono {K L : Set (E n)} (hK : Convex ℝ K) (hne : K.Nonempty) {r s : ℝ}
    (h : Rel K L r) (hrs : r ≤ s) : Rel K L s := by
  obtain ⟨hr, a, t, h1, h2⟩ := h
  obtain ⟨k, hk⟩ := hne
  have hs : 0 < s := hr.trans_le hrs
  refine ⟨hs, a, t - (s - r) • k, h1, ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := h2 hx
  refine ⟨(r / s) • y + ((s - r) / s) • k, hK hy hk (by positivity)
    (div_nonneg (by linarith) hs.le) (by field_simp; ring), ?_⟩
  simp only [smul_add, smul_smul]
  rw [mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hs.ne']
  module

/-- Images under affine bijections are at distance one. -/
lemma Rel.image (L : Set (E n)) (a : E n ≃ᵃ[ℝ] E n) : Rel (a '' L) L 1 :=
  ⟨one_pos, a, 0, subset_rfl, fun x hx => ⟨x, hx, by simp⟩⟩

lemma dBM_le {K L : Body n} {r : ℝ} (hr : 1 < r) (h : Rel L.carrier K.carrier r) :
    dBM K L ≤ ENNReal.ofReal r := by
  obtain ⟨h0, a, t, h1, h2⟩ := h
  refine iInf_le_of_le a (iInf_le_of_le ((1 - r)⁻¹ • t) (iInf_le_of_le r
    (iInf_le_of_le h0 (iInf_le_of_le ⟨h1, ?_⟩ le_rfl))))
  intro x hx
  obtain ⟨y, hy, rfl⟩ := h2 hx
  refine ⟨y, hy, ?_⟩
  have h3 : (1 - r) ≠ 0 := by linarith
  rw [AffineMap.homothety_apply]
  simp only [vsub_eq_sub, vadd_eq_add]
  have : t = (1 - r) • ((1 - r)⁻¹ • t) := by rw [smul_smul, mul_inv_cancel₀ h3, one_smul]
  conv_rhs => rw [this]
  module

/-! ### Separation -/

/-- Separation by a unit vector. -/
lemma exists_unit_sep {D : Set (E n)} (hc : Convex ℝ D) (hcl : IsClosed D) (hne : D.Nonempty)
    {y : E n} (hy : y ∉ D) : ∃ x : E n, ‖x‖ = 1 ∧ ∀ p ∈ D, ⟪x, p⟫ < ⟪x, y⟫ := by
  obtain ⟨f, s, h1, h2⟩ := geometric_hahn_banach_closed_point hc hcl hy
  obtain ⟨p0, hp0⟩ := hne
  set w := (InnerProductSpace.toDual ℝ (E n)).symm f with hw
  have hf : ∀ z, f z = ⟪w, z⟫ := fun z => by
    rw [hw, InnerProductSpace.toDual_symm_apply]
  have hw0 : w ≠ 0 := by
    intro h
    have := (h1 p0 hp0).trans h2
    rw [hf, hf, h] at this; simp at this
  refine ⟨‖w‖⁻¹ • w, by simp [norm_smul, hw0], fun p hp => ?_⟩
  have := (h1 p hp).trans h2
  rw [hf, hf] at this
  rw [real_inner_smul_left, real_inner_smul_left]
  exact mul_lt_mul_of_pos_left this (by positivity)

lemma subset_of_support {K D : Set (E n)} (hc : Convex ℝ D) (hcl : IsClosed D) (hne : D.Nonempty)
    (h : ∀ x : E n, ‖x‖ = 1 → ∀ y ∈ K, ∃ p ∈ D, ⟪x, y⟫ ≤ ⟪x, p⟫) : K ⊆ D := by
  intro y hy
  by_contra hyD
  obtain ⟨x, hx, h2⟩ := exists_unit_sep hc hcl hne hyD
  obtain ⟨p, hp, h3⟩ := h x hx y hy
  exact absurd (h2 p hp) (not_lt.mpr h3)

/-! ### Compactness helpers -/

lemma uniform_pos {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsCompact S) {f g : X → ℝ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) (h : ∀ x ∈ S, 0 < f x ∨ 0 < g x) :
    ∃ γ > 0, ∀ x ∈ S, γ ≤ f x ∨ γ ≤ g x := by
  obtain ⟨γ, h0, h1⟩ := hS.exists_forall_le' (a := (0 : ℝ)) (hf.sup hg)
    (fun x hx => lt_sup_iff.mpr (h x hx))
  exact ⟨γ, h0, fun x hx => le_sup_iff.mp (h1 x hx)⟩

lemma contract {C : Set (E n)} (hC : IsCompact C) (hB : C ⊆ closedBall 0 1)
    (A : E n →ₗ[ℝ] E n) (b : E n) (h : ∀ u ∈ C, ‖u‖ = 1 → ⟪A u + b, u⟫ < 0) :
    ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ p ∈ C, ‖p + δ • (A p + b)‖ ≤ 1 := by
  have cA : Continuous A := A.continuous_of_finiteDimensional
  obtain ⟨γ, hγ, h1⟩ := uniform_pos hC (f := fun p => 1 - ‖p‖ ^ 2)
    (g := fun p => - ⟪A p + b, p⟫) (by fun_prop) (by fun_prop) (by
      intro p hp
      have hp1 : ‖p‖ ≤ 1 := by simpa using hB hp
      rcases hp1.lt_or_eq with h2 | h2
      · left; nlinarith [norm_nonneg p]
      · right; have := h p hp h2; linarith)
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn (f := fun p => A p + b) (by fun_prop)
  have hM' : ∀ p ∈ C, ‖A p + b‖ ≤ |M| + 1 := fun p hp => (hM p hp).trans
    ((le_abs_self M).trans (by linarith))
  set N := |M| + 1 with hN
  have hN1 : 1 ≤ N := by have := abs_nonneg M; linarith
  refine ⟨min 1 (γ / (4 * N ^ 2)), by positivity, fun δ hδ hδ' p hp => ?_⟩
  have hd1 : δ ≤ 1 := hδ'.trans (min_le_left _ _)
  have hd2 : δ * (4 * N ^ 2) ≤ γ := by
    have := hδ'.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have hp1 : ‖p‖ ≤ 1 := by simpa using hB hp
  have hq := hM' p hp
  have hexp : ‖p + δ • (A p + b)‖ ^ 2
      = ‖p‖ ^ 2 + 2 * δ * ⟪A p + b, p⟫ + δ ^ 2 * ‖A p + b‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, real_inner_comm]
    simp; ring
  have hq2 : ‖A p + b‖ ^ 2 ≤ N ^ 2 := by gcongr
  have hin : ⟪A p + b, p⟫ ≤ N := by
    have := real_inner_le_norm (A p + b) p
    nlinarith [norm_nonneg p, norm_nonneg (A p + b)]
  have key : ‖p + δ • (A p + b)‖ ^ 2 ≤ 1 := by
    rw [hexp]
    have e1 : δ ^ 2 * ‖A p + b‖ ^ 2 ≤ δ * (γ / 4) := by
      calc δ ^ 2 * ‖A p + b‖ ^ 2 ≤ δ ^ 2 * N ^ 2 := by gcongr
        _ = δ * (δ * N ^ 2) := by ring
        _ ≤ δ * (γ / 4) := by gcongr; linarith
    rcases h1 p hp with h2 | h2
    · have e2 : δ * ⟪A p + b, p⟫ ≤ δ * N := by gcongr
      have e3 : δ * N ≤ δ * N ^ 2 := by gcongr; nlinarith
      have e4 : δ * (γ / 4) ≤ γ / 4 := by nlinarith
      linarith
    · have : δ * ⟪A p + b, p⟫ ≤ δ * (-γ) := by gcongr; linarith
      have h7 : ‖p‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hp1
      nlinarith [mul_pos hδ hγ]
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp key

/-! ### The position of maximal volume inside the unit ball -/

/-- `C` is a compact convex subset of the unit ball, and no affine image of `C` inside the unit
ball has larger volume. -/
structure Low (C : Set (E n)) : Prop where
  cvx : Convex ℝ C
  cpt : IsCompact C
  sub : C ⊆ closedBall 0 1
  max : ∀ (A : E n →L[ℝ] E n) (b : E n), (∀ p ∈ C, ‖A p + b‖ ≤ 1) → |A.det| ≤ 1

lemma exists_low {L : Set (E n)} (hc : Convex ℝ L) (hK : IsCompact L)
    (hi : (interior L).Nonempty) : ∃ a : E n ≃ᵃ[ℝ] E n, Low (a '' L) := by
  obtain ⟨p0, hp0⟩ := hi
  obtain ⟨r, hr, hrL⟩ := Metric.isOpen_iff.mp isOpen_interior p0 hp0
  have hrL' : ball p0 r ⊆ L := hrL.trans interior_subset
  set S : Set ((E n →L[ℝ] E n) × E n) := {z | ∀ p ∈ L, ‖z.1 p + z.2‖ ≤ 1} with hS
  have hScl : IsClosed S := by
    have : S = ⋂ p ∈ L, {z | ‖z.1 p + z.2‖ ≤ 1} := by ext; simp [hS]
    rw [this]
    refine isClosed_biInter fun p _ => isClosed_le (by fun_prop) continuous_const
  have hSb : S ⊆ closedBall 0 (4 / r) ×ˢ closedBall 0 (1 + 4 / r * ‖p0‖) := by
    rintro ⟨A, b⟩ hz
    have hp0L : p0 ∈ L := interior_subset hp0
    have hA : ‖A‖ ≤ 4 / r := by
      refine A.opNorm_le_of_shell (ε := r) hr (by positivity) (c := 2) (by norm_num) ?_
      intro v hv1 hv2
      have h1 := hz (p0 + v) (hrL' (by simpa using hv2))
      have h2 := hz p0 hp0L
      simp only [map_add] at h1 h2
      have h3 : A v = (A p0 + A v + b) - (A p0 + b) := by abel
      have h4 : ‖A v‖ ≤ 2 := by
        rw [h3]; exact (norm_sub_le _ _).trans (by linarith)
      have h5 : r / 2 ≤ ‖v‖ := by simpa using hv1
      calc ‖A v‖ ≤ 2 := h4
        _ = 4 / r * (r / 2) := by field_simp; norm_num
        _ ≤ _ := by gcongr
    refine ⟨by simpa using hA, ?_⟩
    have h2 := hz p0 hp0L
    simp only at h2
    have h3 : b = (A p0 + b) - A p0 := by abel
    simp only [mem_closedBall, dist_zero_right]
    rw [h3]
    refine (norm_sub_le _ _).trans ?_
    have := (A.le_opNorm p0).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg p0))
    linarith
  have : ProperSpace (E n →L[ℝ] E n) := FiniteDimensional.proper ℝ _
  have hSK : IsCompact S :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).of_isClosed_subset hScl hSb
  have hdc : Continuous fun z : (E n →L[ℝ] E n) × E n => |z.1.det| :=
    (ContinuousLinearMap.continuous_det.comp continuous_fst).abs
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hR1 : 0 < |R| + 1 := by positivity
  have hin : (((|R| + 1)⁻¹ • ContinuousLinearMap.id ℝ (E n)), (0 : E n)) ∈ S := by
    intro p hp
    have := (hR p hp).trans (le_abs_self R)
    simp only [smul_apply, ContinuousLinearMap.id_apply, add_zero, norm_smul,
      norm_inv, Real.norm_eq_abs, abs_of_pos hR1]
    rw [inv_mul_le_iff₀ hR1]; linarith
  obtain ⟨⟨A0, b0⟩, h0S, h0m⟩ := hSK.exists_isMaxOn ⟨_, hin⟩ hdc.continuousOn
  have hpos : 0 < |A0.det| := by
    have h1 := h0m hin
    simp only [mem_ofPred_eq] at h1
    refine lt_of_lt_of_le ?_ h1
    rw [abs_pos]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.coe_id, LinearMap.det_smul, LinearMap.det_id]
    positivity
  have hdet : A0.det ≠ 0 := abs_pos.mp hpos
  let e := A0.toContinuousLinearEquivOfDetNeZero hdet
  let a : E n ≃ᵃ[ℝ] E n := e.toLinearEquiv.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (E n) b0)
  have ha : ∀ p, a p = A0 p + b0 := by
    intro p
    simp [a, e, add_comm]
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · exact hc.affine_image (a : E n →ᵃ[ℝ] E n)
  · exact hK.image a.continuous_of_finiteDimensional
  · rintro _ ⟨p, hp, rfl⟩
    rw [ha]; simpa using h0S p hp
  · intro M c hM
    have hm : (M.comp A0, M b0 + c) ∈ S := by
      intro p hp
      have := hM _ ⟨p, hp, rfl⟩
      rw [ha, map_add] at this
      simpa [add_assoc] using this
    have h1 := h0m hm
    simp only [mem_ofPred_eq] at h1
    have h2 : (M.comp A0).det = M.det * A0.det := by
      simp [ContinuousLinearMap.det, LinearMap.det_comp]
    rw [h2, abs_mul] at h1
    exact le_of_mul_le_mul_right (by linarith) hpos

lemma Low.weak {C : Set (E n)} (h : Low C) (M : Matrix (Fin n) (Fin n) ℝ) (b : E n)
    (hM : 0 < M.trace) : ∃ u ∈ C, ‖u‖ = 1 ∧ 0 ≤ ⟪Matrix.toEuclideanLin M u + b, u⟫ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨δ₀, hδ₀, h1⟩ := contract h.cpt h.sub (Matrix.toEuclideanLin M) b hcon
  set P := (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C)).divX.divX
    with hP
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < M.trace + P.eval δ * δ := by
    have hc : Continuous fun δ : ℝ => M.trace + P.eval δ * δ := by fun_prop
    have := hc.tendsto 0
    simp only [mul_zero, add_zero] at this
    exact (this.eventually (lt_mem_nhds hM)).filter_mono nhdsWithin_le_nhds
  have hev2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ δ₀ :=
    (ge_mem_nhds hδ₀).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, ⟨h2, h3⟩, h4⟩ := ((hev.and hev2).and self_mem_nhdsWithin).exists
  have h4 : 0 < δ := h4
  have h5 := h.max (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (1 + δ • M))) (δ • b) (by
    intro p hp
    have := h1 δ h4 h3 p hp
    simpa [smul_add, add_assoc] using this)
  have h6 : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (1 + δ • M))).det
      = (1 + δ • M).det := by
    rw [ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  rw [h6, Matrix.det_one_add_smul] at h5
  have h7 := (le_abs_self _).trans h5
  nlinarith [mul_pos h4 h2]

lemma compact_hull {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {s : Set V} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  have : convexHull ℝ s = ⋃ k ∈ Finset.range (Module.finrank ℝ V + 2),
      (fun z : (Fin k → ℝ) × (Fin k → V) => ∑ i, z.1 i • z.2 i) ''
        (stdSimplex ℝ (Fin k) ×ˢ Set.univ.pi fun _ => s) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨ι, _, z, w, hz, hai, hw, hw1, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hc := hai.card_le_finrank_succ
      have hc2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ V :=
        Submodule.finrank_le _
      let e := Fintype.equivFin ι
      simp only [mem_iUnion]
      refine ⟨Fintype.card ι, by simp; omega, (w ∘ e.symm, z ∘ e.symm),
        ⟨⟨fun i => (hw _).le, ?_⟩, fun i _ => hz ⟨_, rfl⟩⟩, ?_⟩
      · rw [← hw1]; exact Equiv.sum_comp e.symm w
      · rw [← hx]; exact Equiv.sum_comp e.symm fun i => w i • z i
    · simp only [iUnion_subset_iff]
      rintro k _ _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw.1 i) hw.2
        fun i _ => subset_convexHull ℝ s (hz i (mem_univ i))
  rw [this]
  refine Finset.isCompact_biUnion _ fun k _ => ?_
  exact ((isCompact_stdSimplex ℝ _).prod (isCompact_univ_pi fun _ => hs)).image (by fun_prop)

/-- John's decomposition of the identity, in integrated form. -/
def Dec (C : Set (E n)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (u : ι → E n), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
    (∀ i, u i ∈ C ∧ ‖u i‖ = 1) ∧ ∀ x : E n, ∑ i, w i * ⟪x, u i⟫ = 0 ∧
      ∑ i, w i * ⟪x, u i⟫ ^ 2 = ‖x‖ ^ 2 / n

/-- The point `(u uᵀ, u)`. -/
def Phi (u : E n) : (Fin n × Fin n → ℝ) × (Fin n → ℝ) := (fun q => u q.1 * u q.2, fun i => u i)

lemma Low.dec {C : Set (E n)} (h : Low C) (hn : 0 < n) : Dec C := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set S : Set (E n) := C ∩ sphere 0 1 with hS
  have hSc : IsCompact S := h.cpt.inter_right isClosed_sphere
  have cPhi : Continuous (Phi (n := n)) := by unfold Phi; fun_prop
  set τ : (Fin n × Fin n → ℝ) × (Fin n → ℝ) := (fun q => if q.1 = q.2 then 1 / (n : ℝ) else 0, 0)
    with hτ
  have hmem : τ ∈ convexHull ℝ (Phi '' S) := by
    by_contra hcon
    obtain ⟨f, s, h1, h2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
      (compact_hull (hSc.image cPhi)).isClosed hcon
    set M : Matrix (Fin n) (Fin n) ℝ := fun i j => f (fun q => if (i, j) = q then 1 else 0, 0)
      with hMdef
    set b : E n := WithLp.toLp 2 (fun i => f (0, fun j => if i = j then 1 else 0)) with hb
    have hf : ∀ z, f z = ∑ i, ∑ j, z.1 (i, j) * M i j + ∑ i, z.2 i * b i := by
      rintro ⟨x, y⟩
      have e1 : f (x, y) = f (x, 0) + f (0, y) := by rw [← map_add]; simp
      have e2 := LinearMap.pi_apply_eq_sum_univ
        ((f : _ →ₗ[ℝ] ℝ).comp (LinearMap.inl ℝ (Fin n × Fin n → ℝ) (Fin n → ℝ))) x
      have e3 := LinearMap.pi_apply_eq_sum_univ
        ((f : _ →ₗ[ℝ] ℝ).comp (LinearMap.inr ℝ (Fin n × Fin n → ℝ) (Fin n → ℝ))) y
      simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
        ContinuousLinearMap.coe_coe, smul_eq_mul] at e2 e3
      rw [e1, e2, e3, Fintype.sum_prod_type]
    have hq : ∀ u : E n, ⟪Matrix.toEuclideanLin M u + b, u⟫ = f (Phi u) := by
      intro u
      rw [hf, inner_add_left]
      simp only [PiLp.inner_apply, Phi, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        RCLike.inner_apply, conj_trivial]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have ht : f τ = M.trace / n := by
      rw [hf]
      simp [hτ, Matrix.trace, Finset.mul_sum, div_eq_inv_mul]
    have htr : 0 < (M - s • (1 : Matrix (Fin n) (Fin n) ℝ)).trace := by
      rw [ht, lt_div_iff₀ hn'] at h2
      simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul]
      linarith
    obtain ⟨u, huC, hu1, hu⟩ := h.weak _ b htr
    have h3 : f (Phi u) < s := h1 _ (subset_convexHull ℝ _ ⟨u, ⟨huC, by simpa using hu1⟩, rfl⟩)
    have h4 : ⟪Matrix.toEuclideanLin (M - s • (1 : Matrix (Fin n) (Fin n) ℝ)) u + b, u⟫
        = f (Phi u) - s := by
      rw [← hq]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, inner_add_left,
        inner_sub_left, real_inner_smul_left]
      have : Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) u = u := by simp
      rw [this, real_inner_self_eq_norm_sq, hu1]; ring
    linarith
  obtain ⟨ι, hι, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hmem
  choose u hu hzu using hz
  refine ⟨ι, hι, w, u, hw0, hw1, fun i => ⟨(hu i).1, by simpa using (hu i).2⟩, fun x => ?_⟩
  have h1 : ∀ i j, ∑ k, w k * (u k i * u k j) = if i = j then 1 / (n : ℝ) else 0 := by
    intro i j
    have := congrFun (congrArg Prod.fst hsum) (i, j)
    simpa [← hzu, Phi, hτ, Finset.sum_apply, Prod.fst_sum] using this
  have h2 : ∀ i, ∑ k, w k * u k i = 0 := by
    intro i
    have := congrFun (congrArg Prod.snd hsum) i
    simpa [← hzu, Phi, hτ, Finset.sum_apply, Prod.snd_sum] using this
  have hin : ∀ k, ⟪x, u k⟫ = ∑ i, x i * u k i := by
    intro k
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ => by ring
  constructor
  · simp only [hin, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ∑ k, w k * (x i * u k i) = x i * ∑ k, w k * u k i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, h2, mul_zero]
  · have e : ∀ k, w k * ⟪x, u k⟫ ^ 2 = ∑ i, ∑ j, x i * x j * (w k * (u k i * u k j)) := by
      intro k
      rw [hin, sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e]
    rw [Finset.sum_comm]
    have : ∀ i, ∑ k, ∑ j, x i * x j * (w k * (u k i * u k j)) = x i ^ 2 / n := by
      intro i
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, h1]
      simp; ring
    simp only [this]
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_div]
    simp

/-! ### Consequences of the decomposition -/

lemma Dec.height {C : Set (E n)} (h : Dec C) (hB : C ⊆ closedBall 0 1) {x : E n} (hx : ‖x‖ = 1)
    {c : ℝ} (hc : ∀ p ∈ C, ⟪x, p⟫ ≤ c) : 1 / (n : ℝ) ≤ c := by
  obtain ⟨ι, _, w, u, hw0, hw1, hu, hxx⟩ := h
  obtain ⟨h1, h2⟩ := hxx x
  have h3 : 0 ≤ ∑ i, w i * ((c - ⟪x, u i⟫) * (⟪x, u i⟫ + 1)) := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (mul_nonneg ?_ ?_)
    · linarith [hc _ (hu i).1]
    · have := abs_le.mp (show |⟪x, u i⟫| ≤ 1 from
        (abs_real_inner_le_norm x (u i)).trans (by rw [hx, (hu i).2]; norm_num))
      linarith [this.1]
  have h4 : ∑ i, w i * ((c - ⟪x, u i⟫) * (⟪x, u i⟫ + 1))
      = c * ∑ i, w i + (c - 1) * ∑ i, w i * ⟪x, u i⟫ - ∑ i, w i * ⟪x, u i⟫ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h4, h1, h2, hw1, hx] at h3
  linarith

/-- `v` is a "bad" contact point: a unit vector for which `C` reaches only to height `1/n`
in the direction `-v`. -/
def Bad (C : Set (E n)) (v : E n) : Prop := ‖v‖ = 1 ∧ ∀ p ∈ C, -(1 / (n : ℝ)) ≤ ⟪v, p⟫

lemma Dec.bad {C : Set (E n)} (h : Dec C) (hn : 0 < n) {v : E n} (hv : Bad C v) :
    v ∈ C ∧ ∀ v', Bad C v' → v' ≠ v → ⟪v', v⟫ = -(1 / (n : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨ι, _, w, u, hw0, hw1, hu, hxx⟩ := h
  have key : ∀ v, Bad C v → ∀ i, w i ≠ 0 → ⟪v, u i⟫ = -(1 / (n : ℝ)) ∨ v = u i := by
    intro v hv
    obtain ⟨h1, h2⟩ := hxx v
    have hpos : ∀ i ∈ Finset.univ, 0 ≤ w i * ((⟪v, u i⟫ + 1 / n) * (1 - ⟪v, u i⟫)) := by
      refine fun i _ => mul_nonneg (hw0 i) (mul_nonneg ?_ ?_)
      · linarith [hv.2 _ (hu i).1]
      · have := real_inner_le_norm v (u i)
        rw [hv.1, (hu i).2] at this; linarith
    have h4 : ∑ i, w i * ((⟪v, u i⟫ + 1 / n) * (1 - ⟪v, u i⟫)) = 0 := by
      have : ∑ i, w i * ((⟪v, u i⟫ + 1 / n) * (1 - ⟪v, u i⟫))
        = 1 / n * ∑ i, w i + (1 - 1 / n) * ∑ i, w i * ⟪v, u i⟫ - ∑ i, w i * ⟪v, u i⟫ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, h1, h2, hw1, hv.1]; ring
    rw [Finset.sum_eq_zero_iff_of_nonneg hpos] at h4
    intro i hi
    rcases mul_eq_zero.mp ((mul_eq_zero.mp (h4 i (Finset.mem_univ i))).resolve_left hi) with h | h
    · left; linarith
    · right
      exact (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hv.1 (hu i).2).mp (by linarith)
  have hex : ∃ i, w i ≠ 0 ∧ v = u i := by
    by_contra hcon
    push Not at hcon
    have h1 := (hxx v).1
    have : ∑ i, w i * ⟪v, u i⟫ = -(1 / (n : ℝ)) * ∑ i, w i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : w i = 0
      · simp [hi]
      · rw [(key v hv i hi).resolve_right (hcon i hi)]; ring
    rw [this, hw1] at h1
    have : 0 < 1 / (n : ℝ) := by positivity
    linarith
  obtain ⟨i, hi, rfl⟩ := hex
  exact ⟨(hu i).1, fun v' hv' hne => (key v' hv' i hi).resolve_right hne⟩

lemma Dec.nonempty {C : Set (E n)} (h : Dec C) : C.Nonempty := by
  obtain ⟨ι, _, w, u, hw0, hw1, hu, -⟩ := h
  by_contra hcon
  have : IsEmpty ι := ⟨fun i => hcon ⟨_, (hu i).1⟩⟩
  simp at hw1

/-- The support function of `C`. -/
noncomputable def supp (C : Set (E n)) (x : E n) : ℝ := sSup ((fun p => ⟪x, p⟫) '' C)

lemma supp_cont {C : Set (E n)} (hC : IsCompact C) : Continuous (supp C) :=
  hC.continuous_sSup (f := fun x p => ⟪x, p⟫) (by fun_prop)

lemma supp_spec {C : Set (E n)} (hC : IsCompact C) (hne : C.Nonempty) (x : E n) :
    (∃ p ∈ C, ⟪x, p⟫ = supp C x) ∧ ∀ p ∈ C, ⟪x, p⟫ ≤ supp C x := by
  have hK : IsCompact ((fun p => ⟪x, p⟫) '' C) := hC.image (by fun_prop)
  exact ⟨hK.sSup_mem (hne.image _), fun p hp => le_csSup hK.bddAbove ⟨p, hp, rfl⟩⟩

lemma Low.ball {C : Set (E n)} (h : Low C) (hn : 0 < n) : closedBall 0 (1 / (n : ℝ)) ⊆ C := by
  have hd := h.dec hn
  refine subset_of_support h.cvx h.cpt.isClosed hd.nonempty fun x hx y hy => ?_
  obtain ⟨⟨p, hp, hp1⟩, h2⟩ := supp_spec h.cpt hd.nonempty x
  refine ⟨p, hp, ?_⟩
  rw [hp1]
  refine le_trans ?_ (hd.height h.sub hx h2)
  have := real_inner_le_norm x y
  rw [hx, one_mul] at this
  exact this.trans (by simpa using hy)

set_option maxHeartbeats 1000000 in
/-- The key perturbation lemma.  If some unit vector `e` satisfies
`1/3 + ⟪e, v⟫ ^ 2 < - n ⟪e, v⟫` for all bad contact points `v`, then `C` can be moved slightly so
that the distance to `K` becomes smaller than `n`, for every `K ⊇ B` whose support function exceeds
`1` only where it is well below `n` times that of `C`. -/
lemma Low.perturb {C K : Set (E n)} (h : Low C) (hn : 0 < n) (hK : closedBall 0 1 ⊆ K)
    {e : E n} (he : ‖e‖ = 1) (hbad : ∀ v, Bad C v → 1 / 3 + ⟪e, v⟫ ^ 2 < -(n * ⟪e, v⟫))
    {μ : ℝ} (hμ : 0 < μ) (hKC : ∀ x : E n, ‖x‖ = 1 → (∀ y ∈ K, ⟪x, y⟫ ≤ 1) ∨
      ∃ p ∈ C, ∀ y ∈ K, ⟪x, y⟫ ≤ n * ⟪x, p⟫ - μ) : ∃ ρ < (n : ℝ), Rel K C ρ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd := h.dec hn
  have hne := hd.nonempty
  let A : E n →ₗ[ℝ] E n :=
    -(((innerSL ℝ e : E n →L[ℝ] ℝ) : E n →ₗ[ℝ] ℝ).smulRight e + (1 / 3 : ℝ) • LinearMap.id)
  have hA : ∀ p, A p = -(⟪e, p⟫ • e + (1 / 3 : ℝ) • p) := fun p => by simp [A]
  have hAn : ∀ p, ‖A p‖ ≤ 4 / 3 * ‖p‖ := by
    intro p
    rw [hA, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, he]
    have := norm_inner_le_norm (𝕜 := ℝ) e p
    rw [he] at this
    have h3 : ‖(1 / 3 : ℝ)‖ = 1 / 3 := by norm_num
    rw [h3]; linarith
  have hAb : ∀ p ∈ C, ‖A p + e‖ ≤ 3 := by
    intro p hp
    have hp1 : ‖p‖ ≤ 1 := by simpa using h.sub hp
    refine (norm_add_le _ _).trans ?_
    have := hAn p
    rw [he]; linarith
  have hAin : ∀ x p, ⟪x, A p⟫ = -(⟪e, p⟫ * ⟪e, x⟫ + 1 / 3 * ⟪x, p⟫) := by
    intro x p
    rw [hA, inner_neg_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm e x]
  obtain ⟨δ₀, hδ₀, hcon⟩ := contract h.cpt h.sub A e (by
    intro u _ hu
    rw [real_inner_comm, inner_add_right, hAin, real_inner_self_eq_norm_sq, hu, real_inner_comm e u]
    nlinarith [sq_nonneg (⟪e, u⟫ - 1 / 2)])
  -- the two functions on the sphere
  obtain ⟨γ, hγ, hsph⟩ := uniform_pos (isCompact_sphere (0 : E n) 1)
    (f := fun x => n * supp C x - 1) (g := fun x => n * ⟪e, x⟫ - (⟪e, x⟫ ^ 2 + 1 / 3))
    (by have := supp_cont h.cpt; fun_prop) (by fun_prop) (by
      intro x hx
      have hx : ‖x‖ = 1 := by simpa using hx
      have h2 := (supp_spec h.cpt hne x).2
      have h3 := hd.height h.sub hx h2
      rw [div_le_iff₀ hn'] at h3
      by_cases h4 : 0 < n * supp C x - 1
      · exact Or.inl h4
      · right
        have h5 : supp C x ≤ 1 / n := by rw [le_div_iff₀ hn']; linarith
        have := hbad (-x) ⟨by simpa using hx, fun p hp => by
          rw [inner_neg_left]; linarith [h2 p hp]⟩
        rw [inner_neg_right] at this
        nlinarith)
  set m := min γ μ with hm
  have hm0 : 0 < m := lt_min hγ hμ
  set δ := min (min δ₀ (1 / 2)) (m / (6 * n)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ * (6 * n) ≤ m := by
    have := min_le_right (min δ₀ (1 / 2)) (m / (6 * n))
    rwa [← hδdef, le_div_iff₀ (by positivity)] at this
  set ν := min (min (δ * γ) (m / 2)) (1 / 2) with hν
  have hν0 : 0 < ν := by positivity
  have hν1 : ν ≤ δ * γ := (min_le_left _ _).trans (min_le_left _ _)
  have hν2 : ν ≤ m / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hν3 : ν ≤ 1 / 2 := min_le_right _ _
  have hρ : 0 < (n : ℝ) - ν := by linarith
  have hinj : Function.Injective ((LinearMap.id : E n →ₗ[ℝ] E n) + δ • A) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have h1 : p = -(δ • A p) := by
      have : p + δ • A p = 0 := by simpa using hp
      exact eq_neg_of_add_eq_zero_left this
    have h2 : ‖p‖ = δ * ‖A p‖ := by
      conv_lhs => rw [h1]
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    have h3 := hAn p
    have h4 : ‖p‖ ≤ 1 / 2 * (4 / 3 * ‖p‖) :=
      calc ‖p‖ = δ * ‖A p‖ := h2
        _ ≤ 1 / 2 * (4 / 3 * ‖p‖) := by gcongr
    exact norm_eq_zero.mp (by linarith [norm_nonneg p])
  let a : E n ≃ᵃ[ℝ] E n := ((LinearEquiv.ofInjectiveEndo _ hinj).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ (E n) (δ • e))).trans (scal 0 (n - ν) hρ.ne')
  have ha : ∀ p, a p = ((n : ℝ) - ν) • (p + δ • (A p + e)) := by
    intro p
    simp only [a, AffineEquiv.trans_apply, scal_apply, zero_add]
    congr 1
    simp [smul_add]; abel
  refine ⟨n - ν, by linarith, hρ, a, 0, ?_, ?_⟩
  · refine subset_of_support (h.cvx.affine_image (a : E n →ᵃ[ℝ] E n))
      (h.cpt.image a.continuous_of_finiteDimensional).isClosed (hne.image a) ?_
    intro x hx y hy
    -- reduction to a lower bound for `n * H`
    have red : ∀ p ∈ C, ⟪x, y⟫ + ν ≤ n * ⟪x, p + δ • (A p + e)⟫ → ∃ q ∈ a '' C, ⟪x, y⟫ ≤ ⟪x, q⟫ := by
      intro p hp hle
      refine ⟨a p, ⟨p, hp, rfl⟩, ?_⟩
      rw [ha, real_inner_smul_right]
      have h1 := real_inner_le_norm x (p + δ • (A p + e))
      have h2 := hcon δ hδ hδ1 p hp
      rw [hx, one_mul] at h1
      nlinarith
    have low : ∀ p ∈ C, ⟪x, p⟫ - 3 * δ ≤ ⟪x, p + δ • (A p + e)⟫ := by
      intro p hp
      rw [inner_add_right, real_inner_smul_right]
      have h1 := (abs_le.mp (abs_real_inner_le_norm x (A p + e))).1
      rw [hx, one_mul] at h1
      have h2 := hAb p hp
      nlinarith
    have hmg : m ≤ γ := min_le_left _ _
    have hmm : m ≤ μ := min_le_right _ _
    rcases hKC x hx with hK1 | ⟨p, hp, hpK⟩
    · rcases hsph x (by simpa using hx) with h1 | h1
      · obtain ⟨p, hp, hpx⟩ := (supp_spec h.cpt hne x).1
        refine red p hp ?_
        have h2 := low p hp
        rw [hpx] at h2
        have h3 := hK1 y hy
        nlinarith
      · have hp : (1 / (n : ℝ)) • x ∈ C := h.ball hn (by
          simp [norm_smul, hx])
        refine red _ hp ?_
        have h3 := hK1 y hy
        have h4 : (n : ℝ) * ⟪x, (1 / (n : ℝ)) • x + δ • (A ((1 / (n : ℝ)) • x) + e)⟫
            = 1 + δ * (n * ⟪e, x⟫ - (⟪e, x⟫ ^ 2 + 1 / 3)) := by
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_add_right, hAin,
            real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx,
            real_inner_comm e x]
          field_simp
          ring
        rw [h4]
        nlinarith
    · refine red p hp ?_
      have h2 := low p hp
      have h3 := hpK y hy
      nlinarith
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨p + δ • (A p + e), hK (by simpa using hcon δ hδ hδ1 p hp), ?_⟩
    simp [ha]

/-! ### Regular simplices -/

/-- `v 0, …, v n` are the vertices of a regular simplex inscribed in the unit sphere. -/
def Reg (v : Fin (n + 1) → E n) : Prop :=
  ∀ i j, ⟪v i, v j⟫ = if i = j then 1 else -(1 / (n : ℝ))

lemma Reg.norm {v : Fin (n + 1) → E n} (h : Reg v) (i) : ‖v i‖ = 1 := by
  have := h i i
  rw [real_inner_self_eq_norm_sq, ite_eq_left rfl] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this

lemma Reg.sum {v : Fin (n + 1) → E n} (h : Reg v) (hn : 0 < n) : ∑ i, v i = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : ∀ i, ⟪v i, ∑ j, v j⟫ = 0 := by
    intro i
    rw [inner_sum]
    simp only [h i]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl,
      Finset.sum_congr rfl (g := fun _ => -(1 / (n : ℝ)))
        (fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj).symm)]
    simp [Finset.card_erase_of_mem, hn']
  have : ⟪∑ i, v i, ∑ j, v j⟫ = 0 := by
    rw [sum_inner]; exact Finset.sum_eq_zero fun i _ => h1 i
  exact inner_self_eq_zero.mp this

lemma Reg.indep {v : Fin (n + 1) → E n} (h : Reg v) (hn : 0 < n) :
    LinearIndependent ℝ (fun i : Fin n => v i.succ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Fintype.linearIndependent_iff]
  intro c hc
  -- pair with `v 0` and with `v j`
  have h0 : ∑ i, c i = 0 := by
    have := congrArg (fun z => ⟪v 0, z⟫) hc
    simp only [inner_sum, real_inner_smul_right, inner_zero_right, h 0,
      ite_eq_right (Fin.succ_ne_zero _).symm] at this
    rw [← Finset.sum_mul] at this
    have h2 : -(1 / (n : ℝ)) ≠ 0 := by simp [hn'.ne']
    exact (mul_eq_zero.mp this).resolve_right h2
  intro j
  have := congrArg (fun z => ⟪v j.succ, z⟫) hc
  simp only [inner_sum, real_inner_smul_right, inner_zero_right, h j.succ, Fin.succ_inj] at this
  have h3 : ∀ i, c i * (if j = i then (1 : ℝ) else -(1 / (n : ℝ)))
      = (if j = i then c i * (1 + 1 / n) else 0) + -(1 / (n : ℝ)) * c i := by
    intro i; split_ifs <;> ring
  simp only [h3, Finset.sum_add_distrib, ← Finset.mul_sum, h0, mul_zero, add_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
  exact (mul_eq_zero.mp this).resolve_right (by positivity)

/-- The basis formed by all vertices but one. -/
noncomputable def Reg.basis {v : Fin (n + 1) → E n} (h : Reg v) (hn : 0 < n) :
    Module.Basis (Fin n) ℝ (E n) :=
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  basisOfLinearIndependentOfCardEqFinrank (h.indep hn) (by simp)

lemma Reg.basis_apply {v : Fin (n + 1) → E n} (h : Reg v) (hn : 0 < n) (i : Fin n) :
    h.basis hn i = v i.succ := by simp [Reg.basis]

lemma Reg.repr {v : Fin (n + 1) → E n} (h : Reg v) (hn : 0 < n) (p : E n) :
    p = ∑ i, ((1 + n * ⟪v i, p⟫) / (n + 1)) • v i := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs := h.sum hn
  refine InnerProductSpace.ext_inner_left_basis (𝕜 := ℝ) (h.basis hn) fun j => ?_
  rw [h.basis_apply hn, inner_sum]
  set k := j.succ
  simp only [real_inner_smul_right, h k]
  have h3 : ∀ i, (1 + n * ⟪v i, p⟫) / (n + 1) * (if k = i then (1 : ℝ) else -(1 / (n : ℝ)))
      = (if k = i then (1 + n * ⟪v i, p⟫) / n else 0)
        - (1 / ((n : ℝ) * (n + 1)) + 1 / (n + 1) * ⟪v i, p⟫) := by
    intro i; split_ifs <;> field_simp <;> ring
  simp only [h3, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← sum_inner, hs, inner_zero_left, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp
  field_simp
  ring

lemma Reg.subset_hull {v : Fin (n + 1) → E n} (h : Reg v) (hn : 0 < n) {C : Set (E n)}
    (hC : ∀ i, ∀ p ∈ C, -(1 / (n : ℝ)) ≤ ⟪v i, p⟫) : C ⊆ convexHull ℝ (range v) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  intro p hp
  rw [h.repr hn p]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) ?_
    fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩
  · have := hC i p hp
    rw [neg_le_iff_add_nonneg, add_comm] at this
    have h2 : 0 ≤ (n : ℝ) * (1 / n + ⟪v i, p⟫) := by positivity
    have h3 : (n : ℝ) * (1 / n + ⟪v i, p⟫) = 1 + n * ⟪v i, p⟫ := by field_simp
    rw [h3] at h2
    positivity
  · rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, h.sum hn]
    simp
    positivity

lemma Reg.isometry {v v' : Fin (n + 1) → E n} (h : Reg v) (h' : Reg v') (hn : 0 < n) :
    ∃ T : E n ≃ₗᵢ[ℝ] E n, ∀ i, T (v i) = v' i := by
  let f := (h.basis hn).equiv (h'.basis hn) (Equiv.refl _)
  have hf : ∀ i : Fin n, f (v i.succ) = v' i.succ := by
    intro i
    rw [← h.basis_apply hn, ← h'.basis_apply hn]; simp [f]
  have hfin : ∀ x y, ⟪f x, f y⟫ = ⟪x, y⟫ := by
    intro x y
    rw [← (h.basis hn).sum_repr x, ← (h.basis hn).sum_repr y]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, h.basis_apply hn, hf, h _ _, h' _ _]
  refine ⟨f.isometryOfInner hfin, fun i => ?_⟩
  change f (v i) = v' i
  refine Fin.cases ?_ hf i
  have h1 := h.sum hn
  have h2 := h'.sum hn
  rw [Fin.sum_univ_succ] at h1 h2
  rw [eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2, map_neg, map_sum]
  simp only [hf]

/-- A simplex squeezed between `B/n` and `B` is a regular simplex inscribed in `B`. -/
lemma reg_of_simplex (hn : 0 < n) {C : Set (E n)} (p : Fin (n + 1) → E n)
    (f : Fin (n + 1) → (E n →ᵃ[ℝ] ℝ)) (hfp : ∀ i j, f i (p j) = if i = j then 1 else 0)
    (hf1 : ∀ x, ∑ i, f i x = 1) (hf0 : ∀ i, ∀ x ∈ C, 0 ≤ f i x) (hp : ∀ i, p i ∈ C)
    (hb : closedBall 0 (1 / (n : ℝ)) ⊆ C) (hB : C ⊆ closedBall 0 1) : Reg p := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hdec : ∀ i x, f i x = (f i).linear x + f i 0 := fun i x => by
    have := congrFun (f i).decomp x
    simpa using this
  have hp1 : ∀ i, ‖p i‖ ≤ 1 := fun i => by simpa using hB (hp i)
  have hlp : ∀ i, (f i).linear (p i) = 1 - f i 0 := fun i => by
    have := hdec i (p i); rw [hfp, ite_eq_left rfl] at this; linarith
  have hge : ∀ i, 1 / ((n : ℝ) + 1) ≤ f i 0 := by
    intro i
    have h1 : -(1 / (n : ℝ)) • p i ∈ C := hb (by
      simp only [mem_closedBall, dist_zero_right, norm_smul, norm_neg, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (hp1 i))
    have h2 := hf0 i _ h1
    rw [hdec, map_smul, hlp, smul_eq_mul] at h2
    rw [div_le_iff₀ (by positivity)]
    have h3 : 0 ≤ (n : ℝ) * (-(1 / n) * (1 - f i 0) + f i 0) := by positivity
    have h4 : (n : ℝ) * (-(1 / n) * (1 - f i 0) + f i 0) = f i 0 * (n + 1) - 1 := by
      field_simp; ring
    linarith
  have heq : ∀ i, f i 0 = 1 / ((n : ℝ) + 1) := by
    have h1 : ∑ i : Fin (n + 1), 1 / ((n : ℝ) + 1) = ∑ i, f i 0 := by
      rw [hf1]; simp; field_simp
    have := (Finset.sum_eq_sum_iff_of_le fun i _ => hge i).mp h1
    exact fun i => (this i (Finset.mem_univ i)).symm
  set c : ℝ := n / (n + 1) with hc
  have hc0 : 0 < c := by positivity
  have hlin : ∀ i x, (f i).linear x = c * ⟪p i, x⟫ := by
    intro i
    set w := (InnerProductSpace.toDual ℝ (E n)).symm (LinearMap.toContinuousLinearMap (f i).linear)
      with hw
    have hwx : ∀ x, ⟪w, x⟫ = (f i).linear x := fun x => by
      rw [hw, InnerProductSpace.toDual_symm_apply]; rfl
    have hwn : ‖w‖ ≤ c := by
      by_cases hw0 : w = 0
      · rw [hw0, norm_zero]; exact hc0.le
      have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have h1 : (-(1 / (n : ℝ)) * ‖w‖⁻¹) • w ∈ C := hb (by
        simp only [mem_closedBall, dist_zero_right, norm_smul, norm_neg, norm_mul, norm_inv,
          Real.norm_eq_abs]
        rw [abs_of_pos (by positivity), abs_of_pos hwpos, mul_assoc, inv_mul_cancel₀ hwpos.ne', mul_one])
      have h2 := hf0 i _ h1
      rw [hdec, map_smul, ← hwx, real_inner_self_eq_norm_sq, heq, smul_eq_mul] at h2
      have h3 : -(1 / (n : ℝ)) * ‖w‖⁻¹ * ‖w‖ ^ 2 = -(‖w‖ / n) := by field_simp
      rw [h3] at h2
      have h4 : ‖w‖ / n ≤ 1 / (n + 1) := by linarith
      rw [div_le_iff₀ hn'] at h4
      rw [hc]; calc ‖w‖ ≤ _ := h4
        _ = _ := by ring
    have hwp : ⟪w, p i⟫ = c := by
      rw [hwx, hlp, heq, hc]; field_simp; ring
    have h5 : ‖w - c • p i‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, real_inner_smul_right, hwp, norm_smul, Real.norm_eq_abs,
        abs_of_pos hc0, mul_pow]
      have h6 : ‖w‖ ^ 2 ≤ c ^ 2 := by gcongr
      have h7 : ‖p i‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hp1 i)
      nlinarith [sq_nonneg c]
    have h8 : w = c • p i := by
      have : ‖w - c • p i‖ = 0 := by
        have := sq_nonneg ‖w - c • p i‖
        exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h5 this)
      exact sub_eq_zero.mp (norm_eq_zero.mp this)
    intro x
    rw [← hwx, h8, real_inner_smul_left]
  intro i j
  have h1 := hdec i (p j)
  rw [hfp, hlin, heq, hc] at h1
  have h2 : ⟪p i, p j⟫ = ((n + 1) * (if i = j then 1 else 0) - 1) / n := by
    rw [h1]; field_simp; ring
  rw [h2]
  split_ifs <;> field_simp <;> ring

lemma exists_reg (hn : 0 < n) : ∃ v : Fin (n + 1) → E n, Reg v := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let g : Fin (n + 1) → (E n →ᵃ[ℝ] ℝ) := Fin.cons
    (AffineMap.const ℝ (E n) (1 : ℝ) -
      (∑ i, ((EuclideanSpace.proj i : E n →L[ℝ] ℝ) : E n →ₗ[ℝ] ℝ)).toAffineMap)
    (fun i => ((EuclideanSpace.proj i : E n →L[ℝ] ℝ) : E n →ₗ[ℝ] ℝ).toAffineMap)
  have hg0 : ∀ x, g 0 x = 1 - ∑ i, x i := by intro x; simp [g]
  have hgs : ∀ (i : Fin n) x, g i.succ x = x i := by intro i x; simp [g]
  let q : Fin (n + 1) → E n := Fin.cons 0 (fun i => EuclideanSpace.single i 1)
  have hq0 : q 0 = 0 := by simp [q]
  have hqs : ∀ i : Fin n, q i.succ = EuclideanSpace.single i 1 := by intro i; simp [q]
  have hgq : ∀ i j, g i (q j) = if i = j then 1 else 0 := by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [hg0, hq0]
    · simp [hg0, hqs, (Fin.succ_ne_zero _).symm]
    · simp [hgs, hq0]
    · simp [hgs, hqs]
  have hgsum : ∀ x, ∑ i, g i x = 1 := by
    intro x; rw [Fin.sum_univ_succ, hg0]; simp only [hgs]; ring
  have hgc : ∀ i, Continuous (g i) := fun i => (g i).continuous_of_finiteDimensional
  set L : Set (E n) := {x | ∀ i, 0 ≤ g i x} with hL
  have hLcl : IsClosed L := by
    have : L = ⋂ i, {x | 0 ≤ g i x} := by ext; simp [hL]
    rw [this]; exact isClosed_iInter fun i => isClosed_le continuous_const (hgc i)
  have hLcv : Convex ℝ L := by
    intro x hx y hy s t hs ht hst i
    rw [Convex.combo_affine_apply hst]
    exact add_nonneg (mul_nonneg hs (hx i)) (mul_nonneg ht (hy i))
  have hLb : L ⊆ closedBall 0 (Real.sqrt n) := by
    intro x hx
    have h1 : ∀ i, 0 ≤ x i := fun i => by simpa [hgs] using hx i.succ
    have h2 : ∑ i, x i ≤ 1 := by have := hx 0; rw [hg0] at this; linarith
    have h3 : ∀ i, x i ≤ 1 := fun i =>
      (Finset.single_le_sum (fun j _ => h1 j) (Finset.mem_univ i)).trans h2
    simp only [mem_closedBall, dist_zero_right]
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          rw [Real.norm_eq_abs, sq_abs]; exact pow_le_one₀ (h1 i) (h3 i)
      _ = n := by simp
  have hLi : (interior L).Nonempty := by
    have hO : IsOpen {x : E n | ∀ i, 0 < g i x} := by
      have : {x : E n | ∀ i, 0 < g i x} = ⋂ i, {x | 0 < g i x} := by ext; simp
      rw [this]; exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hgc i)
    refine ⟨WithLp.toLp 2 fun _ => 1 / ((n : ℝ) + 1),
      interior_maximal
        (show {x : E n | ∀ i, 0 < g i x} ⊆ L from fun x hx i => (hx i).le) hO ?_⟩
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [hg0]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : 1 - (n : ℝ) * (1 / (n + 1)) = 1 / (n + 1) := by field_simp; ring
      rw [this]; positivity
    · rw [hgs]; positivity
  obtain ⟨a, ha⟩ := exists_low hLcv
    ((isCompact_closedBall _ _).of_isClosed_subset hLcl hLb) hLi
  refine ⟨fun i => a (q i), reg_of_simplex hn (C := a '' L) _
    (fun i => (g i).comp (a.symm : E n →ᵃ[ℝ] E n)) ?_ ?_ ?_ ?_ (ha.ball hn) ha.sub⟩
  · intro i j; simp [hgq]
  · intro x; simpa using hgsum (a.symm x)
  · rintro i _ ⟨x, hx, rfl⟩; simpa using hx i
  · intro i
    refine ⟨q i, fun j => ?_, rfl⟩
    rw [hgq]; split_ifs <;> norm_num

/-! ### The bad contact points -/

lemma bad_sum {C : Set (E n)} (h : Dec C) (hn : 0 < n) (F : Finset (E n))
    (hF : ∀ v ∈ F, Bad C v) : (∀ v ∈ F, ⟪v, ∑ u ∈ F, u⟫ = ((n : ℝ) + 1 - F.card) / n) ∧
      ‖∑ u ∈ F, u‖ ^ 2 = F.card * (((n : ℝ) + 1 - F.card) / n) := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∀ v ∈ F, ⟪v, ∑ u ∈ F, u⟫ = ((n : ℝ) + 1 - F.card) / n := by
    intro v hv
    rw [inner_sum, ← Finset.add_sum_erase _ _ hv, real_inner_self_eq_norm_sq, (hF v hv).1,
      Finset.sum_congr rfl (g := fun _ => -(1 / (n : ℝ))) (fun u hu =>
        (h.bad hn (hF u (Finset.mem_of_mem_erase hu))).2 v (hF v hv)
          (Finset.ne_of_mem_erase hu).symm), Finset.sum_const, Finset.card_erase_of_mem hv,
      nsmul_eq_mul, Nat.cast_sub (Finset.card_pos.mpr ⟨v, hv⟩)]
    field_simp
    push_cast
    ring
  refine ⟨h1, ?_⟩
  rw [← real_inner_self_eq_norm_sq, sum_inner, Finset.sum_congr rfl h1, Finset.sum_const,
    nsmul_eq_mul]

lemma bad_dich {C : Set (E n)} (h : Dec C) (hn : 3 ≤ n) :
    (∃ e : E n, ‖e‖ = 1 ∧ ∀ v, Bad C v → 1 / 3 + ⟪e, v⟫ ^ 2 < -(n * ⟪e, v⟫)) ∨
      ∃ v : Fin (n + 1) → E n, Reg v ∧ ∀ i, Bad C (v i) := by
  classical
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hcard : ∀ F : Finset (E n), (∀ v ∈ F, Bad C v) → F.card ≤ n + 1 := by
    intro F hF
    by_contra hcon
    have hc : (n : ℝ) + 1 < F.card := by exact_mod_cast not_le.mp hcon
    have h1 := (bad_sum h hn0 F hF).2
    have h2 := sq_nonneg ‖∑ u ∈ F, u‖
    rw [h1] at h2
    have h3 : ((n : ℝ) + 1 - F.card) / n < 0 := div_neg_of_neg_of_pos (by linarith) hn'
    have h4 : (0 : ℝ) < F.card := by linarith
    nlinarith [mul_neg_of_pos_of_neg h4 h3]
  have hfin : {v | Bad C v}.Finite := by
    by_contra hinf
    obtain ⟨F, hF, hFc⟩ := Set.Infinite.exists_subset_card_eq (s := {v | Bad C v}) hinf (n + 2)
    have := hcard F fun v hv => hF hv
    omega
  set F := hfin.toFinset with hFdef
  have hF : ∀ v, v ∈ F ↔ Bad C v := fun v => by simp [hFdef]
  have hFb : ∀ v ∈ F, Bad C v := fun v hv => (hF v).mp hv
  obtain ⟨hs1, hs2⟩ := bad_sum h hn0 F hFb
  have hle := hcard F hFb
  rcases hle.lt_or_eq with hlt | heq
  · left
    rcases Nat.eq_zero_or_pos F.card with h0 | hpos
    · refine ⟨EuclideanSpace.single ⟨0, hn0⟩ 1, by simp, fun v hv => ?_⟩
      have := (hF v).mpr hv
      rw [Finset.card_eq_zero.mp h0] at this
      simp at this
    · set w := ∑ u ∈ F, u with hw
      have hk1 : (1 : ℝ) ≤ F.card := by exact_mod_cast hpos
      have hk2 : (F.card : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp hlt
      set k : ℝ := (F.card : ℝ)
      have hwpos : 0 < ‖w‖ := by
        have : 0 < ‖w‖ ^ 2 := by
          rw [hs2]; exact mul_pos (by linarith) (div_pos (by linarith) hn')
        exact lt_of_le_of_ne (norm_nonneg _) fun h0 => by rw [← h0] at this; norm_num at this
      refine ⟨-(‖w‖⁻¹ • w), by simp [norm_smul, hwpos.ne'], fun v hv => ?_⟩
      have h1 := hs1 v ((hF v).mpr hv)
      set σ : ℝ := ‖w‖⁻¹ * ((n + 1 - k) / n) with hσ
      have hin : ⟪-(‖w‖⁻¹ • w), v⟫ = -σ := by
        rw [inner_neg_left, real_inner_smul_left, real_inner_comm, h1]
      have hσ0 : 0 < σ := mul_pos (inv_pos.mpr hwpos) (div_pos (by linarith) hn')
      have hσ2 : σ ^ 2 * (n * k) = n + 1 - k := by
        rw [hσ, mul_pow, inv_pow, hs2]
        have : (n : ℝ) + 1 - k ≠ 0 := by linarith
        have : k ≠ 0 := by linarith
        field_simp
      have hσ1 : σ ≤ 1 := by
        rw [← sq_le_one_iff₀ hσ0.le]
        by_contra hcon
        have : 1 * (n * k) < σ ^ 2 * (n * k) := by
          apply mul_lt_mul_of_pos_right (not_le.mp hcon); positivity
        nlinarith
      have hσn : 1 ≤ n * σ := by
        have h5 : 1 ≤ (n * σ) ^ 2 := by
          have h6 : k * (n * σ) ^ 2 = n * (n + 1 - k) := by rw [← hσ2]; ring
          by_contra hcon
          have : k * (n * σ) ^ 2 < k * 1 := by
            apply mul_lt_mul_of_pos_left (not_le.mp hcon); linarith
          nlinarith
        exact (one_le_sq_iff₀ (by positivity)).mp h5
      rw [hin]
      nlinarith
  · right
    have e := (F.equivFinOfCardEq heq).symm
    refine ⟨fun i => e i, fun i j => ?_, fun i => hFb _ (e i).2⟩
    have hi := hFb _ (e i).2
    have hj := hFb _ (e j).2
    split_ifs with hij
    · rw [hij, real_inner_self_eq_norm_sq, hj.1]; norm_num
    · exact (h.bad hn0 hj).2 _ hi fun hc => hij (e.injective (Subtype.ext hc))

/-! ### The new centre -/

lemma cvx_img {C : Set (E n)} (h : Convex ℝ C) (a : E n ≃ᵃ[ℝ] E n) : Convex ℝ (a '' C) :=
  h.affine_image (a : E n →ᵃ[ℝ] E n)

/-- The convex hull of the unit ball and the slightly enlarged vertices `(1 + ε) v i`. -/
noncomputable def Kt (v : Fin (n + 1) → E n) (ε : ℝ) : Set (E n) :=
  convexHull ℝ (closedBall 0 1 ∪ range fun i => (1 + ε) • v i)

lemma ball_sub_Kt (v : Fin (n + 1) → E n) (ε : ℝ) : closedBall 0 1 ⊆ Kt v ε :=
  subset_union_left.trans (subset_convexHull ℝ _)

lemma tip_mem_Kt (v : Fin (n + 1) → E n) (ε : ℝ) (i) : (1 + ε) • v i ∈ Kt v ε :=
  subset_convexHull ℝ _ (Or.inr ⟨i, rfl⟩)

lemma Kt_rel_ball {v : Fin (n + 1) → E n} (hv : Reg v) {ε : ℝ} (hε : 0 < ε) :
    Rel (Kt v ε) (closedBall 0 1) (1 + ε) := by
  have h0 : 0 < 1 + ε := by linarith
  refine ⟨h0, scal 0 (1 + ε) h0.ne', 0, ?_, ?_⟩
  · refine convexHull_min ?_ (cvx_img (convex_closedBall _ _) _)
    rintro x (hx | ⟨i, rfl⟩)
    · refine ⟨(1 + ε)⁻¹ • x, ?_, ?_⟩
      · have hx : ‖x‖ ≤ 1 := by simpa using hx
        simp only [mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
          abs_of_pos h0]
        rw [inv_mul_le_iff₀ h0]; linarith
      · change scal 0 (1 + ε) h0.ne' _ = _
        rw [scal_apply, zero_add, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
    · refine ⟨v i, by simp [hv.norm], ?_⟩
      change scal 0 (1 + ε) h0.ne' _ = _
      rw [scal_apply, zero_add]
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, ball_sub_Kt v ε hx, by simp [scal_apply]⟩

lemma Kt_rel_Kt {v v' : Fin (n + 1) → E n} (hv : Reg v) (hv' : Reg v') (hn : 0 < n) (ε : ℝ) :
    Rel (Kt v ε) (Kt v' ε) 1 := by
  obtain ⟨T, hT⟩ := hv'.isometry hv hn
  have h1 : T.toLinearEquiv.toAffineEquiv '' (Kt v' ε) = Kt v ε := by
    have := (T.toLinearEquiv : E n →ₗ[ℝ] E n).image_convexHull
      (closedBall 0 1 ∪ range fun i => (1 + ε) • v' i)
    unfold Kt
    refine Eq.trans this ?_
    congr 1
    rw [image_union]
    congr 1
    · have := T.image_closedBall 0 1
      rw [map_zero] at this
      exact this
    · rw [← range_comp]
      congr 1
      ext1 i
      change T ((1 + ε) • v' i) = _
      rw [map_smul, hT]
  rw [← h1]
  exact Rel.image _ _

lemma Kt_support {v : Fin (n + 1) → E n} {ε s : ℝ} {x : E n} (hx : ‖x‖ = 1) (hs : 1 ≤ s)
    (h : ∀ i, (1 + ε) * ⟪x, v i⟫ ≤ s) : ∀ y ∈ Kt v ε, ⟪x, y⟫ ≤ s := by
  have hc : Convex ℝ {y : E n | ⟪x, y⟫ ≤ s} :=
    convex_halfSpace_le (innerₗ (E n) x).isLinear s
  refine fun y hy => convexHull_min (t := {y : E n | ⟪x, y⟫ ≤ s}) ?_ hc hy
  rintro z (hz | ⟨i, rfl⟩)
  · have h1 := real_inner_le_norm x z
    have h2 : ‖z‖ ≤ 1 := by simpa using hz
    rw [hx, one_mul] at h1
    exact h1.trans (h2.trans hs)
  · change ⟪x, (1 + ε) • v i⟫ ≤ s
    rw [real_inner_smul_right]; exact h i

/-- Bodies in maximal position close to the regular simplex, but not simplices. -/
lemma near_case {C : Set (E n)} (h : Low C) (hn : 3 ≤ n) {v : Fin (n + 1) → E n}
    {e : E n} (he : ‖e‖ = 1) (hbad : ∀ v, Bad C v → 1 / 3 + ⟪e, v⟫ ^ 2 < -(n * ⟪e, v⟫))
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hnear : ∀ i, ∃ p ∈ C, ‖v i - p‖ ≤ 1 / 6) :
    ∃ ρ < (n : ℝ), Rel (Kt v ε) C ρ := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine h.perturb (by omega) (ball_sub_Kt v ε) he hbad (μ := 1 / 2) (by norm_num) fun x hx => ?_
  by_cases hall : ∀ i, (1 + ε) * ⟪x, v i⟫ ≤ 1
  · exact Or.inl (Kt_support hx le_rfl hall)
  · right
    push Not at hall
    obtain ⟨i0, hi0⟩ := hall
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => ⟪x, v i⟫
    have hτ : 1 < (1 + ε) * ⟪x, v i⟫ := by nlinarith [hi i0]
    have hτ2 : 2 / 3 ≤ ⟪x, v i⟫ := by nlinarith
    obtain ⟨p, hp, hpv⟩ := hnear i
    refine ⟨p, hp, ?_⟩
    have h1 := real_inner_le_norm x (v i - p)
    rw [hx, one_mul, inner_sub_right] at h1
    have h2 : 3 * ⟪x, p⟫ ≤ n * ⟪x, p⟫ := by
      apply mul_le_mul_of_nonneg_right hn3; linarith
    refine Kt_support hx (by linarith) fun j => ?_
    have h3 : (1 + ε) * ⟪x, v j⟫ ≤ (1 + ε) * ⟪x, v i⟫ := by
      apply mul_le_mul_of_nonneg_left (hi j); linarith
    nlinarith

/-- Simplices in maximal position. -/
lemma simplex_case {C : Set (E n)} (h : Low C) (hn : 3 ≤ n) {w : Fin (n + 1) → E n}
    (hw : Reg w) (hbad : ∀ i, Bad C (w i)) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ ρ < (n : ℝ), Rel (Kt w ε) C ρ := by
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 < 1 + ε := by linarith
  have h0C : (0 : E n) ∈ C := h.ball hn0 (by simp)
  refine ⟨n / (1 + ε), div_lt_self hn' (by linarith), by positivity, scal 0 n hn'.ne', 0, ?_, ?_⟩
  · refine convexHull_min ?_ (cvx_img h.cvx _)
    rintro x (hx | ⟨i, rfl⟩)
    · refine ⟨(1 / (n : ℝ)) • x, h.ball hn0 ?_, ?_⟩
      · have hx : ‖x‖ ≤ 1 := by simpa using hx
        simp only [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
        rw [abs_of_pos (by positivity)]
        exact mul_le_of_le_one_right (by positivity) hx
      · change scal 0 n hn'.ne' _ = _
        rw [scal_apply, zero_add, smul_smul, mul_one_div_cancel hn'.ne', one_smul]
    · refine ⟨((1 + ε) / n) • w i, ?_, ?_⟩
      · exact h.cvx.smul_mem_of_zero_mem h0C ((h.dec hn0).bad hn0 (hbad i)).1
          ⟨by positivity, by rw [div_le_one hn']; linarith⟩
      · change scal 0 n hn'.ne' _ = _
        rw [scal_apply, zero_add, smul_smul, mul_div_cancel₀ _ hn'.ne']
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨(1 + ε) • p, ?_, ?_⟩
    · have h1 := hw.subset_hull hn0 (fun i => (hbad i).2) hp
      have h2 : Convex ℝ {q : E n | (1 + ε) • q ∈ Kt w ε} := by
        intro x hx y hy s t hs ht hst
        have h3 := (convex_convexHull ℝ _ : Convex ℝ (Kt w ε)) hx hy hs ht hst
        change (1 + ε) • (s • x + t • y) ∈ Kt w ε
        have e : (1 + ε) • (s • x + t • y) = s • ((1 + ε) • x) + t • ((1 + ε) • y) := by module
        rw [e]; exact h3
      exact convexHull_min (t := {q : E n | (1 + ε) • q ∈ Kt w ε})
        (by rintro _ ⟨i, rfl⟩; exact tip_mem_Kt w ε i) h2 h1
    · simp only [scal_apply, zero_add, smul_smul]
      rw [div_mul_cancel₀ _ h0.ne']

/-! ### Compactness of the set of normalised bodies -/

open TopologicalSpace in
/-- Convex bodies between `B/n` and `B`, with the Hausdorff metric. -/
def KK (n : ℕ) : Set (NonemptyCompacts (E n)) :=
  {L | (L : Set (E n)) ⊆ closedBall 0 1} ∩
    {L | Convex ℝ (L : Set (E n)) ∧ closedBall 0 (1 / (n : ℝ)) ⊆ (L : Set (E n))}

open TopologicalSpace in
lemma near_pt {L M : NonemptyCompacts (E n)} {η : ℝ} (h : dist L M < η) {x : E n}
    (hx : x ∈ (L : Set (E n))) : ∃ y ∈ (M : Set (E n)), dist x y < η :=
  Metric.exists_dist_lt_of_hausdorffDist_lt hx h
    (hausdorffEDist_ne_top_of_nonempty_of_bounded L.nonempty M.nonempty
      L.isCompact.isBounded M.isCompact.isBounded)

open TopologicalSpace in
lemma KK_compact : IsCompact (KK n) := by
  refine (NonemptyCompacts.isCompact_subsets_of_isCompact
    (isCompact_closedBall (0 : E n) 1)).inter_right ?_
  rw [← closure_subset_iff_isClosed]
  intro L hL
  rw [Metric.mem_closure_iff] at hL
  have hLc : IsClosed (L : Set (E n)) := L.isCompact.isClosed
  constructor
  · intro x hx y hy s t hs ht hst
    rw [← hLc.closure_eq, Metric.mem_closure_iff]
    intro η hη
    obtain ⟨M, ⟨hM, -⟩, hLM⟩ := hL (η / 2) (by linarith)
    obtain ⟨x', hx', h1⟩ := near_pt hLM hx
    obtain ⟨y', hy', h2⟩ := near_pt hLM hy
    obtain ⟨z, hz, h3⟩ := near_pt (by rwa [dist_comm] at hLM) (hM hx' hy' hs ht hst)
    refine ⟨z, hz, ?_⟩
    have h4 : dist (s • x + t • y) (s • x' + t • y') ≤ η / 2 := by
      rw [dist_eq_norm] at h1 h2 ⊢
      have : s • x + t • y - (s • x' + t • y') = s • (x - x') + t • (y - y') := by module
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs,
        abs_of_nonneg ht]
      nlinarith
    linarith [dist_triangle (s • x + t • y) (s • x' + t • y') z]
  · intro y hy
    change y ∈ (L : Set (E n))
    rw [← hLc.closure_eq, Metric.mem_closure_iff]
    intro η hη
    obtain ⟨M, ⟨-, hM⟩, hLM⟩ := hL η hη
    exact near_pt (by rwa [dist_comm] at hLM) (hM hy)

lemma inflate {C D : Set (E n)} (hn : 0 < n) (hD : Convex ℝ D)
    (hb : closedBall 0 (1 / (n : ℝ)) ⊆ D) {η : ℝ} (hη : 0 < η)
    (h : ∀ x ∈ C, ∃ y ∈ D, dist x y < η) : ∀ x ∈ C, ∃ z ∈ D, (1 + n * η) • z = x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  intro x hx
  obtain ⟨y, hy, hxy⟩ := h x hx
  have h0 : 0 < 1 + n * η := by positivity
  have h1 : (1 / (n * η)) • (x - y) ∈ D := hb (by
    rw [dist_eq_norm] at hxy
    simp only [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity), div_mul_eq_mul_div, one_mul, div_le_div_iff₀
      (by positivity) hn']
    nlinarith)
  refine ⟨(1 / (1 + n * η)) • y + ((n * η) / (1 + n * η)) • ((1 / (n * η)) • (x - y)),
    hD hy h1 (by positivity) (by positivity) (by field_simp), ?_⟩
  have e1 : (1 + n * η) * (1 / (1 + n * η)) = 1 := by field_simp
  have e2 : (1 + n * η) * ((n * η) / (1 + n * η) * (1 / (n * η))) = 1 := by field_simp
  rw [smul_add, smul_smul, smul_smul, smul_smul, mul_assoc] at *
  rw [e1, e2]
  module

open TopologicalSpace in
lemma rel_of_dist {L M : NonemptyCompacts (E n)} (hn : 0 < n) (hL : L ∈ KK n) (hM : M ∈ KK n)
    {η : ℝ} (hη : 0 < η) (h : dist L M < η) :
    Rel (L : Set (E n)) (M : Set (E n)) ((1 + n * η) ^ 2) := by
  have h0 : 0 < 1 + n * η := by positivity
  refine ⟨by positivity, scal 0 (1 + n * η) h0.ne', 0, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, hz, hzx⟩ := inflate hn hM.2.1 hM.2.2 hη (fun x hx => near_pt h hx) x hx
    exact ⟨z, hz, by rw [scal_apply, zero_add, hzx]⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hzx⟩ := inflate hn hL.2.1 hL.2.2 hη
      (fun x hx => near_pt (by rwa [dist_comm] at h) hx) x hx
    refine ⟨z, hz, ?_⟩
    simp only [scal_apply, zero_add]
    rw [← hzx, smul_smul, sq]

/-! ### Conclusion -/

lemma KK_low {L : Set (E n)} (hn : 0 < n) (hc : Convex ℝ L) (hK : IsCompact L)
    (hi : (interior L).Nonempty) : ∃ (a : E n ≃ᵃ[ℝ] E n) (M : TopologicalSpace.NonemptyCompacts (E n)),
      M ∈ KK n ∧ Low (M : Set (E n)) ∧ (M : Set (E n)) = a '' L := by
  obtain ⟨a, ha⟩ := exists_low hc hK hi
  exact ⟨a, ⟨⟨a '' L, ha.cpt⟩, (ha.dec hn).nonempty⟩, ⟨ha.sub, ha.cvx, ha.ball hn⟩, ha, rfl⟩

lemma KK_interior {L : TopologicalSpace.NonemptyCompacts (E n)} (hn : 0 < n) (hL : L ∈ KK n) :
    (interior (L : Set (E n))).Nonempty := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact ⟨0, interior_maximal (ball_subset_closedBall.trans hL.2.2) isOpen_ball
    (mem_ball_self (by positivity))⟩

lemma small_param {ρ : ℝ} (hρ : ρ < n) :
    ∃ t > 0, t ≤ 1 ∧ (1 + t) * ρ * (1 + n * t) ^ 2 < n - t := by
  have hc : Continuous fun t : ℝ => n - t - (1 + t) * ρ * (1 + n * t) ^ 2 := by fun_prop
  have h1 := hc.tendsto 0
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < n - t - (1 + t) * ρ * (1 + n * t) ^ 2 :=
    (h1.eventually (lt_mem_nhds (by simpa using hρ))).filter_mono nhdsWithin_le_nhds
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ 1 :=
    (ge_mem_nhds one_pos).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨h4, h5⟩, h6⟩ := ((h2.and h3).and self_mem_nhdsWithin).exists
  exact ⟨t, h6, h5, by linarith⟩

/-- A simplex between `B/n` and `B` has vertices forming a regular simplex. -/
lemma limit_simplex {C : Set (E n)} (hn : 0 < n) (hb : closedBall 0 (1 / (n : ℝ)) ⊆ C)
    (hB : C ⊆ closedBall 0 1) (a : E n ≃ᵃ[ℝ] E n) {w : Fin (n + 1) → E n} (hw : Reg w)
    (hd : Dec (a '' C)) (hbad : ∀ i, Bad (a '' C) (w i)) :
    ∃ p : Fin (n + 1) → E n, Reg p ∧ ∀ i, p i ∈ C := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : ∀ i, a.symm (w i) ∈ C := by
    intro i
    obtain ⟨x, hx, hxw⟩ := (hd.bad hn (hbad i)).1
    rw [← hxw]; simpa using hx
  let f : Fin (n + 1) → (E n →ᵃ[ℝ] ℝ) := fun i =>
    ((1 / ((n : ℝ) + 1)) • (AffineMap.const ℝ (E n) (1 : ℝ) +
      (n : ℝ) • (innerₗ (E n) (w i)).toAffineMap)).comp (a : E n →ᵃ[ℝ] E n)
  have hf : ∀ i x, f i x = 1 / ((n : ℝ) + 1) * (1 + n * ⟪w i, a x⟫) := by
    intro i x; simp [f]; ring
  refine ⟨fun i => a.symm (w i), reg_of_simplex hn _ f ?_ ?_ ?_ hp hb hB, hp⟩
  · intro i j
    rw [hf, AffineEquiv.apply_symm_apply, hw i j]
    split_ifs <;> field_simp <;> ring
  · intro x
    simp only [hf]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, hw.sum hn]
    simp
    field_simp
  · intro i x hx
    rw [hf]
    have h1 := (hbad i).2 _ ⟨x, hx, rfl⟩
    have h2 : (n : ℝ) * -(1 / n) ≤ n * ⟪w i, a x⟫ := by gcongr
    have h3 : (n : ℝ) * -(1 / n) = -1 := by field_simp
    have h4 : 0 ≤ 1 + n * ⟪w i, a x⟫ := by linarith
    positivity

/-- For small `ε` every body in maximal position is at distance less than `n` from `Kt v ε`. -/
lemma step_one (hn : 3 ≤ n) {v : Fin (n + 1) → E n} (hv : Reg v) :
    ∃ ε > 0, ∀ L ∈ KK n, Low (L : Set (E n)) → ∃ ρ < (n : ℝ), Rel (Kt v ε) L ρ := by
  have hn0 : 0 < n := by omega
  have key : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ L ∈ KK n, 0 < ε → Low (L : Set (E n)) →
      ∃ ρ < (n : ℝ), Rel (Kt v ε) L ρ := by
    refine KK_compact.eventually_forall_of_forall_eventually
      (P := fun ε L => 0 < ε → Low (L : Set (E n)) → L ∈ KK n → ∃ ρ < (n : ℝ), Rel (Kt v ε) L ρ)
      (fun C hC => ?_) |>.mono fun ε h L hL h1 h2 => h L hL h1 h2 hL
    obtain ⟨a, M, hMK, hM, hMa⟩ := KK_low hn0 hC.2.1 C.isCompact (KK_interior hn0 hC)
    rcases bad_dich (hM.dec hn0) hn with ⟨e, he, hbad⟩ | ⟨w, hw, hbad⟩
    · obtain ⟨ρ, hρ, hrel⟩ := hM.perturb hn0 (K := closedBall 0 1) subset_rfl he hbad one_pos
        (fun x hx => Or.inl fun y hy => by
          have h1 := real_inner_le_norm x y
          rw [hx, one_mul] at h1
          exact h1.trans (by simpa using hy))
      have hrel2 : Rel (closedBall 0 1) (C : Set (E n)) ρ := by
        have := hrel.trans (hMa ▸ Rel.image (C : Set (E n)) a)
        rwa [mul_one] at this
      obtain ⟨t, ht, -, ht2⟩ := small_param hρ
      rw [nhds_prod_eq]
      filter_upwards [prod_mem_prod (Iio_mem_nhds ht) (ball_mem_nhds C ht)]
      rintro ⟨ε, L⟩ ⟨hε, hL⟩ hε0 - hLK
      have h1 := ((Kt_rel_ball hv hε0).trans hrel2).trans
        (rel_of_dist hn0 hC hLK ht (by rw [dist_comm]; exact hL))
      refine ⟨_, ?_, h1⟩
      have hε : ε < t := hε
      have h2 : (1 + ε) * ρ * (1 + n * t) ^ 2 ≤ (1 + t) * ρ * (1 + n * t) ^ 2 := by
        have := hrel.1
        gcongr
      simp only at h2 ⊢
      linarith
    · rw [hMa] at hbad
      obtain ⟨p, hp, hpC⟩ := limit_simplex hn0 hC.2.2 hC.1 a hw (hMa ▸ hM.dec hn0) hbad
      rw [nhds_prod_eq]
      filter_upwards [prod_mem_prod (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
        (ball_mem_nhds C (show (0 : ℝ) < 1 / 6 by norm_num))]
      rintro ⟨ε, L⟩ ⟨hε, hL⟩ hε0 hLlow hLK
      have hε : ε < 1 / 2 := hε
      have hL : dist C L < 1 / 6 := by rw [dist_comm]; exact hL
      rcases bad_dich (hLlow.dec hn0) hn with ⟨e, he, hbad'⟩ | ⟨w', hw', hbad'⟩
      · obtain ⟨ρ, hρ, hrel⟩ := near_case hLlow hn (v := p) he hbad' hε0 hε.le (fun i => by
          obtain ⟨y, hy, hd⟩ := near_pt hL (hpC i)
          exact ⟨y, hy, by rw [← dist_eq_norm]; exact hd.le⟩)
        have := (Kt_rel_Kt hv hp hn0 ε).trans hrel
        rw [one_mul] at this
        exact ⟨ρ, hρ, this⟩
      · obtain ⟨ρ, hρ, hrel⟩ := simplex_case hLlow hn hw' hbad' hε0 hε.le
        have := (Kt_rel_Kt hv hw' hn0 ε).trans hrel
        rw [one_mul] at this
        exact ⟨ρ, hρ, this⟩
  obtain ⟨ε, h1, h2⟩ := ((key.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨ε, h2, fun L hL => h1 L hL h2⟩

/-- Problem 9 (i), first question, has a positive answer. -/
theorem solution : statement := by
  intro n hn
  have hn0 : 0 < n := by omega
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨v, hv⟩ := exists_reg hn0
  obtain ⟨ε, hε, h1⟩ := step_one hn hv
  let K : Body n :=
    { carrier := Kt v ε
      convex := convex_convexHull ℝ _
      isCompact := compact_hull ((isCompact_closedBall _ _).union (finite_range _).isCompact)
      interior_nonempty := ⟨0, interior_maximal (ball_subset_closedBall.trans (ball_sub_Kt v ε))
        isOpen_ball (mem_ball_self one_pos)⟩ }
  have hKne : (Kt v ε).Nonempty := ⟨0, ball_sub_Kt v ε (by simp)⟩
  have key : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ L ∈ KK n, 0 < t → Rel (Kt v ε) L (n - t) := by
    refine KK_compact.eventually_forall_of_forall_eventually
      (P := fun t L => 0 < t → L ∈ KK n → Rel (Kt v ε) L (n - t))
      (fun C hC => ?_) |>.mono fun t h L hL h1 => h L hL h1 hL
    obtain ⟨a, M, hMK, hM, hMa⟩ := KK_low hn0 hC.2.1 C.isCompact (KK_interior hn0 hC)
    obtain ⟨ρ, hρ, hrel⟩ := h1 M hMK hM
    have hrel2 : Rel (Kt v ε) (C : Set (E n)) ρ := by
      have := hrel.trans (hMa ▸ Rel.image (C : Set (E n)) a)
      rwa [mul_one] at this
    obtain ⟨t, ht, -, ht2⟩ := small_param hρ
    rw [nhds_prod_eq]
    filter_upwards [prod_mem_prod (Iio_mem_nhds ht) (ball_mem_nhds C ht)]
    rintro ⟨s, L⟩ ⟨hs, hL⟩ hs0 hLK
    have hs : s < t := hs
    refine (hrel2.trans (rel_of_dist hn0 hC hLK ht (by rw [dist_comm]; exact hL))).mono
      (convex_convexHull ℝ _) hKne ?_
    have h2 : 1 * ρ * (1 + n * t) ^ 2 ≤ (1 + t) * ρ * (1 + n * t) ^ 2 := by
      have := hrel.1
      gcongr
      linarith
    simp only
    linarith
  obtain ⟨t, h2, h3⟩ := ((key.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have h3 : 0 < t := h3
  set r : ℝ := max (n - t) 2 with hr
  have hrn : r < n := max_lt (by linarith) (by linarith)
  have hr1 : 1 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hall : ∀ L : Body n, dBM K L ≤ ENNReal.ofReal r := by
    intro L
    obtain ⟨a, M, hMK, -, hMa⟩ := KK_low hn0 L.convex L.isCompact L.interior_nonempty
    have h4 := (h2 M hMK h3).trans (hMa ▸ Rel.image L.carrier a)
    rw [mul_one] at h4
    exact dBM_le hr1 (h4.mono (convex_convexHull ℝ _) hKne (le_max_left _ _)).symm
  calc radius n ≤ ⨆ L : Body n, dBM K L := iInf_le _ K
    _ ≤ ENNReal.ofReal r := iSup_le hall
    _ < (n : ENNReal) := by
      rw [← ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hrn

end Problems.A2611_21947_09
