import Problems.A2605_16921_02.Statement

namespace Problems.A2605_16921_02

open MeasureTheory Matrix Set Filter

open scoped ENNReal NNReal Topology

lemma vecMul_transv {n : ℕ} (z : Fin n → ℤ) (i j : Fin n) (c : ℤ) :
    z ᵥ* Matrix.transvection i j c = z + Pi.single j (z i * c) := by
  ext k
  simp only [Matrix.transvection, Matrix.vecMul_add, Matrix.vecMul_one, Pi.add_apply]
  congr 1
  simp [Matrix.vecMul, dotProduct, Matrix.single_apply, Pi.single_apply]
  by_cases h : k = j
  · subst h; simp
  · simp [h, Ne.symm h]

lemma exists_vecMul_eq_single {n : ℕ} (N : ℕ) : ∀ (z : Fin (n+1) → ℤ), z ≠ 0 →
    (∑ i, (z i).natAbs) ≤ N →
    ∃ γ : Matrix (Fin (n+1)) (Fin (n+1)) ℤ, γ.det = 1 ∧
      ∃ k : ℤ, k ≠ 0 ∧ z ᵥ* γ = Pi.single 0 k := by
  induction N with
  | zero =>
    intro z hz h
    exfalso; apply hz; ext i
    have := Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 h) i (Finset.mem_univ _)
    simpa using this
  | succ N ih =>
    intro z hz h
    by_cases h2 : ∃ i j, i ≠ j ∧ z i ≠ 0 ∧ z j ≠ 0
    · have h3 : ∃ i j, i ≠ j ∧ z i ≠ 0 ∧ z j ≠ 0 ∧ (z i).natAbs ≤ (z j).natAbs := by
        obtain ⟨i, j, hij, hi, hj⟩ := h2
        rcases le_total (z i).natAbs (z j).natAbs with h | h
        · exact ⟨i, j, hij, hi, hj, h⟩
        · exact ⟨j, i, hij.symm, hj, hi, h⟩
      obtain ⟨i, j, hij, hi, hj, hle⟩ := h3
      obtain ⟨c, hc⟩ : ∃ c : ℤ, (z j + z i * c).natAbs < (z j).natAbs := by
        rcases le_total 0 (z i) with a | a <;> rcases le_total 0 (z j) with b | b
        · exact ⟨-1, by omega⟩
        · exact ⟨1, by omega⟩
        · exact ⟨1, by omega⟩
        · exact ⟨-1, by omega⟩
      have hT := vecMul_transv z i j c
      have hne : z ᵥ* Matrix.transvection i j c ≠ 0 := by
        intro h0
        have := congrFun h0 i
        rw [hT] at this
        simp [hij] at this
        exact hi this
      have hlt : ∑ k, ((z ᵥ* Matrix.transvection i j c) k).natAbs < ∑ k, (z k).natAbs := by
        apply Finset.sum_lt_sum
        · intro k _
          rw [hT]
          by_cases hk : k = j
          · subst hk; simpa using hc.le
          · simp [hk]
        · exact ⟨j, Finset.mem_univ _, by rw [hT]; simpa using hc⟩
      obtain ⟨γ, hd, k, hk, hγ⟩ := ih _ hne (by omega)
      refine ⟨Matrix.transvection i j c * γ, ?_, k, hk, ?_⟩
      · rw [Matrix.det_mul, hd, Matrix.det_transvection_of_ne i j hij c, one_mul]
      · rw [← Matrix.vecMul_vecMul]; exact hγ
    · push Not at h2
      obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
        by_contra hcon; push Not at hcon; exact hz (funext hcon)
      have hz' : z = Pi.single i (z i) := by
        ext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk]; exact h2 i k (Ne.symm hk) hi
      by_cases h0 : i = 0
      · subst h0
        exact ⟨1, by simp, z 0, hi, by simpa using hz'⟩
      · refine ⟨Matrix.transvection i 0 1 * Matrix.transvection 0 i (-1), ?_, z i, hi, ?_⟩
        · rw [Matrix.det_mul, Matrix.det_transvection_of_ne i 0 h0 1,
            Matrix.det_transvection_of_ne 0 i (Ne.symm h0) (-1), one_mul]
        rw [← Matrix.vecMul_vecMul, vecMul_transv, vecMul_transv]
        have z0 : z 0 = 0 := by rw [hz']; simp [Ne.symm h0]
        ext k
        by_cases hk : k = i
        · subst hk; simp [h0, z0]
        · by_cases hk0 : k = 0
          · subst hk0; simp [z0, hk]
          · have : z k = 0 := h2 i k (Ne.symm hk) hi
            simp [hk, hk0, this]

/-- every nonzero integer vector is a nonzero multiple of the first row of an element of SL(Z) -/
lemma exists_row {n : ℕ} (z : Fin (n+1) → ℤ) (hz : z ≠ 0) :
    ∃ γ : Matrix (Fin (n+1)) (Fin (n+1)) ℤ, γ.det = 1 ∧ ∃ k : ℤ, k ≠ 0 ∧ z = k • γ 0 := by
  obtain ⟨γ, hd, k, hk, h⟩ := exists_vecMul_eq_single _ z hz le_rfl
  refine ⟨γ.adjugate, ?_, k, hk, ?_⟩
  · rw [Matrix.det_adjugate, hd, one_pow]
  have h1 : z = (z ᵥ* γ) ᵥ* γ.adjugate := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, hd]; simp
  rw [h1, h, Matrix.single_vecMul]
  rfl

/-- Minkowski for boxes: a unimodular (or denser) lattice, given by the rows of `M`. -/
lemma minkowski {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (h0 : 0 < M.det) (h1 : M.det ≤ 1)
    (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i) (hr1 : 1 < ∏ i, r i) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ ∀ i, |((fun j => (z j : ℝ)) ᵥ* M) i| ≤ r i := by
  classical
  let f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.vecMulLinear M
  have hf : f = Matrix.toLin' Mᵀ := by
    ext x i; simp [f, Matrix.vecMulLinear]
  have hdet : LinearMap.det f = M.det := by rw [hf, LinearMap.det_toLin', Matrix.det_transpose]
  let B : Set (Fin n → ℝ) := Icc (-r) r
  let s : Set (Fin n → ℝ) := f ⁻¹' B
  let b := Pi.basisFun ℝ (Fin n)
  have fund := ZSpan.isAddFundamentalDomain' b (volume : Measure (Fin n → ℝ))
  have hvol : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, Real.volume_pi_Ico]; simp
  have hB : volume B = ENNReal.ofReal (2 ^ n * ∏ i, r i) := by
    rw [Real.volume_Icc_pi, ← ENNReal.ofReal_prod_of_nonneg]
    · congr 1
      have : ∀ i, r i - (-r) i = 2 * r i := fun i => by simp; ring
      simp_rw [this, Finset.prod_mul_distrib]; simp
    · intro i _; have := hr i; simp; linarith
  have key : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin n → ℝ) < volume s := by
    rw [hvol, one_mul, Measure.addHaar_preimage_linearMap _ (by rw [hdet]; exact h0.ne'), hdet, hB,
      ← ENNReal.ofReal_mul (abs_nonneg _)]
    have : (2 : ℝ≥0∞) ^ Module.finrank ℝ (Fin n → ℝ) = ENNReal.ofReal (2 ^ n) := by
      rw [ENNReal.ofReal_pow (by norm_num)]; simp
    rw [this]
    have hp : (0:ℝ) < 2 ^ n := by positivity
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
    rw [abs_of_pos (inv_pos.2 h0)]
    have : 1 ≤ (M.det)⁻¹ := (one_le_inv₀ h0).2 h1
    nlinarith [mul_pos hp (sub_pos.2 hr1), mul_nonneg (mul_pos hp (one_pos.trans hr1)).le (sub_nonneg.2 this)]
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund
    (s := s) (by
      intro x hx
      simp only [s, B, mem_preimage, mem_Icc, map_neg] at hx ⊢
      exact ⟨neg_le_neg hx.2, neg_le.1 hx.1⟩)
    ((convex_Icc _ _).linear_preimage f) key
  have hx' := (b.mem_span_iff_repr_mem ℤ (x : Fin n → ℝ)).1 x.2
  choose z hz using hx'
  have hzx : (fun j => (z j : ℝ)) = (x : Fin n → ℝ) := by
    ext j; simpa [b] using hz j
  refine ⟨z, ?_, ?_⟩
  · rintro rfl
    apply hx0
    ext j; rw [← hzx]; simp
  · intro i
    rw [hzx, abs_le]
    exact ⟨hx.1 i, hx.2 i⟩

section reduction

variable {m : ℕ}

abbrev RM (n : ℕ) := Fin n → Fin n → ℝ

noncomputable def cc (a : ℝ) (j : Fin (m+1)) : ℝ := if j = 0 then a else 1

noncomputable def wN (N : RM (m+2)) (i : Fin (m+1)) : ℝ := N i.succ 0 / N 0 0

noncomputable def mN (N : RM (m+2)) : RM (m+1) := fun i j =>
  cc (N 0 0) j * (N i.succ j.succ - N i.succ 0 / N 0 0 * N 0 j.succ)

lemma prod_cc (a : ℝ) : ∏ j : Fin (m+1), cc a j = a := by
  simp [cc]

lemma det_mN (N : RM (m+2)) (h : N 0 0 ≠ 0) :
    Matrix.det (Matrix.of (mN N)) = Matrix.det (Matrix.of N) := by
  let c : Fin (m+2) → ℝ := Fin.cons 0 (fun i => - (N i.succ 0 / N 0 0))
  let A : Matrix (Fin (m+2)) (Fin (m+2)) ℝ := Matrix.of fun i j => N i j + c i * N 0 j
  have hA : A.det = (Matrix.of N).det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c]) (by intro i j; simp [A])
  have h0 : ∀ i : Fin (m+1), A i.succ 0 = 0 := by
    intro i; simp [A, c]; field_simp; ring
  have h00 : A 0 0 = N 0 0 := by simp [A, c]
  have hA2 : A.det = N 0 0 * (A.submatrix (Fin.succAbove 0) Fin.succ).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ,
      Finset.sum_eq_zero (fun i _ => by rw [h0]; ring), add_zero, h00]
    simp
  have hm : Matrix.of (mN N) = (A.submatrix (Fin.succAbove 0) Fin.succ) *
      Matrix.diagonal (cc (N 0 0)) := by
    ext i j
    simp [Matrix.mul_diagonal, mN, A, c]; ring
  rw [← hA, hA2, hm, Matrix.det_mul, Matrix.det_diagonal, prod_cc]
  ring

/-- the row operation matrix -/
noncomputable def bigM (z : Fin (m+1) → ℤ) (γ : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) :
    Matrix (Fin (m+2)) (Fin (m+2)) ℤ :=
  Matrix.of (Fin.cons (Pi.single 0 1) (fun i => Fin.cons (z i) (γ i)))

lemma det_bigM (z : Fin (m+1) → ℤ) (γ : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) :
    (bigM z γ).det = γ.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have : (bigM z γ).submatrix Fin.succ (Fin.succAbove 0) = γ := by
    ext i j; simp [bigM]
  rw [this]
  simp [bigM]

/-- integer matrix acting on rows -/
noncomputable def act {n : ℕ} (γ : Matrix (Fin n) (Fin n) ℤ) (N : RM n) : RM n :=
  fun i j => ∑ k, (γ i k : ℝ) * N k j

lemma act_eq {n : ℕ} (γ : Matrix (Fin n) (Fin n) ℤ) (N : RM n) :
    Matrix.of (act γ N) = γ.map (Int.cast) * Matrix.of N := by
  ext i j; simp [act, Matrix.mul_apply]

lemma act_mul {n : ℕ} (γ δ : Matrix (Fin n) (Fin n) ℤ) (N : RM n) :
    act (γ * δ) N = act γ (act δ N) := by
  apply Matrix.of.injective
  rw [act_eq, act_eq, act_eq, ← Matrix.mul_assoc]
  congr 1
  exact Matrix.map_mul_intCast γ δ

lemma det_act {n : ℕ} (γ : Matrix (Fin n) (Fin n) ℤ) (h : γ.det = 1) (N : RM n) :
    (Matrix.of (act γ N)).det = (Matrix.of N).det := by
  rw [act_eq, Matrix.det_mul]
  have : (γ.map (Int.cast : ℤ → ℝ)).det = ((γ.det : ℤ) : ℝ) := by
    exact (Int.cast_det γ).symm
  rw [this, h]; simp

lemma act_bigM_zero (z : Fin (m+1) → ℤ) (γ) (N : RM (m+2)) : act (bigM z γ) N 0 = N 0 := by
  ext j
  simp [act, bigM, Fin.sum_univ_succ]

lemma act_bigM_succ (z : Fin (m+1) → ℤ) (γ) (N : RM (m+2)) (i j) :
    act (bigM z γ) N i.succ j = z i * N 0 j + ∑ k, (γ i k : ℝ) * N k.succ j := by
  simp [act, bigM, Fin.sum_univ_succ]

lemma wN_bigM (z : Fin (m+1) → ℤ) (γ) (N : RM (m+2)) (h : N 0 0 ≠ 0) (i) :
    wN (act (bigM z γ) N) i = z i + ∑ k, (γ i k : ℝ) * wN N k := by
  simp only [wN, act_bigM_zero, act_bigM_succ]
  rw [add_div, mul_div_assoc, div_self h, mul_one, Finset.sum_div]
  simp [mul_div_assoc]

lemma mN_bigM (z : Fin (m+1) → ℤ) (γ) (N : RM (m+2)) (h : N 0 0 ≠ 0) :
    mN (act (bigM z γ) N) = act γ (mN N) := by
  ext i j
  have hw := wN_bigM z γ N h i
  have h0 : act (bigM z γ) N 0 = N 0 := act_bigM_zero z γ N
  change cc (act (bigM z γ) N 0 0) j * (act (bigM z γ) N i.succ j.succ
    - wN (act (bigM z γ) N) i * act (bigM z γ) N 0 j.succ) = _
  rw [hw, h0, act_bigM_succ]
  simp only [act, mN, wN]
  have e : ∀ k, (γ i k : ℝ) * (cc (N 0 0) j * (N k.succ j.succ - N k.succ 0 / N 0 0 * N 0 j.succ))
    = cc (N 0 0) j * ((γ i k : ℝ) * N k.succ j.succ
      - ((γ i k : ℝ) * (N k.succ 0 / N 0 0)) * N 0 j.succ) := by intro k; ring
  simp_rw [e, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- the unimodular change of coordinates in one row -/
noncomputable def psi (v r : Fin (m+2) → ℝ) : Fin (m+2) → ℝ :=
  Fin.cons (r 0 / v 0) (fun j => cc (v 0) j * (r j.succ - r 0 / v 0 * v j.succ))

noncomputable def psiM (v : Fin (m+2) → ℝ) : Matrix (Fin (m+2)) (Fin (m+2)) ℝ :=
  Matrix.of (Fin.cons (Pi.single 0 (v 0)⁻¹) (fun i => Fin.cons (- cc (v 0) i * v i.succ / v 0)
    (Pi.single i (cc (v 0) i))))

lemma psi_eq (v r : Fin (m+2) → ℝ) : psi v r = Matrix.toLin' (psiM v) r := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [psi, psiM, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring
  · simp [psi, psiM, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.single_apply]; ring

lemma det_psiM (v : Fin (m+2) → ℝ) (h : v 0 ≠ 0) : (psiM v).det = 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have : (psiM v).submatrix Fin.succ (Fin.succAbove 0) = Matrix.diagonal (cc (v 0)) := by
    ext i j; simp [psiM, Matrix.diagonal_apply, Pi.single_apply, eq_comm]
  rw [this, Matrix.det_diagonal, prod_cc]
  simp [psiM, h]

lemma psi_mp (v : Fin (m+2) → ℝ) (h : v 0 ≠ 0) : MeasurePreserving (psi v) := by
  have e : psi v = Matrix.toLin' (psiM v) := funext (psi_eq v)
  rw [e]
  refine ⟨(LinearMap.continuous_of_finiteDimensional _).measurable, ?_⟩
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [det_psiM v h]; exact one_ne_zero),
    det_psiM v h]
  simp

lemma ae_coord_ne {n : ℕ} (i : Fin n) : ∀ᵐ v : Fin n → ℝ, v i ≠ 0 := by
  have := (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure ℝ)) i).ae
    (Measure.ae_ne volume (0:ℝ))
  exact this

lemma measurable_psi : Measurable (Function.uncurry (psi : (Fin (m+2) → ℝ) → _ → _)) := by
  rw [measurable_pi_iff]
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [Function.uncurry, psi, Fin.cons_zero]; fun_prop
  · simp only [Function.uncurry, psi, Fin.cons_succ, cc]
    by_cases h : i = 0 <;> simp only [h, ite_true, ite_false] <;> fun_prop

lemma big_mp : MeasurePreserving (fun N : RM (m+2) => (N 0, (wN N, mN N)))
    volume (volume.prod (volume.prod volume)) := by
  have h1 := volume_preserving_piFinSuccAbove (fun _ : Fin (m+2) => Fin (m+2) → ℝ) 0
  have h2 : MeasurePreserving
      (fun p : (Fin (m+2) → ℝ) × (Fin (m+1) → Fin (m+2) → ℝ) => (p.1, fun i => psi p.1 (p.2 i)))
      (volume.prod volume) (volume.prod volume) := by
    refine (MeasurePreserving.id volume).skew_product
      (g := fun v (r : Fin (m+1) → Fin (m+2) → ℝ) => fun i => psi v (r i)) ?_ ?_
    · rw [measurable_pi_iff]; intro i
      exact measurable_psi.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
    · filter_upwards [ae_coord_ne (0 : Fin (m+2))] with v hv
      exact (volume_preserving_pi (fun _ : Fin (m+1) => psi_mp v hv)).map_eq
  have h3 : MeasurePreserving (fun r : Fin (m+1) → Fin (m+2) → ℝ =>
      ((fun i => r i 0, fun i j => r i j.succ) : (Fin (m+1) → ℝ) × RM (m+1)))
      volume (volume.prod volume) := by
    have a := volume_preserving_pi (fun _ : Fin (m+1) =>
      volume_preserving_piFinSuccAbove (fun _ : Fin (m+2) => ℝ) 0)
    have b := volume_measurePreserving_arrowProdEquivProdArrow ℝ (Fin (m+1) → ℝ) (Fin (m+1))
    exact b.comp a
  exact ((MeasurePreserving.id volume).prod h3).comp (h2.comp h1)

/-- finite-volume reduction domains exist -/
def Red (n : ℕ) : Prop := ∃ F : Set (RM n), MeasurableSet F ∧ volume F < ∞ ∧
  ∀ᵐ N : RM n, 0 < (Matrix.of N).det → (Matrix.of N).det ≤ 1 →
    ∃ γ : Matrix (Fin n) (Fin n) ℤ, γ.det = 1 ∧ act γ N ∈ F

lemma red_one : Red 1 := by
  refine ⟨{N | 0 < N 0 0 ∧ N 0 0 ≤ 1}, ?_, ?_, ?_⟩
  · have hm : Measurable (fun N : RM 1 => N 0 0) :=
      (measurable_pi_apply 0).comp (measurable_pi_apply 0)
    exact hm (measurableSet_Ioc (a := (0:ℝ)) (b := 1))
  · refine lt_of_le_of_lt (measure_mono (t := Icc (fun _ _ => 0) (fun _ _ => 1)) ?_) ?_
    · rintro N ⟨a, b⟩
      constructor
      · intro i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact a.le
      · intro i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact b
    · exact isCompact_Icc.measure_lt_top
  · refine Eventually.of_forall fun N h0 h1 => ⟨1, by simp, ?_⟩
    simp only [Matrix.det_unique, Matrix.of_apply] at h0 h1
    simpa [act] using ⟨h0, h1⟩

/-- transposition preserves Lebesgue measure -/
lemma flip_mp (n : ℕ) : MeasurePreserving (fun (N : RM n) => (fun i j => N j i : RM n)) := by
  let f : RM n →ₗ[ℝ] RM n :=
    { toFun := fun N i j => N j i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hff : f ∘ₗ f = LinearMap.id := rfl
  have h1 : LinearMap.det f * LinearMap.det f = 1 := by
    rw [← LinearMap.det_comp, hff, LinearMap.det_id]
  have h2 : |LinearMap.det f| = 1 := by
    rcases mul_self_eq_one_iff.1 h1 with h | h <;> simp [h]
  refine ⟨(LinearMap.continuous_of_finiteDimensional f).measurable, ?_⟩
  change Measure.map f volume = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by intro h; simp [h] at h2), abs_inv, h2]
  simp

/-- a unimodular linear map preserves Lebesgue measure -/
lemma toLin_mp {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (h : g.det = 1) :
    MeasurePreserving (fun v : Fin n → ℝ => g *ᵥ v) := by
  refine ⟨(LinearMap.continuous_of_finiteDimensional (Matrix.toLin' g)).measurable, ?_⟩
  have := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := g) (by rw [h]; exact one_ne_zero)
  rw [h, inv_one, abs_one, ENNReal.ofReal_one, one_smul] at this
  exact this

lemma rmul_mp {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (h : g.det = 1) :
    MeasurePreserving (fun N : RM n => (fun i j => ∑ k, N i k * g k j : RM n)) := by
  have := volume_preserving_pi (fun _ : Fin n => toLin_mp gᵀ (by rw [Matrix.det_transpose, h]))
  convert this using 1
  ext N i j
  simp [Matrix.mulVec, dotProduct, mul_comm]

lemma lmul_mp {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (h : g.det = 1) :
    MeasurePreserving (fun N : RM n => (fun i j => ∑ k, g i k * N k j : RM n)) := by
  have := (flip_mp n).comp ((rmul_mp gᵀ (by rw [Matrix.det_transpose, h])).comp (flip_mp n))
  convert this using 1
  ext N i j
  simp [mul_comm]

lemma act_mp {n : ℕ} (γ : Matrix (Fin n) (Fin n) ℤ) (h : γ.det = 1) :
    MeasurePreserving (act γ) := by
  have := lmul_mp (γ.map (Int.cast : ℤ → ℝ)) (by
    rw [show (γ.map (Int.cast : ℤ → ℝ)).det = ((γ.det : ℤ) : ℝ) from (Int.cast_det γ).symm, h]
    simp)
  exact this

lemma red_succ (h : Red (m+1)) : Red (m+2) := by
  obtain ⟨F, hF, hFv, hcov⟩ := h
  let S : Set ((Fin (m+2) → ℝ) × ((Fin (m+1) → ℝ) × RM (m+1))) :=
    (Icc (fun _ => -2) (fun _ => 2)) ×ˢ ((Icc (fun _ => 0) (fun _ => 1)) ×ˢ F)
  have hS : MeasurableSet S := measurableSet_Icc.prod (measurableSet_Icc.prod hF)
  refine ⟨_, big_mp.measurable hS, ?_, ?_⟩
  · rw [big_mp.measure_preimage hS.nullMeasurableSet, Measure.prod_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top isCompact_Icc.measure_lt_top
      (ENNReal.mul_lt_top isCompact_Icc.measure_lt_top hFv)
  · have g1 : ∀ᵐ N : RM (m+2), N 0 0 ≠ 0 := by
      have := (Measure.quasiMeasurePreserving_eval
        (fun _ : Fin (m+2) => (volume : Measure (Fin (m+2) → ℝ))) 0).ae (ae_coord_ne 0)
      exact this
    have g2 := (Measure.quasiMeasurePreserving_snd.comp
      (Measure.quasiMeasurePreserving_snd.comp big_mp.quasiMeasurePreserving)).ae hcov
    have g3 : ∀ᵐ N : RM (m+2), ∀ γ : Matrix (Fin (m+2)) (Fin (m+2)) ℤ, γ.det = 1 →
        (act γ N 0 0 ≠ 0 ∧ (0 < (Matrix.of (mN (act γ N))).det →
          (Matrix.of (mN (act γ N))).det ≤ 1 →
          ∃ δ : Matrix (Fin (m+1)) (Fin (m+1)) ℤ, δ.det = 1 ∧ act δ (mN (act γ N)) ∈ F)) := by
      have : Countable (Matrix (Fin (m+2)) (Fin (m+2)) ℤ) :=
        inferInstanceAs (Countable (Fin (m+2) → Fin (m+2) → ℤ))
      rw [ae_all_iff]; intro γ
      by_cases hγ : γ.det = 1
      · filter_upwards [(act_mp γ hγ).quasiMeasurePreserving.ae (g1.and g2)] with N hN _
        exact hN
      · exact Eventually.of_forall fun N h => absurd h hγ
    filter_upwards [g3] with N hN h0 h1
    obtain ⟨z, hz, hzb⟩ := minkowski (Matrix.of N) h0 h1 (fun _ => 2) (by simp) (by
      simp; exact one_lt_pow₀ (by norm_num) (by simp))
    obtain ⟨γ, hγ, k, hk, hzk⟩ := exists_row z hz
    obtain ⟨n0, hN2⟩ := hN γ hγ
    set N1 := act γ N with hN1
    have hd : (Matrix.of (mN N1)).det = (Matrix.of N).det := by
      rw [det_mN N1 n0, hN1, det_act γ hγ]
    obtain ⟨δ, hδ, hδF⟩ := hN2 (by rw [hd]; exact h0) (by rw [hd]; exact h1)
    let t : Fin (m+1) → ℤ := fun i => - ⌊∑ k, (δ i k : ℝ) * wN N1 k⌋
    refine ⟨bigM t δ * γ, by rw [Matrix.det_mul, det_bigM, hδ, hγ, one_mul], ?_⟩
    rw [act_mul, ← hN1]
    change (_, _, _) ∈ S
    refine ⟨?_, ?_, ?_⟩
    · change act (bigM t δ) N1 0 ∈ _
      rw [act_bigM_zero]
      have hb : ∀ i, |N1 0 i| ≤ 2 := by
        intro i
        have e : ((fun j => (z j : ℝ)) ᵥ* Matrix.of N) i = k * N1 0 i := by
          simp [Matrix.vecMul, dotProduct, hN1, act, hzk, Finset.mul_sum, mul_assoc]
        have h2 := hzb i
        rw [e, abs_mul] at h2
        have h3 : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk
        nlinarith [abs_nonneg (N1 0 i)]
      exact ⟨fun i => (abs_le.1 (hb i)).1, fun i => (abs_le.1 (hb i)).2⟩
    · have e : ∀ i, wN (act (bigM t δ) N1) i = Int.fract (∑ k, (δ i k : ℝ) * wN N1 k) := by
        intro i; rw [wN_bigM _ _ _ n0]; simp only [t, Int.fract, Int.cast_neg]; ring
      exact ⟨fun i => (Int.fract_nonneg _).trans_eq (e i).symm,
        fun i => (e i).trans_le (Int.fract_lt_one _).le⟩
    · change mN (act (bigM t δ) N1) ∈ F
      rw [mN_bigM _ _ _ n0]; exact hδF

lemma red_all (n : ℕ) : Red (n+1) := by
  induction n with
  | zero => exact red_one
  | succ n ih => exact red_succ ih

end reduction

section

open scoped Pointwise

/-- a countable discrete subgroup has a Borel fundamental domain -/
lemma exists_fd {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [Countable Γ]
    [DiscreteTopology Γ] (μ : Measure G) :
    ∃ D, MeasurableSet D ∧ IsFundamentalDomain Γ.op D μ := by
  obtain ⟨V, hVo, hV⟩ : ∃ V : Set G, IsOpen V ∧ V ∩ Γ = {1} := by
    have h : IsOpen ({1} : Set Γ) := isOpen_discrete _
    obtain ⟨V, hV, hV1⟩ := isOpen_induced_iff.1 h
    refine ⟨V, hV, ?_⟩
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      have : (⟨x, h2⟩ : Γ) ∈ ({1} : Set Γ) := by rw [← hV1]; exact h1
      simpa using this
    · rintro rfl
      refine ⟨?_, Γ.one_mem⟩
      have : (1 : Γ) ∈ Subtype.val ⁻¹' V := by rw [hV1]; rfl
      exact this
  have h1V : (1 : G) ∈ V := by
    have : (1:G) ∈ V ∩ Γ := by rw [hV]; rfl
    exact this.1

  -- neighbourhoods on which the projection is injective
  have hnb : ∀ x : G, ∃ U : Set G, IsOpen U ∧ x ∈ U ∧ ∀ a ∈ U, ∀ b ∈ U, a⁻¹ * b ∈ Γ → a = b := by
    intro x
    have hc : Continuous fun p : G × G => p.1⁻¹ * p.2 := by fun_prop
    have ho : IsOpen ((fun p : G × G => p.1⁻¹ * p.2) ⁻¹' V) := hVo.preimage hc
    obtain ⟨A, B, hA, hB, hxA, hxB, hAB⟩ := isOpen_prod_iff.1 ho x x (by simpa using h1V)
    refine ⟨A ∩ B, hA.inter hB, ⟨hxA, hxB⟩, fun a ha b hb hab => ?_⟩
    have h2 : a⁻¹ * b ∈ V ∩ Γ := ⟨hAB (⟨ha.1, hb.2⟩ : (a, b) ∈ A ×ˢ B), hab⟩
    rw [hV] at h2
    exact (inv_mul_eq_one.1 h2)
  choose U hUo hxU hU using hnb
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable U hUo
  have hTU : ⋃ i ∈ T, U i = univ := by
    rw [hT]; exact eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, hxU x⟩
  have hTne : T.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have : (1:G) ∈ ⋃ i ∈ T, U i := by rw [hTU]; trivial
    simp [h] at this
  obtain ⟨e, he⟩ := hTc.exists_eq_range hTne
  have hcov : ∀ x, ∃ k, x ∈ U (e k) := by
    intro x
    have : x ∈ ⋃ i ∈ T, U i := by rw [hTU]; trivial
    simp only [mem_iUnion] at this
    obtain ⟨i, hi, hx⟩ := this
    rw [he] at hi
    obtain ⟨k, rfl⟩ := hi
    exact ⟨k, hx⟩
  let W : ℕ → Set G := fun k => ⋃ γ : Γ, (fun x => x * (γ : G)) ⁻¹' U (e k)
  have hW : ∀ k x, x ∈ W k ↔ ∃ γ : Γ, x * γ ∈ U (e k) := by intro k x; simp [W]
  have hWo : ∀ k, IsOpen (W k) := fun k => isOpen_iUnion fun γ =>
    (hUo _).preimage (continuous_mul_const _)
  let D : Set G := ⋃ k, (U (e k) \ ⋃ j ∈ Finset.range k, W j)
  have hD : MeasurableSet D := MeasurableSet.iUnion fun k =>
    (hUo _).measurableSet.diff (Finset.measurableSet_biUnion _ fun j _ => (hWo j).measurableSet)
  have hmemD : ∀ x, x ∈ D ↔ ∃ k, x ∈ U (e k) ∧ ∀ j < k, x ∉ W j := by
    intro x; simp [D]
  have hWinv : ∀ (k : ℕ) (x : G) (γ : Γ), x * (γ : G) ∈ W k ↔ x ∈ W k := by
    intro k x γ
    rw [hW, hW]
    constructor
    · rintro ⟨δ, h⟩; exact ⟨γ * δ, by simpa [mul_assoc] using h⟩
    · rintro ⟨δ, h⟩; exact ⟨γ⁻¹ * δ, by simpa [mul_assoc] using h⟩
  refine ⟨D, hD, IsFundamentalDomain.mk' hD.nullMeasurableSet fun x => ?_⟩
  classical
  have hex : ∃ k, x ∈ W k := by
    obtain ⟨k, hk⟩ := hcov x
    exact ⟨k, (hW _ _).2 ⟨1, by simpa using hk⟩⟩
  obtain ⟨γ, hγ⟩ := (hW _ _).1 (Nat.find_spec hex)
  have hact : ∀ g : Γ.op, g • x = x * (⟨MulOpposite.unop g.1, g.2⟩ : Γ) := fun g => rfl
  refine ⟨⟨MulOpposite.op γ.1, γ.2⟩, ?_, ?_⟩
  · change _ • x ∈ D
    rw [hact, hmemD]
    exact ⟨_, hγ, fun j hj h => Nat.find_min hex hj ((hWinv j x γ).1 h)⟩
  · intro g hg
    change g • x ∈ D at hg
    rw [hact, hmemD] at hg
    obtain ⟨k, hk, hk2⟩ := hg
    have hkf : k = Nat.find hex := by
      apply le_antisymm
      · by_contra hlt
        push Not at hlt
        exact hk2 _ hlt ((hWinv _ _ _).2 (Nat.find_spec hex))
      · exact Nat.find_min' hex ((hW _ _).2 ⟨_, hk⟩)
    subst hkf
    have := hU _ _ hk _ hγ (by
      have : (x * ((⟨MulOpposite.unop g.1, g.2⟩ : Γ) : G))⁻¹ * (x * γ)
        = (((⟨MulOpposite.unop g.1, g.2⟩ : Γ)⁻¹ * γ : Γ) : G) := by push_cast; group
      rw [this]; exact Subtype.mem _)
    have h3 := mul_left_cancel this
    apply Subtype.ext
    apply MulOpposite.unop_injective
    exact h3

end

section grp

variable {n : ℕ}

abbrev SLR (n : ℕ) := SpecialLinearGroup (Fin n) ℝ

instance : MeasurableSpace (SLR n) := borel _

instance : BorelSpace (SLR n) := ⟨rfl⟩

instance : PolishSpace (SLR n) :=
  haveI : PolishSpace (Matrix (Fin n) (Fin n) ℝ) := inferInstanceAs (PolishSpace (Fin n → Fin n → ℝ))
  (SpecialLinearGroup.isClosedEmbedding_val (n := Fin n) (R := ℝ)).polishSpace

instance : LocallyCompactSpace (SLR n) :=
  haveI : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℝ))
  (SpecialLinearGroup.isClosedEmbedding_val (n := Fin n) (R := ℝ)).locallyCompactSpace

def Gam (n : ℕ) : Subgroup (SLR n) := (SpecialLinearGroup.map (Int.castRingHom ℝ)).range

lemma gam_emb : Topology.IsClosedEmbedding
    (SpecialLinearGroup.map (n := Fin n) (Int.castRingHom ℝ)) :=
  Topology.IsClosedEmbedding.specialLinearGroup_map (n := Fin n) (f := Int.castRingHom ℝ)
    Int.isClosedEmbedding_coe_real

instance : Countable (SpecialLinearGroup (Fin n) ℤ) := by
  have : Countable (Matrix (Fin n) (Fin n) ℤ) := inferInstanceAs (Countable (Fin n → Fin n → ℤ))
  exact Subtype.countable

instance : Countable (Gam n) := (countable_range (SpecialLinearGroup.map (n := Fin n)
  (Int.castRingHom ℝ))).to_subtype

instance : IsClosed ((Gam n : Subgroup (SLR n)) : Set (SLR n)) := gam_emb.isClosed_range

instance : DiscreteTopology (Gam n) := by
  have e := (gam_emb (n := n)).isEmbedding.toHomeomorph
  exact e.symm.isEmbedding.discreteTopology

abbrev XX (n : ℕ) := SLR n ⧸ Gam n

end grp

section meas

open scoped Pointwise

variable {n : ℕ}

lemma redR (n : ℕ) : ∃ F : Set (RM (n+1)), MeasurableSet F ∧ volume F < ∞ ∧
    ∀ᵐ N : RM (n+1), 0 < (Matrix.of N).det → (Matrix.of N).det ≤ 1 →
      ∃ γ : Matrix (Fin (n+1)) (Fin (n+1)) ℤ, γ.det = 1 ∧
        (fun i j => ∑ k, N i k * (γ k j : ℝ) : RM (n+1)) ∈ F := by
  obtain ⟨F, hF, hv, hc⟩ := red_all n
  refine ⟨_, (flip_mp (n+1)).measurable hF, ?_, ?_⟩
  · rw [(flip_mp (n+1)).measure_preimage hF.nullMeasurableSet]; exact hv
  · filter_upwards [(flip_mp (n+1)).quasiMeasurePreserving.ae hc] with N hN h0 h1
    have e : (Matrix.of (fun i j => N j i)).det = (Matrix.of N).det :=
      Matrix.det_transpose (Matrix.of N)
    obtain ⟨γ, hγ, h⟩ := hN (by rw [e]; exact h0) (by rw [e]; exact h1)
    refine ⟨γᵀ, by rw [Matrix.det_transpose, hγ], ?_⟩
    change _ ∈ F
    convert h using 1
    ext i j
    simp [act, mul_comm]

/-- radial projection of matrices of positive determinant to SL -/
noncomputable def nrm (N : RM (n+1)) : SLR (n+1) :=
  if h : 0 < (Matrix.of N).det then
    ⟨((Matrix.of N).det ^ (-((n+1 : ℕ) : ℝ)⁻¹)) • Matrix.of N, by
      rw [Matrix.det_smul, Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul h.le, neg_mul,
        inv_mul_cancel₀ (by positivity), Real.rpow_neg_one, inv_mul_cancel₀ h.ne']⟩
  else 1

lemma nrm_val (N : RM (n+1)) (h : 0 < (Matrix.of N).det) :
    (nrm N : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
      = ((Matrix.of N).det ^ (-((n+1 : ℕ) : ℝ)⁻¹)) • Matrix.of N := by
  have : nrm N = ⟨((Matrix.of N).det ^ (-((n+1 : ℕ) : ℝ)⁻¹)) • Matrix.of N, by
      rw [Matrix.det_smul, Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul h.le, neg_mul,
        inv_mul_cancel₀ (by positivity), Real.rpow_neg_one, inv_mul_cancel₀ h.ne']⟩ := by
    unfold nrm; exact dite_eq_left h
  exact congrArg Subtype.val this

lemma val_mul (g h : SLR n) : ((g * h : SLR n) : Matrix (Fin n) (Fin n) ℝ)
    = (g : Matrix (Fin n) (Fin n) ℝ) * (h : Matrix (Fin n) (Fin n) ℝ) := rfl

lemma val_one : ((1 : SLR n) : Matrix (Fin n) (Fin n) ℝ) = 1 := rfl

lemma measurable_detRM : Measurable (fun N : RM (n+1) => (Matrix.of N).det) := by
  have : Continuous (fun N : RM (n+1) => (Matrix.of N).det) :=
    Continuous.matrix_det (A := fun N : RM (n+1) => Matrix.of N) continuous_id
  exact this.measurable

lemma measurable_nrm : Measurable (nrm : RM (n+1) → SLR (n+1)) := by
  have hemb : MeasurableEmbedding (fun g : SLR (n+1) =>
      (fun i j => (g : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) i j : RM (n+1))) := by
    have h : Topology.IsClosedEmbedding (fun g : SLR (n+1) =>
      (fun i j => (g : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) i j : RM (n+1))) :=
      SpecialLinearGroup.isClosedEmbedding_val (n := Fin (n+1)) (R := ℝ)
    exact h.measurableEmbedding
  rw [← hemb.measurable_comp_iff]
  have hS : MeasurableSet {N : RM (n+1) | 0 < (Matrix.of N).det} :=
    measurable_detRM (measurableSet_Ioi (a := (0:ℝ)))
  rw [measurable_pi_iff]; intro i
  rw [measurable_pi_iff]; intro j
  have e : (fun N : RM (n+1) => (nrm N : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) i j) =
      fun N => ({N : RM (n+1) | 0 < (Matrix.of N).det}.piecewise
        (fun N => ((Matrix.of N).det ^ (-((n+1 : ℕ) : ℝ)⁻¹)) * N i j)
        (fun _ => (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) i j)) N := by
    ext N
    by_cases h : 0 < (Matrix.of N).det
    · rw [Set.piecewise_eq_of_mem _ _ _ h, nrm_val N h]; rfl
    · have h1 : nrm N = 1 := by unfold nrm; exact dite_eq_right h
      rw [Set.piecewise_eq_of_notMem _ _ _ h, h1]; rfl
  change Measurable (fun N : RM (n+1) => (nrm N : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) i j)
  rw [e]
  refine Measurable.piecewise hS ?_ measurable_const
  exact (measurable_detRM.pow_const _).mul ((measurable_pi_apply j).comp (measurable_pi_apply i))

def SS (n : ℕ) : Set (RM (n+1)) := {N | 0 < (Matrix.of N).det ∧ (Matrix.of N).det ≤ 1}

lemma meas_SS : MeasurableSet (SS n) := measurable_detRM (measurableSet_Ioc (a := (0:ℝ)) (b := 1))

/-- the cone measure on SL -/
noncomputable def mu (n : ℕ) : Measure (SLR (n+1)) := (volume.restrict (SS n)).map nrm

instance : SFinite (mu n) := by unfold mu; infer_instance

def lm (g : SLR (n+1)) (N : RM (n+1)) : RM (n+1) :=
  fun i j => ∑ k, (g : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) i k * N k j

def rm (g : SLR (n+1)) (N : RM (n+1)) : RM (n+1) :=
  fun i j => ∑ k, N i k * (g : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) k j

lemma of_lm (g : SLR (n+1)) (N : RM (n+1)) : Matrix.of (lm g N) = g * Matrix.of N := by
  ext i j; simp [lm, Matrix.mul_apply]

lemma of_rm (g : SLR (n+1)) (N : RM (n+1)) : Matrix.of (rm g N) = Matrix.of N * g := by
  ext i j; simp [rm, Matrix.mul_apply]

lemma det_lm (g : SLR (n+1)) (N : RM (n+1)) : (Matrix.of (lm g N)).det = (Matrix.of N).det := by
  rw [of_lm, Matrix.det_mul, g.det_coe, one_mul]

lemma det_rm (g : SLR (n+1)) (N : RM (n+1)) : (Matrix.of (rm g N)).det = (Matrix.of N).det := by
  rw [of_rm, Matrix.det_mul, g.det_coe, mul_one]

lemma lm_mp (g : SLR (n+1)) : MeasurePreserving (lm g) := lmul_mp _ g.det_coe

lemma rm_mp (g : SLR (n+1)) : MeasurePreserving (rm g) := rmul_mp _ g.det_coe

lemma nrm_lm (g : SLR (n+1)) (N : RM (n+1)) (h : 0 < (Matrix.of N).det) :
    nrm (lm g N) = g * nrm N := by
  apply Subtype.ext
  refine Eq.trans ?_ (val_mul g (nrm N)).symm
  rw [nrm_val _ (by rw [det_lm]; exact h), nrm_val _ h, det_lm, of_lm,
    Matrix.mul_smul]

lemma nrm_rm (g : SLR (n+1)) (N : RM (n+1)) (h : 0 < (Matrix.of N).det) :
    nrm (rm g N) = nrm N * g := by
  apply Subtype.ext
  refine Eq.trans ?_ (val_mul (nrm N) g).symm
  rw [nrm_val _ (by rw [det_rm]; exact h), nrm_val _ h, det_rm, of_rm,
    Matrix.smul_mul]

lemma mu_apply {E : Set (SLR (n+1))} (hE : MeasurableSet E) :
    mu n E = volume (nrm ⁻¹' E ∩ SS n) := by
  rw [mu, Measure.map_apply measurable_nrm hE, Measure.restrict_apply (measurable_nrm hE)]

instance : (mu n).IsMulLeftInvariant := by
  refine ⟨fun g => ?_⟩
  ext E hE
  rw [Measure.map_apply (measurable_const_mul g) hE, mu_apply hE,
    mu_apply (measurable_const_mul g hE),
    ← (lm_mp g).measure_preimage ((measurable_nrm hE).inter meas_SS).nullMeasurableSet]
  congr 1
  ext N
  simp only [mem_inter_iff, mem_preimage, SS, mem_ofPred_eq, det_lm]
  constructor
  · rintro ⟨a, b⟩; exact ⟨by rw [nrm_lm g N b.1]; exact a, b⟩
  · rintro ⟨a, b⟩; exact ⟨by rw [nrm_lm g N b.1] at a; exact a, b⟩

instance : (mu n).IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  ext E hE
  rw [Measure.map_apply (measurable_mul_const g) hE, mu_apply hE,
    mu_apply (measurable_mul_const g hE),
    ← (rm_mp g).measure_preimage ((measurable_nrm hE).inter meas_SS).nullMeasurableSet]
  congr 1
  ext N
  simp only [mem_inter_iff, mem_preimage, SS, mem_ofPred_eq, det_rm]
  constructor
  · rintro ⟨a, b⟩; exact ⟨by rw [nrm_rm g N b.1]; exact a, b⟩
  · rintro ⟨a, b⟩; exact ⟨by rw [nrm_rm g N b.1] at a; exact a, b⟩

lemma mu_ne_zero : mu n ≠ 0 := by
  intro h
  have h1 : mu n univ = 0 := by rw [h]; rfl
  rw [mu_apply MeasurableSet.univ, preimage_univ, univ_inter] at h1
  -- the open set {0 < det < 1} is nonempty
  have hc : Continuous (fun N : RM (n+1) => (Matrix.of N).det) :=
    Continuous.matrix_det (A := fun N : RM (n+1) => Matrix.of N) continuous_id
  have ho : IsOpen {N : RM (n+1) | (Matrix.of N).det ∈ Ioo (0:ℝ) 1} := isOpen_Ioo.preimage hc
  have hne : {N : RM (n+1) | (Matrix.of N).det ∈ Ioo (0:ℝ) 1}.Nonempty := by
    refine ⟨fun i j => Matrix.diagonal (fun _ => (1/2:ℝ)) i j, ?_⟩
    have : (Matrix.of (fun i j => Matrix.diagonal (fun _ : Fin (n+1) => (1/2:ℝ)) i j)).det
        = (1/2)^(n+1) := by
      change (Matrix.diagonal (fun _ : Fin (n+1) => (1/2:ℝ))).det = _
      simp [Matrix.det_diagonal]
    simp only [mem_ofPred_eq]
    rw [this]
    exact ⟨by positivity, pow_lt_one₀ (by norm_num) (by norm_num) (by simp)⟩
  have := ho.measure_pos volume hne
  have hsub : {N : RM (n+1) | (Matrix.of N).det ∈ Ioo (0:ℝ) 1} ⊆ SS n :=
    fun N hN => ⟨hN.1, hN.2.le⟩
  exact this.ne' (measure_mono_null hsub h1)

lemma mem_Gam {g : SLR n} : g ∈ Gam n ↔ ∃ γ, SpecialLinearGroup.map (Int.castRingHom ℝ) γ = g :=
  Iff.rfl

lemma fd_finite {D : Set (SLR (n+1))} (hD : MeasurableSet D)
    (hfd : IsFundamentalDomain (Gam (n+1)).op D (mu n)) : mu n D < ∞ := by
  obtain ⟨F, hF, hv, hc⟩ := redR n
  refine lt_of_le_of_lt ?_ hv
  let T := nrm ⁻¹' D ∩ SS n
  have hT : MeasurableSet T := (measurable_nrm hD).inter meas_SS
  let G' := SpecialLinearGroup (Fin (n+1)) ℤ
  let q : G' → SLR (n+1) := SpecialLinearGroup.map (Int.castRingHom ℝ)
  have hqval : ∀ (γ : G') i j, (q γ : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) i j
      = ((γ : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) i j : ℝ) := fun γ i j => rfl
  have hqi : Function.Injective q := gam_emb.injective
  have hTF : volume T ≤ ∑' γ : G', volume (T ∩ rm (q γ) ⁻¹' F) := by
    calc volume T ≤ volume (⋃ γ : G', T ∩ rm (q γ) ⁻¹' F) := by
          apply measure_mono_ae
          filter_upwards [hc] with N hN hNT
          obtain ⟨γ, hγ, h⟩ := hN hNT.2.1 hNT.2.2
          exact mem_iUnion.2 ⟨⟨γ, hγ⟩, hNT, h⟩
      _ ≤ _ := measure_iUnion_le _
  -- translates are a.e. disjoint
  have hinv : ∀ γ : G', T ∩ rm (q γ) ⁻¹' F = rm (q γ) ⁻¹' ((rm (q γ)⁻¹ ⁻¹' T) ∩ F) := by
    intro γ
    have : ∀ N, rm (q γ)⁻¹ (rm (q γ) N) = N := by
      intro N
      apply Matrix.of.injective
      rw [of_rm, of_rm, Matrix.mul_assoc, ← val_mul, mul_inv_cancel, val_one, Matrix.mul_one]
    ext N; simp [this]
  have hTm : ∀ γ : G', MeasurableSet (rm (q γ)⁻¹ ⁻¹' T) := fun γ => (rm_mp _).measurable hT
  have hdis : Pairwise (Function.onFun (AEDisjoint (volume : Measure (RM (n+1))))
      fun γ : G' => (rm (q γ)⁻¹ ⁻¹' T) ∩ F) := by
    intro γ δ hne
    let a : (Gam (n+1)).op := ⟨MulOpposite.op (q γ), ⟨γ, rfl⟩⟩
    let b : (Gam (n+1)).op := ⟨MulOpposite.op (q δ), ⟨δ, rfl⟩⟩
    have hab : a ≠ b := by
      intro h
      apply hne; apply hqi
      exact MulOpposite.op_injective (congrArg Subtype.val h)
    have h0 : mu n ((fun x => x * (q γ)⁻¹) ⁻¹' D ∩ (fun x => x * (q δ)⁻¹) ⁻¹' D) = 0 := by
      have := hfd.aedisjoint hab
      have ea : ∀ c : G', ((⟨MulOpposite.op (q c), ⟨c, rfl⟩⟩ : (Gam (n+1)).op) • D)
          = (fun x => x * (q c)⁻¹) ⁻¹' D := by
        intro c; ext x; rw [Set.mem_smul_set_iff_inv_smul_mem]; rfl
      have h2 : mu n ((a • D) ∩ (b • D)) = 0 := this
      rw [ea, ea] at h2; exact h2
    rw [mu_apply ((measurable_mul_const _ hD).inter (measurable_mul_const _ hD))] at h0
    refine measure_mono_null ?_ h0
    rintro N ⟨⟨⟨h1, h1'⟩, -⟩, ⟨⟨h2, h2'⟩, -⟩⟩
    have hs : N ∈ SS n := by
      simpa only [SS, mem_ofPred_eq, det_rm] using h1'
    refine ⟨⟨?_, ?_⟩, hs⟩
    · change nrm N * _ ∈ D; rw [← nrm_rm _ _ hs.1]; exact h1
    · change nrm N * _ ∈ D; rw [← nrm_rm _ _ hs.1]; exact h2
  rw [mu_apply hD]
  calc volume T ≤ _ := hTF
    _ = ∑' γ : G', volume ((rm (q γ)⁻¹ ⁻¹' T) ∩ F) := by
        congr 1; ext γ
        rw [hinv, (rm_mp (q γ)).measure_preimage ((hTm γ).inter hF).nullMeasurableSet]
    _ = volume (⋃ γ : G', (rm (q γ)⁻¹ ⁻¹' T) ∩ F) :=
        (measure_iUnion₀ hdis fun γ => ((hTm γ).inter hF).nullMeasurableSet).symm
    _ ≤ volume F := measure_mono (iUnion_subset fun γ => inter_subset_right)

/-- SL_n(R)/SL_n(Z) carries an invariant ergodic probability measure, null sets being those with
null preimage. -/
theorem exists_haar (n : ℕ) : ∃ m : Measure (XX (n+1)), IsProbabilityMeasure m ∧
    ErgodicSMul (SLR (n+1)) (XX (n+1)) m ∧
    (∀ p : XX (n+1) → Prop, MeasurableSet {x | p x} → (∀ᵐ N : RM (n+1), N ∈ SS n → p (nrm N : SLR (n+1))) → ∀ᵐ x ∂m, p x) := by
  obtain ⟨D, hD, hfd⟩ := exists_fd (Gam (n+1)) (mu n)
  have hfin := fd_finite hD hfd
  let π : SLR (n+1) → XX (n+1) := fun g => (g : XX (n+1))
  have hπ : Measurable π := QuotientGroup.continuous_mk.measurable
  let m0 : Measure (XX (n+1)) := ((mu n).restrict D).map π
  have hm0 : SMulInvariantMeasure (SLR (n+1)) (XX (n+1)) m0 := by
    haveI : QuotientMeasureEqMeasurePreimage (mu n) m0 :=
      hfd.quotientMeasureEqMeasurePreimage_quotientMeasure
    haveI : HasFundamentalDomain (Gam (n+1)).op (SLR (n+1)) (mu n) := ⟨D, hfd⟩
    exact QuotientMeasureEqMeasurePreimage.smulInvariantMeasure_quotient (mu n)
  have hu : m0 univ = mu n D := by
    rw [Measure.map_apply hπ MeasurableSet.univ]; simp
  have hne : mu n D ≠ 0 := hfd.measure_ne_zero mu_ne_zero
  have hac : ∀ A : Set (XX (n+1)), MeasurableSet A → (m0 A = 0 ↔ mu n (π ⁻¹' A) = 0) := by
    intro A hA
    rw [Measure.map_apply hπ hA, Measure.restrict_apply (hπ hA)]
    constructor
    · intro h
      refine hfd.measure_zero_of_invariant _ (fun g => ?_) h
      ext x
      rw [Set.mem_smul_set_iff_inv_smul_mem]
      have : π (g⁻¹ • x) = π x := by
        apply QuotientGroup.eq.2
        change (x * _)⁻¹ * x ∈ _
        have h2 : (MulOpposite.unop (g⁻¹ : (Gam (n+1)).op).1) ∈ Gam (n+1) := (g⁻¹).2
        simpa using h2
      simp only [mem_preimage, this]
    · exact fun h => measure_mono_null inter_subset_left h
  let m : Measure (XX (n+1)) := (mu n D)⁻¹ • m0
  have hc0 : (mu n D)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hfin.ne
  have hm : ∀ A : Set (XX (n+1)), MeasurableSet A → (m A = 0 ↔ mu n (π ⁻¹' A) = 0) := by
    intro A hA
    rw [← hac A hA]
    simp [m, hfin.ne]
  have hprob : IsProbabilityMeasure m := ⟨by
    simp only [m, smul_apply, hu, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hne hfin.ne⟩
  have hsm : SMulInvariantMeasure (SLR (n+1)) (XX (n+1)) m := ⟨fun g s hs => by
    simp only [m, smul_apply]; rw [hm0.measure_preimage_smul g hs]⟩
  refine ⟨m, hprob, ⟨fun {s} hs hinv => ?_⟩, ?_⟩
  · have h1 : EventuallyEmptyOrUniv (π ⁻¹' s) (ae (mu n)) := by
      refine ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G := SLR (n+1)) (hπ hs) fun g => ?_
      have h2 := hinv g
      rw [ae_eq_set] at h2 ⊢
      have hgs : MeasurableSet ((fun x : XX (n+1) => g • x) ⁻¹' s) := measurable_const_smul g hs
      exact ⟨(hm _ (hgs.diff hs)).1 h2.1, (hm _ (hs.diff hgs)).1 h2.2⟩
    rw [eventuallyEmptyOrUniv_iff] at h1 ⊢
    rcases h1.symm with h | h
    · right
      have h2 : mu n (π ⁻¹' s) = 0 := measure_eq_zero_iff_ae_notMem.2 h
      exact measure_eq_zero_iff_ae_notMem.1 ((hm s hs).2 h2)
    · left
      exact mem_ae_iff.2 ((hm _ hs.compl).2 (mem_ae_iff.1 h))
  · intro p hpm hp
    have h1 : ∀ᵐ N ∂(volume.restrict (SS n)), p (π (nrm N)) :=
      (ae_restrict_iff' meas_SS).2 hp
    have h2 : ∀ᵐ g ∂(mu n), p (π g) :=
      (ae_map_iff measurable_nrm.aemeasurable (hπ hpm)).2 h1
    exact mem_ae_iff.2 ((hm _ hpm.compl).2 (mem_ae_iff.1 h2))

end meas

section mautner

open scoped InnerProductSpace

variable {n : ℕ}

/-- elementary matrices -/
noncomputable def ee {n : ℕ} {i j : Fin n} (h : i ≠ j) (c : ℝ) : SLR n :=
  SpecialLinearGroup.transvection h c

noncomputable def dd {n : ℕ} {i j : Fin n} (h : i ≠ j) (a : ℝ) (ha : a ≠ 0) : SLR n :=
  SpecialLinearGroup.diag2n h a ha

/-- action on vectors -/
def vact {n : ℕ} (g : SLR n) (v : Fin n → ℝ) : Fin n → ℝ :=
  (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v

lemma vact_mul (g h : SLR n) (v) : vact (g * h) v = vact g (vact h v) := by
  change (((g : Matrix (Fin n) (Fin n) ℝ) * (h : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v) = _
  rw [← Matrix.mulVec_mulVec]; rfl

lemma vact_ext {g h : SLR n} (H : ∀ v, vact g v = vact h v) : g = h := by
  apply Subtype.ext
  exact Matrix.ext_of_mulVec_single fun i => H _

lemma vact_ee {i j : Fin n} (h : i ≠ j) (c : ℝ) (v : Fin n → ℝ) (k : Fin n) :
    vact (ee h c) v k = v k + if k = i then c * v j else 0 := by
  change ((1 + Matrix.single i j c) *ᵥ v) k = _
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
  congr 1
  by_cases hk : k = i
  · subst hk; simp [Matrix.mulVec, dotProduct, Matrix.single_apply]
  · simp [Matrix.mulVec, dotProduct, Matrix.single_apply, hk, Ne.symm hk]

lemma vact_dd {i j : Fin n} (h : i ≠ j) (a : ℝ) (ha : a ≠ 0) (v : Fin n → ℝ) (k : Fin n) :
    vact (dd h a ha) v k = (if k = i then a else if k = j then a⁻¹ else 1) * v k := by
  change ((Matrix.diagonal _) *ᵥ v) k = _
  rw [Matrix.mulVec_diagonal]

lemma ee_zero {i j : Fin n} (h : i ≠ j) : ee h 0 = 1 :=
  SpecialLinearGroup.transvection_coeff_zero h

lemma ee_add {i j : Fin n} (h : i ≠ j) (a b : ℝ) : ee h (a + b) = ee h a * ee h b :=
  SpecialLinearGroup.transvection_add h a b

lemma ee_inv {i j : Fin n} (h : i ≠ j) (a : ℝ) : (ee h a)⁻¹ = ee h (-a) :=
  SpecialLinearGroup.transvection_inv h a

lemma continuous_ee {i j : Fin n} (h : i ≠ j) : Continuous (ee h) := by
  refine Continuous.subtype_mk (f := fun c : ℝ => Matrix.transvection i j c) ?_ _
  unfold Matrix.transvection
  refine continuous_const.add ?_
  refine continuous_matrix fun a b => ?_
  have e : (fun c : ℝ => Matrix.single i j c a b) = fun c => if i = a ∧ j = b then c else 0 :=
    funext fun c => Matrix.single_apply ..
  change Continuous (fun c : ℝ => Matrix.single i j c a b)
  rw [e]
  split_ifs <;> fun_prop

/-- the basic SL2 identity -/
lemma key_id {i j : Fin n} (h : i ≠ j) (a c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) :
    ee h.symm ((a⁻¹ - 1) / c) * ee h c * ee h.symm ((a - 1) / c) = dd h a ha * ee h (c / a) := by
  apply vact_ext; intro v; ext k
  simp only [vact_mul, vact_ee, vact_dd]
  by_cases h1 : k = i
  · subst h1; simp [h, h.symm]; field_simp; ring
  · by_cases h2 : k = j
    · subst h2; simp [h, h.symm]; field_simp; ring
    · simp [h1, h2]

lemma dd_conj {i j p q : Fin n} (h : i ≠ j) (hpq : p ≠ q) (a : ℝ) (ha : a ≠ 0) (r : ℝ) :
    dd h a ha * ee hpq r = ee hpq ((if p = i then a else if p = j then a⁻¹ else 1) * r /
      (if q = i then a else if q = j then a⁻¹ else 1)) * dd h a ha := by
  apply vact_ext; intro v; ext k
  simp only [vact_mul, vact_ee, vact_dd]
  have hq : (if q = i then a else if q = j then a⁻¹ else 1) ≠ 0 := by
    split_ifs <;> simp [ha]
  by_cases h1 : k = p
  · subst h1; simp only [ite_true]; field_simp
  · simp [h1]

lemma comm_id {i j k : Fin n} (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j) (r : ℝ) :
    ee hij r = ee hik r * ee hkj 1 * ee hik (-r) * ee hkj (-1) := by
  apply vact_ext; intro v; ext l
  simp only [vact_mul, vact_ee]
  by_cases h1 : l = i
  · subst h1; simp [hik, hkj, hij, hkj.symm, hij.symm, hik.symm]; ring
  · by_cases h2 : l = k
    · subst h2; simp [hik, hkj, hij, hkj.symm, hij.symm, hik.symm]
    · simp [h1, h2]

/-- the rotation-like element -/
noncomputable def bb {i j : Fin n} (h : i ≠ j) (t : ℝ) : SLR n :=
  ee h.symm (-t⁻¹) * ee h t * ee h.symm (-t⁻¹)

lemma ee_bb {i j : Fin n} (h : i ≠ j) (t : ℝ) :
    ee h t = ee h.symm t⁻¹ * bb h t * ee h.symm t⁻¹ := by
  unfold bb
  rw [← ee_inv]; group

lemma bb_conj {i j : Fin n} (h : i ≠ j) (t r : ℝ) (ht : t ≠ 0) :
    ee h r * bb h t = bb h t * ee h.symm (- r / t ^ 2) := by
  apply vact_ext; intro v; ext k
  simp only [bb, vact_mul, vact_ee]
  by_cases h1 : k = i
  · subst h1; simp [h, h.symm]; field_simp; ring
  · by_cases h2 : k = j
    · subst h2; simp [h, h.symm]; field_simp; ring
    · simp [h1, h2]

/-- a strongly continuous isometric representation on a real Hilbert space -/
structure Rep (n : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  ρ : SLR n → H → H
  one : ∀ f, ρ 1 f = f
  mul : ∀ g h f, ρ (g * h) f = ρ g (ρ h f)
  inner : ∀ g f h, ⟪ρ g f, ρ g h⟫_ℝ = ⟪f, h⟫_ℝ
  cont : ∀ f, Continuous fun g => ρ g f

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (R : Rep n H)

lemma Rep.inv_inner (g : SLR n) (f h : H) : ⟪R.ρ g f, h⟫_ℝ = ⟪f, R.ρ g⁻¹ h⟫_ℝ := by
  rw [← R.inner g f, ← R.mul, mul_inv_cancel, R.one]

lemma Rep.norm (g : SLR n) (f : H) : ‖R.ρ g f‖ = ‖f‖ := by
  have := R.inner g f f
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

lemma Rep.fix_of_inner {g : SLR n} {w : H} (h : ⟪R.ρ g w, w⟫_ℝ = ‖w‖ ^ 2) : R.ρ g w = w := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, @norm_sub_sq_real, h, R.norm]; ring

lemma Rep.fix_inv {g : SLR n} {w : H} (h : R.ρ g w = w) : R.ρ g⁻¹ w = w := by
  conv_lhs => rw [← h]
  rw [← R.mul, inv_mul_cancel, R.one]

lemma Rep.ee_tendsto {i j : Fin n} (h : i ≠ j) (f : H) :
    Tendsto (fun c => R.ρ (ee h c) f) (𝓝 0) (𝓝 f) := by
  have := ((R.cont f).comp (continuous_ee h)).tendsto 0
  change Tendsto (fun c => R.ρ (ee h c) f) (𝓝 0) (𝓝 (R.ρ (ee h 0) f)) at this
  rwa [ee_zero, R.one] at this

/-- Mautner phenomenon -/
theorem Rep.mautner {i j : Fin n} (h : i ≠ j) {w : H} (hw : ∀ r, R.ρ (ee h r) w = w) :
    ∀ g, R.ρ g w = w := by
  -- diagonal part
  have hd : ∀ a (ha : a ≠ 0), R.ρ (dd h.symm a ha) w = w := by
    intro a ha
    apply R.fix_of_inner
    have h1 : ∀ c : ℝ, c ≠ 0 → ⟪R.ρ (ee h.symm c) w, w⟫_ℝ
        = ⟪R.ρ (dd h.symm a ha) (R.ρ (ee h.symm (c / a)) w), w⟫_ℝ := by
      intro c hc
      rw [← R.mul, ← key_id h.symm a c ha hc, R.mul, R.mul, hw,
        R.inv_inner (ee _ ((a⁻¹ - 1) / c)), ee_inv, hw]
    have t1 : Tendsto (fun c => ⟪R.ρ (ee h.symm c) w, w⟫_ℝ) (𝓝[≠] 0) (𝓝 (‖w‖ ^ 2)) := by
      have := ((R.ee_tendsto h.symm w).inner (𝕜 := ℝ) (tendsto_const_nhds (x := w)))
      rw [real_inner_self_eq_norm_sq] at this
      exact this.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (fun c => ⟪R.ρ (dd h.symm a ha) (R.ρ (ee h.symm (c / a)) w), w⟫_ℝ) (𝓝[≠] 0)
        (𝓝 ⟪R.ρ (dd h.symm a ha) w, w⟫_ℝ) := by
      simp only [R.inv_inner (dd h.symm a ha)]
      have h0 : Tendsto (fun c : ℝ => c / a) (𝓝 0) (𝓝 0) := by
        have : Continuous fun c : ℝ => c / a := by fun_prop
        simpa using this.tendsto 0
      exact (((R.ee_tendsto h.symm w).comp h0).inner (𝕜 := ℝ) tendsto_const_nhds).mono_left
        nhdsWithin_le_nhds
    refine tendsto_nhds_unique (t2.congr' ?_) t1
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact (h1 c hc).symm
  -- contracted root groups
  have hcontr : ∀ {p q : Fin n} (hpq : p ≠ q), (∀ s : ℝ, 0 < s → ∃ a, ∃ _ : a ≠ 0,
      (if p = j then a else if p = i then a⁻¹ else 1) /
      (if q = j then a else if q = i then a⁻¹ else 1) = s) → ∀ r, R.ρ (ee hpq r) w = w := by
    intro p q hpq hs r
    apply R.fix_of_inner
    have h1 : ∀ s : ℝ, 0 < s → ⟪R.ρ (ee hpq (s * r)) w, w⟫_ℝ = ⟪R.ρ (ee hpq r) w, w⟫_ℝ := by
      intro s hs0
      obtain ⟨a, ha, hsa⟩ := hs s hs0
      have h2 := dd_conj h.symm hpq a ha r
      have h3 : R.ρ (dd h.symm a ha) (R.ρ (ee hpq r) w) = R.ρ (ee hpq (s * r)) w := by
        rw [← R.mul, h2, R.mul, hd]
        congr 2
        rw [← hsa]; ring
      rw [← h3, R.inv_inner, R.fix_inv (hd a ha)]
    have t1 : Tendsto (fun s : ℝ => ⟪R.ρ (ee hpq (s * r)) w, w⟫_ℝ) (𝓝[>] 0) (𝓝 (‖w‖ ^ 2)) := by
      have h0 : Tendsto (fun s : ℝ => s * r) (𝓝 0) (𝓝 0) := by
        have : Continuous fun c : ℝ => c * r := by fun_prop
        simpa using this.tendsto 0
      have := (((R.ee_tendsto hpq w).comp h0).inner (𝕜 := ℝ) (tendsto_const_nhds (x := w)))
      rw [real_inner_self_eq_norm_sq] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) t1
    filter_upwards [self_mem_nhdsWithin] with s hs0
    exact (h1 s hs0).symm
  have hall : ∀ {p q : Fin n} (hpq : p ≠ q) r, R.ρ (ee hpq r) w = w := by
    have hj : ∀ {q : Fin n} (hq : j ≠ q) r, R.ρ (ee hq r) w = w := by
      intro q hq
      apply hcontr hq
      intro s hs
      by_cases h1 : q = i
      · refine ⟨√s, (Real.sqrt_pos.2 hs).ne', ?_⟩
        simp [h1, h, h.symm, Real.mul_self_sqrt hs.le]
      · exact ⟨s, hs.ne', by simp [h1, hq.symm]⟩
    have hj' : ∀ {q : Fin n} (hq : q ≠ j) r, R.ρ (ee hq r) w = w := by
      intro q hq
      apply hcontr hq
      intro s hs
      by_cases h1 : q = i
      · subst h1; refine ⟨(√s)⁻¹, inv_ne_zero (Real.sqrt_pos.2 hs).ne', ?_⟩
        simp [h, Real.mul_self_sqrt hs.le]
      · exact ⟨s⁻¹, inv_ne_zero hs.ne', by simp [h1, hq]⟩
    intro p q hpq r
    by_cases hp : p = j
    · subst hp; exact hj hpq r
    by_cases hq : q = j
    · subst hq; exact hj' hpq r
    rw [comm_id hp (Ne.symm hq) hpq r, R.mul, R.mul, R.mul, hj, hj', hj, hj']
  have hdall : ∀ {p q : Fin n} (hpq : p ≠ q) a (ha : a ≠ 0), R.ρ (dd hpq a ha) w = w := by
    intro p q hpq a ha
    have h1 := key_id hpq a 1 ha one_ne_zero
    have h2 : R.ρ (dd hpq a ha * ee hpq (1 / a)) w = w := by
      rw [← h1, R.mul, R.mul, hall, hall, hall]
    rw [R.mul, hall] at h2; exact h2
  intro g
  have : Nontrivial (Fin n) := ⟨⟨i, j, h⟩⟩
  refine SpecialLinearGroup.diagonal_transvection_induction' (fun g => R.ρ g w = w) g ?_ ?_ ?_
  · intro p q hpq c hc; exact hdall hpq c hc
  · intro p q hpq c; exact hall hpq c
  · intro A B hA hB; rw [R.mul, hB, hA]

/-- mixing along an elementary one-parameter group -/
theorem Rep.mixing [CompleteSpace H] {i j : Fin n} (h : i ≠ j) (f v : H)
    (hv : ∀ w, (∀ g, R.ρ g w = w) → ⟪w, v⟫_ℝ = 0) :
    Tendsto (fun t => ⟪R.ρ (ee h t) f, v⟫_ℝ) atTop (𝓝 0) := by
  have hinvt : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hsub : ∀ g f f', ‖R.ρ g f - R.ρ g f'‖ = ‖f - f'‖ := by
    intro g f f'
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), @norm_sub_sq_real, @norm_sub_sq_real, R.inner,
      R.norm, R.norm]
  have hF : ∀ v, (∀ w, (∀ g, R.ρ g w = w) → ⟪w, v⟫_ℝ = 0) →
      Tendsto (fun t => ⟪R.ρ (bb h t) f, v⟫_ℝ) atTop (𝓝 0) := by
    intro v hv
    rw [tendsto_iff_ultrafilter]
    intro U hU
    -- weak limit
    let F : ℝ → WeakDual ℝ H := fun t =>
      StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (R.ρ (bb h t) f))
    have hK := WeakDual.isCompact_closedBall (𝕜 := ℝ) (0 : StrongDual ℝ H) ‖f‖
    obtain ⟨ℓ, -, hℓ⟩ := hK.ultrafilter_le_nhds (U.map F) (by
      rw [Filter.le_principal_iff]
      change F ⁻¹' _ ∈ U
      refine Filter.mem_of_superset Filter.univ_mem fun t _ => ?_
      change InnerProductSpace.toDual ℝ H (R.ρ (bb h t) f) ∈ Metric.closedBall 0 ‖f‖
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, R.norm])
    obtain ⟨w, hw⟩ := (InnerProductSpace.toDual ℝ H).surjective (WeakDual.toStrongDual ℓ)
    have hlim : ∀ z, Tendsto (fun t => ⟪R.ρ (bb h t) f, z⟫_ℝ) U (𝓝 ⟪w, z⟫_ℝ) := by
      intro z
      have h1 : Tendsto (fun x : WeakDual ℝ H => x z) (𝓝 ℓ) (𝓝 (ℓ z)) :=
        (WeakDual.eval_continuous z).tendsto ℓ
      have h2 : Tendsto F U (𝓝 ℓ) := hℓ
      have h3 := h1.comp h2
      have h4 : ℓ z = ⟪w, z⟫_ℝ := by
        have := congrArg (fun x : StrongDual ℝ H => x z) hw
        simpa using this.symm
      rw [h4] at h3
      exact h3
    have hwinv : ∀ r, R.ρ (ee h r) w = w := by
      intro r
      refine ext_inner_right ℝ fun z => ?_
      rw [R.inv_inner]
      refine tendsto_nhds_unique (hlim _) ?_
      have h0 : Tendsto (fun t : ℝ => - r / t ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
      have h1 : Tendsto (fun t => ⟪R.ρ (bb h t) (R.ρ (ee h.symm (-r / t^2)) f), z⟫_ℝ
          - ⟪R.ρ (bb h t) f, z⟫_ℝ) atTop (𝓝 0) := by
        have h2 : Tendsto (fun t => ‖R.ρ (ee h.symm (-r / t^2)) f - f‖ * ‖z‖) atTop (𝓝 0) := by
          have := (((R.ee_tendsto h.symm f).comp h0).sub_const f).norm.mul_const ‖z‖
          simpa using this
        refine squeeze_zero_norm (fun t => ?_) h2
        rw [← inner_sub_left]
        refine (norm_inner_le_norm _ _).trans ?_
        rw [hsub]
      have h2 := (h1.mono_left hU).add (hlim z)
      rw [zero_add] at h2
      refine h2.congr' ?_
      filter_upwards [hU (eventually_gt_atTop 0)] with t ht
      rw [sub_add_cancel, ← R.mul, ← bb_conj h t r (ne_of_gt ht), R.mul, R.inv_inner]
    have := hlim v
    rw [hv w (R.mautner h hwinv)] at this
    exact this
  have h1 := hF v hv
  have h2 : Tendsto (fun t => ⟪R.ρ (ee h t) f, v⟫_ℝ - ⟪R.ρ (bb h t) f, v⟫_ℝ) atTop (𝓝 0) := by
    have h3 : Tendsto (fun t : ℝ => ‖R.ρ (ee h.symm t⁻¹) f - f‖ * ‖v‖
        + ‖f‖ * ‖R.ρ (ee h.symm (-t⁻¹)) v - v‖) atTop (𝓝 0) := by
      have a := (((R.ee_tendsto h.symm f).comp hinvt).sub_const f).norm.mul_const ‖v‖
      have hn : Tendsto (fun t : ℝ => -t⁻¹) atTop (𝓝 0) := by simpa using hinvt.neg
      have b := (((R.ee_tendsto h.symm v).comp hn).sub_const v).norm.const_mul ‖f‖
      simpa using a.add b
    refine squeeze_zero_norm (fun t => ?_) h3
    have e : ⟪R.ρ (ee h t) f, v⟫_ℝ - ⟪R.ρ (bb h t) f, v⟫_ℝ =
        ⟪R.ρ (bb h t) (R.ρ (ee h.symm t⁻¹) f) - R.ρ (bb h t) f, R.ρ (ee h.symm (-t⁻¹)) v⟫_ℝ
        + ⟪R.ρ (bb h t) f, R.ρ (ee h.symm (-t⁻¹)) v - v⟫_ℝ := by
      conv_lhs => rw [ee_bb h t]
      rw [R.mul, R.mul, R.inv_inner, ee_inv, inner_sub_left, inner_sub_right]; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_inner_le_norm _ _).trans ?_
      rw [hsub, R.norm]
    · refine (norm_inner_le_norm _ _).trans ?_
      rw [R.norm]
  simpa using h2.add h1

end mautner

section mixX

open scoped InnerProductSpace

variable {n : ℕ} (m : Measure (XX n)) [IsProbabilityMeasure m] [ErgodicSMul (SLR n) (XX n) m]

instance : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

/-- the Koopman representation -/
noncomputable def koop : Rep n (Lp ℝ 2 m) where
  ρ g f := DomMulAct.mk g⁻¹ • f
  one f := by rw [inv_one]; exact one_smul _ f
  mul g h f := by
    rw [smul_smul, _root_.mul_inv_rev]; rfl
  inner g f h := by
    have key : ∀ a b : Lp ℝ 2 m, ⟪a, b⟫_ℝ = (‖a + b‖ ^ 2 - ‖a‖ ^ 2 - ‖b‖ ^ 2) / 2 := by
      intro a b; rw [@norm_add_sq_real]; ring
    rw [key, key, ← DomMulAct.smul_Lp_add, DomMulAct.norm_smul_Lp, DomMulAct.norm_smul_Lp,
      DomMulAct.norm_smul_Lp]
  cont f := by
    have h1 : Continuous fun g : SLR n => DomMulAct.mk g⁻¹ :=
      DomMulAct.continuous_mk.comp continuous_inv
    have h2 : ContinuousSMul (SLR n)ᵈᵐᵃ (Lp ℝ 2 m) := Lp.instContinuousSMulDomMulAct
    exact h1.smul continuous_const

lemma invariant_const (w : Lp ℝ 2 m) (hw : ∀ g, (koop m).ρ g w = w) :
    ∃ c : ℝ, w =ᵐ[m] fun _ => c := by
  refine exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU => ?_
  have hn : NullMeasurableSet (w ⁻¹' U) m :=
    (Lp.aestronglyMeasurable w).aemeasurable.nullMeasurable hU
  have h1 := aeconst_of_forall_preimage_smul_ae_eq (SLR n) hn fun g => by
    have h2 := hw g⁻¹
    have h3 : (koop m).ρ g⁻¹ w = DomMulAct.mk g • w := by
      change DomMulAct.mk (g⁻¹)⁻¹ • w = _
      rw [inv_inv]
    rw [h3] at h2
    have h4 := DomMulAct.smul_Lp_ae_eq (DomMulAct.mk g) w
    rw [h2] at h4
    filter_upwards [h4] with x hx
    change w (g • x) ∈ U ↔ w x ∈ U
    rw [hx]; rfl
  rw [eventuallyEmptyOrUniv_iff] at h1
  exact h1

theorem mix_sets {i j : Fin n} (h : i ≠ j) {A B : Set (XX n)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    Tendsto (fun t : ℝ => m.real (A ∩ (fun x => ee h (-t) • x) ⁻¹' B)) atTop
      (𝓝 (m.real A * m.real B)) := by
  let ind : ∀ {S : Set (XX n)}, MeasurableSet S → Lp ℝ 2 m := fun hS =>
    indicatorConstLp 2 hS (measure_ne_top m _) (1:ℝ)
  let v : Lp ℝ 2 m := ind hA - m.real A • ind MeasurableSet.univ
  have hinner : ∀ {S T : Set (XX n)} (hS : MeasurableSet S) (hT : MeasurableSet T),
      ⟪ind hS, ind hT⟫_ℝ = m.real (S ∩ T) := by
    intro S T hS hT
    rw [L2.inner_indicatorConstLp_one]
    rw [setIntegral_congr_ae (g := T.indicator fun _ => (1:ℝ)) hS
      (indicatorConstLp_coeFn.mono fun x hx _ => hx)]
    rw [setIntegral_indicator hT]; simp
  have hv : ∀ w, (∀ g, (koop m).ρ g w = w) → ⟪w, v⟫_ℝ = 0 := by
    intro w hw
    obtain ⟨c, hc⟩ := invariant_const m w hw
    rw [real_inner_comm]
    simp only [v]
    rw [inner_sub_left, real_inner_smul_left, L2.inner_indicatorConstLp_one,
      L2.inner_indicatorConstLp_one, setIntegral_congr_ae hA (hc.mono fun x hx _ => hx),
      setIntegral_congr_ae MeasurableSet.univ (hc.mono fun x hx _ => hx)]
    simp
  have hρ : ∀ t : ℝ, (koop m).ρ (ee h t) (ind hB)
      = ind (hB.preimage (measurable_const_smul (ee h (-t)))) := by
    intro t
    change DomMulAct.mk (ee h t)⁻¹ • _ = _
    simp only [ind]
    rw [DomMulAct.mk_smul_indicatorConstLp]
    simp only [ee_inv]
  have hmp : ∀ t : ℝ, m.real ((fun x => ee h (-t) • x) ⁻¹' B) = m.real B := by
    intro t; unfold Measure.real; rw [measure_preimage_smul_of_nullMeasurableSet hB.nullMeasurableSet]
  have h1 := (koop m).mixing h (ind hB) v hv
  have h2 := h1.add_const (m.real A * m.real B)
  rw [zero_add] at h2
  refine h2.congr fun t => ?_
  rw [hρ]
  simp only [v]
  rw [inner_sub_right, real_inner_smul_right, hinner, hinner, inter_univ, hmp, inter_comm]
  ring

end mixX

section prodmix

/-- convergence on rectangles implies convergence on all measurable sets, for dominated measures -/
lemma rect_to_all {Ω : Type*} [MeasurableSpace Ω] (Q : Measure (Ω × Ω)) [IsProbabilityMeasure Q]
    (ν : ℝ → Measure (Ω × Ω)) (hν : ∀ t S, ν t S ≤ Q S) (c : ℝ)
    (hr : ∀ A B, MeasurableSet A → MeasurableSet B →
      Tendsto (fun t => (ν t).real (A ×ˢ B)) atTop (𝓝 (c * Q.real (A ×ˢ B)))) :
    ∀ S, MeasurableSet S → Tendsto (fun t => (ν t).real S) atTop (𝓝 (c * Q.real S)) := by
  have hf : ∀ t, IsFiniteMeasure (ν t) := fun t => ⟨(hν t univ).trans_lt (measure_lt_top _ _)⟩
  have hu := hr univ univ MeasurableSet.univ MeasurableSet.univ
  rw [univ_prod_univ] at hu
  intro S hS
  induction S, hS using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => simp
  | basic S hS =>
    obtain ⟨A, hA, B, hB, rfl⟩ := hS
    exact hr A B hA hB
  | compl S hS ih =>
    have e : ∀ t, (ν t).real Sᶜ = (ν t).real univ - (ν t).real S := fun t => by
      rw [measureReal_compl hS]
    simp_rw [e]
    rw [measureReal_compl hS, mul_sub]
    exact hu.sub ih
  | iUnion f hd hm ih =>
    have e : ∀ (μ : Measure (Ω × Ω)) [IsFiniteMeasure μ], μ.real (⋃ i, f i) = ∑' i, μ.real (f i) := by
      intro μ _
      unfold Measure.real
      rw [measure_iUnion hd hm, ENNReal.tsum_toReal_eq fun i => measure_ne_top _ _]
    simp_rw [e]
    rw [← tsum_mul_left]
    have hsum : Summable fun i => Q.real (f i) := by
      have := ENNReal.summable_toReal (f := fun i => Q (f i)) (by
        rw [← measure_iUnion hd hm]; exact measure_ne_top _ _)
      exact this
    refine tendsto_tsum_of_dominated_convergence hsum (fun i => ih i) ?_
    refine Eventually.of_forall fun t i => ?_
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (hν t _)

/-- mixing along a one-parameter family gives ergodicity of the square -/
theorem prod_ergodic {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : ℝ → Ω → Ω) (hT : ∀ t, MeasurePreserving (T t) P P)
    (hmix : ∀ A B, MeasurableSet A → MeasurableSet B →
      Tendsto (fun t => P.real (A ∩ T t ⁻¹' B)) atTop (𝓝 (P.real A * P.real B)))
    (S : Set (Ω × Ω)) (hS : MeasurableSet S)
    (hinv : ∀ t, Prod.map (T t) (T t) ⁻¹' S =ᵐ[P.prod P] S) :
    P.prod P S = 0 ∨ P.prod P S = 1 := by
  let Q := P.prod P
  have hTT : ∀ t, MeasurePreserving (Prod.map (T t) (T t)) Q Q := fun t => (hT t).prod (hT t)
  have hrr : ∀ A B A' B', MeasurableSet A → MeasurableSet B → MeasurableSet A' → MeasurableSet B' →
      Tendsto (fun t => Q.real ((A ×ˢ B) ∩ Prod.map (T t) (T t) ⁻¹' (A' ×ˢ B'))) atTop
        (𝓝 (Q.real (A ×ˢ B) * Q.real (A' ×ˢ B'))) := by
    intro A B A' B' hA hB hA' hB'
    have h := (hmix A A' hA hA').mul (hmix B B' hB hB')
    have e : ∀ t, Q.real ((A ×ˢ B) ∩ Prod.map (T t) (T t) ⁻¹' (A' ×ˢ B'))
        = P.real (A ∩ T t ⁻¹' A') * P.real (B ∩ T t ⁻¹' B') := by
      intro t
      rw [← measureReal_prod_prod]; congr 1
      ext ⟨x, y⟩; simp only [mem_inter_iff, mem_prod, mem_preimage, Prod.map]; tauto
    simp_rw [e]
    simp only [Q, measureReal_prod_prod]
    convert h using 2; ring
  have h1 : ∀ A B, MeasurableSet A → MeasurableSet B → ∀ S, MeasurableSet S →
      Tendsto (fun t => Q.real ((A ×ˢ B) ∩ Prod.map (T t) (T t) ⁻¹' S)) atTop
        (𝓝 (Q.real (A ×ˢ B) * Q.real S)) := by
    intro A B hA hB S hS
    have e : ∀ t S, MeasurableSet S → ((Q.restrict (A ×ˢ B)).map (Prod.map (T t) (T t))) S
        = Q ((A ×ˢ B) ∩ Prod.map (T t) (T t) ⁻¹' S) := by
      intro t S hS
      rw [Measure.map_apply (hTT t).measurable hS, Measure.restrict_apply ((hTT t).measurable hS),
        inter_comm]
    have := rect_to_all Q (fun t => (Q.restrict (A ×ˢ B)).map (Prod.map (T t) (T t)))
      (fun t => by
        have : (Q.restrict (A ×ˢ B)).map (Prod.map (T t) (T t)) ≤ Q := by
          conv_rhs => rw [← (hTT t).map_eq]
          exact Measure.map_mono Measure.restrict_le_self (hTT t).measurable
        exact fun S => this S) (Q.real (A ×ˢ B)) (by
        intro A' B' hA' hB'
        refine (hrr A B A' B' hA hB hA' hB').congr fun t => ?_
        exact congrArg ENNReal.toReal (e t _ (hA'.prod hB')).symm) S hS
    exact this.congr fun t => congrArg ENNReal.toReal (e t S hS)
  have h2 : Tendsto (fun t => Q.real (S ∩ Prod.map (T t) (T t) ⁻¹' S)) atTop
      (𝓝 (Q.real S * Q.real S)) := by
    have e : ∀ t R, MeasurableSet R → (Q.restrict (Prod.map (T t) (T t) ⁻¹' S)) R
        = Q (R ∩ Prod.map (T t) (T t) ⁻¹' S) := fun t R hR => Measure.restrict_apply hR
    have := rect_to_all Q (fun t => Q.restrict (Prod.map (T t) (T t) ⁻¹' S))
      (fun t R => Measure.restrict_le_self R) (Q.real S) (by
        intro A B hA hB
        rw [mul_comm]
        refine (h1 A B hA hB S hS).congr fun t => ?_
        exact congrArg ENNReal.toReal (e t _ (hA.prod hB)).symm) S hS
    exact this.congr fun t => congrArg ENNReal.toReal (e t S hS)
  have h3 : ∀ t, Q.real (S ∩ Prod.map (T t) (T t) ⁻¹' S) = Q.real S := by
    intro t
    refine congrArg ENNReal.toReal (measure_congr ?_)
    have := (EventuallyEqSet.refl (ae Q) S).inter (hinv t)
    rwa [inter_self] at this
  simp_rw [h3] at h2
  have h4 : Q.real S = Q.real S * Q.real S := tendsto_nhds_unique tendsto_const_nhds h2
  have h5 : Q.real S = 0 ∨ Q.real S = 1 := by
    rcases eq_or_ne (Q.real S) 0 with h | h
    · exact Or.inl h
    · right; field_simp at h4; linarith
  rcases h5 with h | h
  · left; exact (measureReal_eq_zero_iff).1 h
  · right
    have := (ENNReal.toReal_eq_one_iff _).1 h
    exact this

end prodmix

section process

variable {d : ℕ}

/-- the vector `g z` -/
noncomputable def vec (g : SLR (d+1)) (z : Fin (d+1) → ℤ) : Fin (d+1) → ℝ :=
  vact g (fun j => (z j : ℝ))

noncomputable def pt (g : SLR (d+1)) (z : Fin (d+1) → ℤ) : Pt d :=
  fun i => vec g z i.succ / vec g z 0

/-- primitive integer vectors -/
def Prim (z : Fin (d+1) → ℤ) : Prop := z ≠ 0 ∧ ∀ (k : ℤ) y, z = k • y → k = 1 ∨ k = -1

/-- the lattice vectors giving a point -/
def Good (g : SLR (d+1)) (z : Fin (d+1) → ℤ) : Prop := Prim z ∧ 0 < vec g z 0 ∧ vec g z 0 ≤ 1

noncomputable instance (g : SLR (d+1)) (z) : Decidable (Good g z) := Classical.propDecidable _

/-- the point process `{x/h : (h,x) primitive in g Z^{d+1}, 0 < h ≤ 1}` as a measure -/
noncomputable def Lam0 (g : SLR (d+1)) : Measure (Pt d) :=
  Measure.sum fun z : Fin (d+1) → ℤ => if Good g z then Measure.dirac (pt g z) else 0

lemma vec_smul (g : SLR (d+1)) (k : ℤ) (z) : vec g (k • z) = (k : ℝ) • vec g z := by
  have : (fun j => (((k • z) j : ℤ) : ℝ)) = (k : ℝ) • (fun j => (z j : ℝ)) := by
    ext j; simp
  simp only [vec, vact]
  rw [this, Matrix.mulVec_smul]

lemma vec_add (g : SLR (d+1)) (y z) : vec g (y + z) = vec g y + vec g z := by
  have : (fun j => (((y + z) j : ℤ) : ℝ)) = (fun j => (y j : ℝ)) + (fun j => (z j : ℝ)) := by
    ext j; simp
  simp only [vec, vact]
  rw [this, Matrix.mulVec_add]

lemma vec_zero (g : SLR (d+1)) : vec g 0 = 0 := by
  have := vec_smul g 0 0; simpa using this

lemma exists_prim (N : ℕ) : ∀ z : Fin (d+1) → ℤ, z ≠ 0 → ∑ i, (z i).natAbs ≤ N →
    ∃ y, Prim y ∧ ∃ k : ℤ, z = k • y := by
  induction N with
  | zero =>
    intro z hz h
    exfalso; apply hz; ext i
    simpa using Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 h) i (Finset.mem_univ _)
  | succ N ih =>
    intro z hz h
    by_cases hp : Prim z
    · exact ⟨z, hp, 1, by simp⟩
    · simp only [Prim, not_and, not_forall] at hp
      obtain ⟨k, y, hzy, hk⟩ := hp hz
      push Not at hk
      have hy : y ≠ 0 := by rintro rfl; apply hz; simpa using hzy
      have hk0 : k ≠ 0 := by rintro rfl; apply hz; simpa using hzy
      have hk2 : 2 ≤ k.natAbs := by omega
      have hs : ∑ i, (z i).natAbs = k.natAbs * ∑ i, (y i).natAbs := by
        rw [hzy, Finset.mul_sum]; simp [Int.natAbs_mul]
      have hy1 : 1 ≤ ∑ i, (y i).natAbs := by
        by_contra hc
        apply hy; ext i
        have h0 : ∑ i, (y i).natAbs = 0 := by omega
        simpa using Finset.sum_eq_zero_iff.1 h0 i (Finset.mem_univ _)
      obtain ⟨x, hx, l, hl⟩ := ih y hy (by nlinarith)
      exact ⟨x, hx, k * l, by rw [hzy, hl, smul_smul]⟩

lemma good_of (g : SLR (d+1)) (z) (h0 : 0 < vec g z 0) (h1 : vec g z 0 ≤ 1) :
    ∃ y, Good g y ∧ pt g y = pt g z := by
  have hz : z ≠ 0 := by rintro rfl; rw [vec_zero] at h0; simp at h0
  obtain ⟨y, hy, k, hk⟩ := exists_prim _ z hz le_rfl
  -- choose the sign so that the multiplier is positive
  obtain ⟨y, hy, k, hk, hkpos⟩ : ∃ y, Prim y ∧ ∃ k : ℤ, z = k • y ∧ 0 < k := by
    rcases lt_trichotomy k 0 with h | h | h
    · refine ⟨-y, ⟨by simpa using hy.1, fun l x hl => ?_⟩, -k, by simpa using hk, by omega⟩
      have := hy.2 l (-x) (by rw [smul_neg, ← hl, neg_neg])
      exact this
    · subst h; exact absurd (by simpa using hk) hz
    · exact ⟨y, hy, k, hk, h⟩
  have hv : vec g z = (k : ℝ) • vec g y := by rw [hk, vec_smul]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
  have h2 : vec g z 0 = k * vec g y 0 := by rw [hv]; rfl
  have hy0 : 0 < vec g y 0 := by
    by_contra hc; push Not at hc
    rw [h2] at h0; nlinarith
  refine ⟨y, ⟨hy, hy0, by rw [h2] at h1; nlinarith⟩, ?_⟩
  ext i
  simp only [pt, hv, Pi.smul_apply, smul_eq_mul]
  rw [mul_div_mul_left _ _ (by linarith)]

lemma Lam0_apply (g : SLR (d+1)) {B : Set (Pt d)} (hB : MeasurableSet B) :
    Lam0 g B = ∑' z, (if Good g z then Measure.dirac (pt g z) else 0 : Measure (Pt d)) B := by
  rw [Lam0, Measure.sum_apply _ hB]

lemma Lam0_pos (g : SLR (d+1)) {B : Set (Pt d)} (hB : MeasurableSet B) (z)
    (h0 : 0 < vec g z 0) (h1 : vec g z 0 ≤ 1) (hz : pt g z ∈ B) : Lam0 g B ≠ 0 := by
  obtain ⟨y, hy, hyz⟩ := good_of g z h0 h1
  rw [Lam0_apply g hB]
  intro h
  have := tsum_eq_zero_iff.1 h y
  rw [ite_eq_left hy, hyz, Measure.dirac_apply' _ hB] at this
  simp [hz] at this

lemma Lam0_ne (g : SLR (d+1)) {B : Set (Pt d)} (hB : MeasurableSet B) (h : Lam0 g B ≠ 0) :
    ∃ z, Good g z ∧ pt g z ∈ B := by
  by_contra hc
  push Not at hc
  apply h
  rw [Lam0_apply g hB, tsum_eq_zero_iff]
  intro z
  by_cases hz : Good g z
  · rw [ite_eq_left hz, Measure.dirac_apply' _ hB]; simp [hc z hz]
  · rw [ite_eq_right hz]; rfl

lemma vact_inv_vec (g : SLR (d+1)) (z : Fin (d+1) → ℤ) :
    vact g⁻¹ (vec g z) = fun j => (z j : ℝ) := by
  rw [vec, ← vact_mul, inv_mul_cancel]
  change (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) *ᵥ _ = _
  rw [Matrix.one_mulVec]

lemma mulVec_bound (n : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (C : ℝ) :
    ∃ D : ℝ, ∀ v : Fin (n+1) → ℝ, (∀ i, |v i| ≤ C) → ∀ i, |(A *ᵥ v) i| ≤ D := by
  let s : Fin (n+1) → ℝ := fun i => ∑ j, |A i j| * |C|
  have hs : ∀ i, 0 ≤ s i := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨∑ i, s i, fun v hv i => ?_⟩
  have h1 : |(A *ᵥ v) i| ≤ ∑ j, |A i j * v j| := by
    rw [show (A *ᵥ v) i = ∑ j, A i j * v j from rfl]
    exact Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ j, |A i j * v j| ≤ s i := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hv j).trans (le_abs_self C)) (abs_nonneg _)
  have h3 : s i ≤ ∑ i, s i := Finset.single_le_sum (fun i _ => hs i) (Finset.mem_univ i)
  exact h1.trans (h2.trans h3)

lemma vact_bound (h : SLR (d+1)) (C : ℝ) : ∃ D : ℝ, ∀ v : Fin (d+1) → ℝ, (∀ i, |v i| ≤ C) →
    ∀ i, |vact h v i| ≤ D := mulVec_bound d _ C

/-- only finitely many lattice vectors in a bounded region -/
lemma finite_vec (g : SLR (d+1)) (C : ℝ) : {z | ∀ i, |vec g z i| ≤ C}.Finite := by
  obtain ⟨D, hD⟩ := vact_bound g⁻¹ C
  obtain ⟨K, hK⟩ := exists_nat_ge D
  refine (Set.finite_Icc (fun _ : Fin (d+1) => -(K:ℤ)) (fun _ => (K:ℤ))).subset fun z hz => ?_
  have h1 : ∀ i, |(z i : ℝ)| ≤ K := by
    intro i
    have h := hD _ hz i
    rw [vact_inv_vec] at h
    exact h.trans hK
  constructor
  · intro i
    have h2 : (-(K:ℤ) : ℝ) ≤ z i := by exact_mod_cast (abs_le.1 (h1 i)).1
    exact_mod_cast h2
  · intro i
    exact_mod_cast (abs_le.1 (h1 i)).2

lemma Lam0_lf (g : SLR (d+1)) : IsLocallyFiniteMeasure (Lam0 g) := by
  refine ⟨fun x => ⟨Metric.closedBall 0 (‖x‖ + 1), ?_, ?_⟩⟩
  · refine Metric.closedBall_mem_nhds_of_mem ?_
    simp [mem_ball_zero_iff]
  · have hB : MeasurableSet (Metric.closedBall (0 : Pt d) (‖x‖ + 1)) := measurableSet_closedBall
    rw [Lam0_apply g hB]
    have hfin := finite_vec g (‖x‖ + 1)
    rw [tsum_eq_sum (s := hfin.toFinset)]
    · refine ENNReal.sum_lt_top.2 fun z _ => ?_
      split_ifs
      · exact measure_lt_top _ _
      · simp
    · intro z hz
      by_cases h : Good g z
      · rw [ite_eq_left h, Measure.dirac_apply' _ hB]
        by_cases hb : pt g z ∈ Metric.closedBall (0 : Pt d) (‖x‖ + 1)
        · exfalso; apply hz
          rw [Set.Finite.mem_toFinset]
          rw [mem_closedBall_zero_iff] at hb
          intro i
          refine Fin.cases ?_ (fun i => ?_) i
          · rw [abs_of_pos h.2.1]; linarith [h.2.2, norm_nonneg x]
          · have h3 := (norm_le_pi_norm (pt g z) i).trans hb
            rw [Real.norm_eq_abs, pt, abs_div, abs_of_pos h.2.1, div_le_iff₀ h.2.1] at h3
            refine h3.trans ?_
            have : 0 ≤ ‖x‖ + 1 := by positivity
            nlinarith [h.2.2]
        · simp [hb]
      · rw [ite_eq_right h]; rfl

lemma Lam0_config (g : SLR (d+1)) : Lam0 g ∈ Config d := by
  refine ⟨Lam0_lf g, {z // Good g z}, inferInstance, fun z => pt g z.1, ?_⟩
  ext B hB
  rw [Lam0_apply g hB, Measure.sum_apply _ hB]
  rw [← tsum_subtype_eq_of_support_subset (s := {z | Good g z})]
  · refine tsum_congr fun z => ?_
    have hz : Good g z.1 := z.2
    rw [ite_eq_left hz]
  · intro z hz
    by_contra h
    apply hz
    have h' : ¬ Good g z := h
    simp only [ite_eq_right h']; rfl

/-- the process has no multiple points -/
lemma Lam0_simple (g : SLR (d+1)) (y : Pt d) : Lam0 g {y} ≤ 1 := by
  have hB : MeasurableSet ({y} : Set (Pt d)) := measurableSet_singleton y
  have huniq : ∀ z w, Good g z → Good g w → pt g z = y → pt g w = y → z = w := by
    intro z w hz hw hzy hwy
    -- the two lattice vectors are proportional
    have hprop : (vec g w 0) • vec g z = (vec g z 0) • vec g w := by
      ext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [mul_comm]
      · have h1 : vec g z i.succ / vec g z 0 = vec g w i.succ / vec g w 0 :=
          (congrFun hzy i).trans (congrFun hwy i).symm
        rw [div_eq_div_iff hz.2.1.ne' hw.2.1.ne'] at h1
        simp only [Pi.smul_apply, smul_eq_mul]; linarith
    have hback : ∀ x : Fin (d+1) → ℤ, vact g⁻¹ (vec g x) = fun j => (x j : ℝ) := by
      intro x
      rw [vec, ← vact_mul, inv_mul_cancel]
      change (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) *ᵥ _ = _
      rw [Matrix.one_mulVec]
    have hreal : ∀ i, vec g w 0 * (z i : ℝ) = vec g z 0 * (w i : ℝ) := by
      intro i
      have h2 := congrFun (congrArg (vact g⁻¹) hprop) i
      have h3 : ∀ (c : ℝ) x, vact g⁻¹ (c • vec g x) = c • fun j => (x j : ℝ) := by
        intro c x; rw [← hback x]; simp only [vact, Matrix.mulVec_smul]
      rw [h3, h3] at h2; exact h2
    have hcross : ∀ i j, z i * w j = z j * w i := by
      intro i j
      have h4 : (z i : ℝ) * w j = z j * w i := by
        have a := hreal i; have b := hreal j
        have hne := (mul_pos hw.2.1 hz.2.1).ne'
        apply mul_left_cancel₀ hne
        calc vec g w 0 * vec g z 0 * ((z i : ℝ) * w j)
            = (vec g w 0 * z i) * (vec g z 0 * w j) := by ring
          _ = (vec g z 0 * w i) * (vec g w 0 * z j) := by rw [a, b]
          _ = _ := by ring
      exact_mod_cast h4
    obtain ⟨γ, hγ, k, hk, hzk⟩ := exists_row w hw.1.1
    -- Bezout relation for the primitive vector `w`
    have hbez : ∑ j, w j * (γ.adjugate j 0) = k := by
      have h5 : (γ * γ.adjugate) 0 0 = 1 := by rw [Matrix.mul_adjugate, hγ]; simp
      rw [Matrix.mul_apply] at h5
      calc ∑ j, w j * (γ.adjugate j 0) = k * ∑ j, γ 0 j * γ.adjugate j 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [hzk]; simp [mul_assoc]
        _ = k := by rw [h5, mul_one]
    have hk2 : k = 1 ∨ k = -1 := hw.1.2 k _ hzk
    let s : ℤ := k * ∑ j, z j * (γ.adjugate j 0)
    have hzs : z = s • w := by
      ext i
      have h6 : z i * k = (∑ j, z j * (γ.adjugate j 0)) * w i := by
        rw [← hbez, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, hcross i j]; ring
      have h7 : k * k = 1 := by rcases hk2 with h | h <;> rw [h] <;> norm_num
      calc z i = (z i * k) * k := by rw [mul_assoc, h7, mul_one]
        _ = s * w i := by rw [h6]; ring
        _ = (s • w) i := by simp
    have hs : s = 1 := by
      rcases hz.1.2 s w hzs with h | h
      · exact h
      · exfalso
        have h8 : vec g z 0 = (s : ℝ) * vec g w 0 := by rw [hzs, vec_smul]; rfl
        rw [h] at h8; push_cast at h8
        linarith [hz.2.1, hw.2.1]
    rw [hzs, hs, one_smul]
  rw [Lam0_apply g hB]
  by_cases h : ∃ z, Good g z ∧ pt g z = y
  · obtain ⟨z, hz, hzy⟩ := h
    rw [tsum_eq_single z]
    · rw [ite_eq_left hz]; exact prob_le_one
    · intro w hw
      by_cases hG : Good g w
      · have : pt g w ≠ y := fun h => hw (huniq w z hG hz h hzy)
        rw [ite_eq_left hG, Measure.dirac_apply' _ hB]; simp [this]
      · rw [ite_eq_right hG]; rfl
  · push Not at h
    have : ∀ z, (if Good g z then Measure.dirac (pt g z) else 0 : Measure (Pt d)) {y} = 0 := by
      intro z
      by_cases hG : Good g z
      · rw [ite_eq_left hG, Measure.dirac_apply' _ hB]; simp [h z hG]
      · rw [ite_eq_right hG]; rfl
    simp [this]

lemma vec_continuous (z : Fin (d+1) → ℤ) (i) : Continuous fun g : SLR (d+1) => vec g z i := by
  have h : Continuous fun g : SLR (d+1) => (g : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) :=
    continuous_subtype_val
  exact (continuous_apply i).comp (h.matrix_mulVec continuous_const)

lemma Lam0_measurable : Measurable (Lam0 : SLR (d+1) → Measure (Pt d)) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp_rw [Lam0_apply _ hB]
  refine Measurable.tsum fun z => ?_
  have hv := fun i => (vec_continuous (d := d) z i).measurable
  have hp : Measurable fun g : SLR (d+1) => pt g z :=
    measurable_pi_iff.2 fun i => (hv i.succ).div (hv 0)
  have hG : MeasurableSet {g : SLR (d+1) | Good g z} := by
    by_cases hz : Prim z
    · have : {g : SLR (d+1) | Good g z} = (fun g => vec g z 0) ⁻¹' Ioc 0 1 := by
        ext g; exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
      rw [this]; exact hv 0 measurableSet_Ioc
    · have : {g : SLR (d+1) | Good g z} = ∅ := by
        ext g; exact ⟨fun h => hz h.1, fun h => absurd h (notMem_empty _)⟩
      rw [this]; exact MeasurableSet.empty
  have e : (fun g : SLR (d+1) => (if Good g z then Measure.dirac (pt g z) else 0 : Measure (Pt d)) B)
      = ({g : SLR (d+1) | Good g z} ∩ (fun g => pt g z) ⁻¹' B).indicator (fun _ => 1) := by
    ext g
    by_cases h : Good g z
    · rw [ite_eq_left h, Measure.dirac_apply' _ hB]
      by_cases hb : pt g z ∈ B
      · have hm : g ∈ {g : SLR (d+1) | Good g z} ∩ (fun g => pt g z) ⁻¹' B := ⟨h, hb⟩
        rw [indicator_of_mem hb, indicator_of_mem hm]; rfl
      · have hm : g ∉ {g : SLR (d+1) | Good g z} ∩ (fun g => pt g z) ⁻¹' B := fun hh => hb hh.2
        rw [indicator_of_notMem hb, indicator_of_notMem hm]
    · have hm : g ∉ {g : SLR (d+1) | Good g z} ∩ (fun g => pt g z) ⁻¹' B := fun hh => h hh.1
      rw [ite_eq_right h, indicator_of_notMem hm]; rfl
  rw [e]
  exact measurable_const.indicator (hG.inter (hp hB))

/-- affine maps inside SL_{d+1} -/
noncomputable def affM (A : Matrix (Fin d) (Fin d) ℝ) (b : Pt d) (hA : A.det = 1) : SLR (d+1) :=
  ⟨Matrix.of (Fin.cons (Pi.single 0 1) (fun i => Fin.cons (b i) (A i))), by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have : (Matrix.of (Fin.cons (Pi.single 0 1) (fun i => Fin.cons (b i) (A i))) :
        Matrix (Fin (d+1)) (Fin (d+1)) ℝ).submatrix Fin.succ (Fin.succAbove 0) = A := by
      ext i j; simp
    rw [this]; simp [hA]⟩

lemma affM_zero (A : Matrix (Fin d) (Fin d) ℝ) (b : Pt d) (hA : A.det = 1) (v) :
    vact (affM A b hA) v 0 = v 0 := by
  change (Matrix.of (Fin.cons (Pi.single 0 1) (fun i => Fin.cons (b i) (A i)) :
    Fin (d+1) → Fin (d+1) → ℝ) *ᵥ v) 0 = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

lemma affM_succ (A : Matrix (Fin d) (Fin d) ℝ) (b : Pt d) (hA : A.det = 1) (v) (i : Fin d) :
    vact (affM A b hA) v i.succ = b i * v 0 + (A *ᵥ (fun j => v j.succ)) i := by
  change (Matrix.of (Fin.cons (Pi.single 0 1) (fun i => Fin.cons (b i) (A i)) :
    Fin (d+1) → Fin (d+1) → ℝ) *ᵥ v) i.succ = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

lemma Lam0_aff (A : Matrix (Fin d) (Fin d) ℝ) (b : Pt d) (hA : A.det = 1) (g : SLR (d+1)) :
    Lam0 (affM A b hA * g) = (Lam0 g).map (fun x => A *ᵥ x + b) := by
  have hT : Measurable (fun x : Pt d => A *ᵥ x + b) := by
    have : Continuous (fun x : Pt d => A *ᵥ x + b) :=
      (continuous_const.matrix_mulVec continuous_id).add continuous_const
    exact this.measurable
  have h0 : ∀ z, vec (affM A b hA * g) z 0 = vec g z 0 := by
    intro z; simp only [vec, vact_mul]; exact affM_zero A b hA _
  have hG : ∀ z, Good (affM A b hA * g) z ↔ Good g z := by intro z; simp only [Good, h0]
  have hp : ∀ z, Good g z → pt (affM A b hA * g) z = A *ᵥ (pt g z) + b := by
    intro z hz
    ext i
    have hne := hz.2.1.ne'
    have e : pt g z = (vec g z 0)⁻¹ • (fun j => vec g z j.succ) := by
      ext j; simp [pt]; ring
    have e2 : vec (affM A b hA * g) z i.succ
        = b i * vec g z 0 + (A *ᵥ (fun j => vec g z j.succ)) i := by
      simp only [vec, vact_mul]; exact affM_succ A b hA _ i
    rw [Pi.add_apply, e, Matrix.mulVec_smul]
    simp only [pt, h0, e2, Pi.smul_apply, smul_eq_mul]
    field_simp; ring
  ext B hB
  rw [Measure.map_apply hT hB, Lam0_apply _ hB, Lam0_apply _ (hT hB)]
  refine tsum_congr fun z => ?_
  by_cases h : Good g z
  · rw [ite_eq_left h, ite_eq_left ((hG z).2 h), Measure.dirac_apply' _ hB, Measure.dirac_apply' _ (hT hB),
      hp z h]; rfl
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((hG z).1 h')]; rfl

/-- integer change of basis -/
lemma Lam0_gam (g : SLR (d+1)) (γ : SpecialLinearGroup (Fin (d+1)) ℤ) :
    Lam0 (g * SpecialLinearGroup.map (Int.castRingHom ℝ) γ) = Lam0 g := by
  let M : Matrix (Fin (d+1)) (Fin (d+1)) ℤ := γ
  let M' : Matrix (Fin (d+1)) (Fin (d+1)) ℤ := (γ⁻¹ : SpecialLinearGroup (Fin (d+1)) ℤ)
  have hMM' : M * M' = 1 := congrArg Subtype.val (mul_inv_cancel γ)
  have hM'M : M' * M = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  let e : (Fin (d+1) → ℤ) ≃ (Fin (d+1) → ℤ) :=
    { toFun := fun z => M *ᵥ z, invFun := fun z => M' *ᵥ z,
      left_inv := fun z => by simp [Matrix.mulVec_mulVec, hM'M]
      right_inv := fun z => by simp [Matrix.mulVec_mulVec, hMM'] }
  have hv : ∀ z, vec (g * SpecialLinearGroup.map (Int.castRingHom ℝ) γ) z = vec g (e z) := by
    intro z
    simp only [vec, vact_mul]
    congr 1
    ext i
    change ((M.map (Int.castRingHom ℝ)) *ᵥ fun j => (z j : ℝ)) i = (((M *ᵥ z) i : ℤ) : ℝ)
    simp [Matrix.mulVec, dotProduct]
  have hP1 : ∀ (N N' : Matrix (Fin (d+1)) (Fin (d+1)) ℤ), N' * N = 1 → ∀ z, Prim z →
      Prim (N *ᵥ z) := by
    intro N N' hN z hz
    have hback : N' *ᵥ (N *ᵥ z) = z := by rw [Matrix.mulVec_mulVec, hN, Matrix.one_mulVec]
    refine ⟨fun h => hz.1 (by rw [← hback, h, Matrix.mulVec_zero]), fun k y hk => ?_⟩
    exact hz.2 k (N' *ᵥ y) (by rw [← Matrix.mulVec_smul, ← hk, hback])
  have hP : ∀ z, Prim (e z) ↔ Prim z := by
    intro z
    refine ⟨fun h => ?_, fun h => hP1 M M' hM'M z h⟩
    have := hP1 M' M hMM' _ h
    have h2 : M' *ᵥ (e z) = z := e.left_inv z
    rwa [h2] at this
  ext B hB
  rw [Lam0_apply _ hB, Lam0_apply _ hB,
    ← e.tsum_eq (fun z => (if Good g z then Measure.dirac (pt g z) else 0 : Measure (Pt d)) B)]
  refine tsum_congr fun z => ?_
  have hG : Good (g * SpecialLinearGroup.map (Int.castRingHom ℝ) γ) z ↔ Good g (e z) := by
    simp only [Good, hv, hP]
  have hp : pt (g * SpecialLinearGroup.map (Int.castRingHom ℝ) γ) z = pt g (e z) := by
    unfold pt; rw [hv]
  by_cases h : Good g (e z)
  · rw [ite_eq_left h, ite_eq_left (hG.2 h), hp]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (hG.1 h')]

/-- the process on the homogeneous space -/
noncomputable def Lam : XX (d+1) → Measure (Pt d) :=
  Quotient.lift Lam0 (by
    intro a b hab
    have h : a⁻¹ * b ∈ Gam (d+1) := QuotientGroup.leftRel_apply.1 hab
    obtain ⟨γ, hγ⟩ := h
    have : b = a * SpecialLinearGroup.map (Int.castRingHom ℝ) γ := by
      have h2 : SpecialLinearGroup.map (Int.castRingHom ℝ) γ = a⁻¹ * b := hγ
      rw [h2]; group
    rw [this, Lam0_gam])

lemma Lam_mk (g : SLR (d+1)) : Lam (g : XX (d+1)) = Lam0 g := rfl

lemma Lam_measurable : Measurable (Lam : XX (d+1) → Measure (Pt d)) :=
  measurable_from_quotient.2 Lam0_measurable

/-- the Euclid-type step: two points of the process near `0` and `e` force a third point -/
lemma euclid (a b : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1) :
    ∃ p q : ℤ, 0 < p * a + q * b ∧ p * a + q * b ≤ 1 ∧
      ∃ t : ℝ, q * b = t * (p * a + q * b) ∧ ((-3 ≤ t ∧ t ≤ -1/2) ∨ (3/2 ≤ t ∧ t ≤ 4)) := by
  have main : ∀ a b : ℝ, 0 < a → a ≤ 1 → 0 < b → b ≤ a → ∃ p q : ℤ, 0 < p * a + q * b ∧
      p * a + q * b ≤ 1 ∧ ((-2 * (p * a + q * b) ≤ q * b ∧ q * b ≤ -1/2 * (p * a + q * b)) ∨
        (2 * (p * a + q * b) ≤ q * b ∧ q * b ≤ 4 * (p * a + q * b))) := by
    intro a b ha ha1 hb hba
    by_cases h1 : 2 * a ≤ 3 * b
    · refine ⟨-1, 2, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> push_cast <;> linarith
    · push Not at h1
      -- choose the number of subtractions
      have hx : ∃ k : ℕ, a ≤ 3 * (k * b) := by
        obtain ⟨k, hk⟩ := exists_nat_ge (a / (3 * b))
        refine ⟨k, ?_⟩
        rw [div_le_iff₀ (by positivity)] at hk; linarith
      classical
      let k := Nat.find hx
      have hk : a ≤ 3 * (k * b) := Nat.find_spec hx
      have hk0 : k ≠ 0 := by
        intro h; rw [h] at hk; simp at hk; linarith
      obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hl2 : 3 * ((l : ℝ) * b) < a := by
        have := Nat.find_min hx (m := l) (by change l < k; omega)
        push Not at this; exact this
      have hkl : (k : ℝ) = l + 1 := by rw [hl]; push_cast; ring
      have hupper : 3 * (k * b) ≤ 2 * a := by
        rcases Nat.eq_zero_or_pos l with h0 | h0
        · rw [hkl, h0]; push_cast; linarith
        · have : (1:ℝ) ≤ l := by exact_mod_cast h0
          rw [hkl]; nlinarith
      have hkb : 0 < (k:ℝ) * b := by nlinarith
      refine ⟨1, -(k:ℤ), ?_, ?_, Or.inl ⟨?_, ?_⟩⟩ <;> push_cast <;> linarith
  rcases le_total b a with h | h
  · obtain ⟨p, q, h1, h2, h3⟩ := main a b ha ha1 hb h
    refine ⟨p, q, h1, h2, q * b / (p * a + q * b), by field_simp, ?_⟩
    rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · left; rw [le_div_iff₀ h1, div_le_iff₀ h1]; constructor <;> nlinarith
    · right; rw [le_div_iff₀ h1, div_le_iff₀ h1]; constructor <;> nlinarith
  · obtain ⟨q, p, h1, h2, h3⟩ := main b a hb hb1 ha h
    have h1' : 0 < p * a + q * b := by linarith
    refine ⟨p, q, h1', by linarith, q * b / (p * a + q * b), by field_simp, ?_⟩
    rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · right; rw [le_div_iff₀ h1', div_le_iff₀ h1']; constructor <;> nlinarith
    · left; rw [le_div_iff₀ h1', div_le_iff₀ h1']; constructor <;> nlinarith

end process

section final

/-- a lattice hyperplane condition holds only on a null set of matrices -/
lemma ae_height (n : ℕ) : ∀ᵐ N : RM (n+1), ∀ z : Fin (n+1) → ℤ, z ≠ 0 →
    ∑ k, N 0 k * (z k : ℝ) ≠ 0 := by
  rw [ae_all_iff]; intro z
  by_cases hz : z = 0
  · exact Eventually.of_forall fun N h => absurd hz h
  let f : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ k, v k * (z k : ℝ)
      map_add' := fun a b => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [Finset.mul_sum, mul_assoc] }
  have hker : LinearMap.ker f ≠ ⊤ := by
    intro h
    apply hz; ext i
    have h1 : f (Pi.single i 1) = 0 := by
      have : (Pi.single i 1 : Fin (n+1) → ℝ) ∈ LinearMap.ker f := by rw [h]; trivial
      exact this
    have h2 : f (Pi.single i 1) = z i := by simp [f, Pi.single_apply]
    rw [h2] at h1; exact_mod_cast h1
  have h0 := Measure.addHaar_submodule (volume : Measure (Fin (n+1) → ℝ)) _ hker
  have h1 : ∀ᵐ v : Fin (n+1) → ℝ, f v ≠ 0 := measure_eq_zero_iff_ae_notMem.1 h0
  have h2 := (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin (n+1) => (volume : Measure (Fin (n+1) → ℝ))) 0).ae h1
  filter_upwards [h2] with N hN _
  exact hN

variable {k : ℕ}

lemma ae_nonempty (m : Measure (XX (k+2)))
    (hm : ∀ p : XX (k+2) → Prop, MeasurableSet {x | p x} →
      (∀ᵐ N : RM (k+2), N ∈ SS (k+1) → p (nrm N : SLR (k+2))) → ∀ᵐ x ∂m, p x) :
    ∀ᵐ x ∂m, Lam (d := k+1) x univ ≠ 0 := by
  refine hm _ ?_ ?_
  · have : Measurable fun x : XX (k+2) => Lam (d := k+1) x univ :=
      (Measure.measurable_coe MeasurableSet.univ).comp Lam_measurable
    exact this (measurableSet_singleton 0).compl
  · filter_upwards [ae_height (k+1)] with N hN hS
    rw [Lam_mk]
    let g : SLR (k+2) := nrm N
    have hgv : ∀ z i, ((fun j => (z j : ℝ)) ᵥ* (g : Matrix (Fin (k+2)) (Fin (k+2)) ℝ)ᵀ) i
        = vec (d := k+1) g z i := by
      intro z i; rw [Matrix.vecMul_transpose]; rfl
    obtain ⟨z, hz, hb⟩ := minkowski (g : Matrix (Fin (k+2)) (Fin (k+2)) ℝ)ᵀ
      (by rw [Matrix.det_transpose, g.det_coe]; exact one_pos)
      (by rw [Matrix.det_transpose, g.det_coe])
      (Fin.cons 1 fun _ => 2) (fun i => by refine Fin.cases ?_ (fun i => ?_) i <;> simp)
      (by simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul]
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
          linarith)
    have hb0 : |vec (d := k+1) g z 0| ≤ 1 := by rw [← hgv]; exact hb 0
    have hne : vec (d := k+1) g z 0 ≠ 0 := by
      have h1 : vec (d := k+1) g z 0 = ((Matrix.of N).det ^ (-((k+1+1 : ℕ) : ℝ)⁻¹))
          * ∑ j, N 0 j * (z j : ℝ) := by
        change ((nrm N : Matrix (Fin (k+2)) (Fin (k+2)) ℝ) *ᵥ fun j => (z j : ℝ)) 0 = _
        rw [nrm_val N hS.1, Matrix.smul_mulVec]; rfl
      rw [h1]
      exact mul_ne_zero (Real.rpow_pos_of_pos hS.1 _).ne' (hN z hz)
    rcases lt_or_gt_of_ne hne with h | h
    · have e : vec (d := k+1) g (-z) 0 = - vec (d := k+1) g z 0 := by
        have := congrFun (vec_smul (d := k+1) g (-1) z) 0
        simpa using this
      exact Lam0_pos g MeasurableSet.univ (-z) (by rw [e]; linarith)
        (by rw [e]; linarith [(abs_le.1 hb0).1]) trivial
    · exact Lam0_pos g MeasurableSet.univ z h (abs_le.1 hb0).2 trivial

/-- the vector `(1,0,...,0)` -/
noncomputable def e1 : Pt (k+1) := Pi.single 0 1

noncomputable def B1 : Set (Pt (k+1)) := Metric.closedBall 0 (1/40)

noncomputable def B2 : Set (Pt (k+1)) := Metric.closedBall e1 (1/40)

noncomputable def B3 : Set (Pt (k+1)) := Metric.closedBall 0 10 \ (B1 ∪ B2)

lemma third_point (g : SLR (k+2)) (h1 : Lam0 (d := k+1) g B1 ≠ 0) (h2 : Lam0 (d := k+1) g B2 ≠ 0) :
    Lam0 (d := k+1) g B3 ≠ 0 := by
  have m1 : MeasurableSet (B1 (k := k)) := measurableSet_closedBall
  have m2 : MeasurableSet (B2 (k := k)) := measurableSet_closedBall
  have m3 : MeasurableSet (B3 (k := k)) := measurableSet_closedBall.diff (m1.union m2)
  obtain ⟨u, hu, hu1⟩ := Lam0_ne g m1 h1
  obtain ⟨w, hw, hw1⟩ := Lam0_ne g m2 h2
  obtain ⟨p, q, hp, hp1, t, ht, htr⟩ := euclid _ _ hu.2.1 hu.2.2 hw.2.1 hw.2.2
  have hvec : vec (d := k+1) g (p • u + q • w) = (p:ℝ) • vec g u + (q:ℝ) • vec g w := by
    rw [vec_add, vec_smul, vec_smul]
  have h0 : vec (d := k+1) g (p • u + q • w) 0 = p * vec g u 0 + q * vec g w 0 := by rw [hvec]; rfl
  refine Lam0_pos g m3 (p • u + q • w) (by rw [h0]; exact hp) (by rw [h0]; exact hp1) ?_
  have hu0 := hu.2.1.ne'
  have hw0 := hw.2.1.ne'
  have hpt : pt (d := k+1) g (p • u + q • w)
      = t • e1 + ((1 - t) • pt g u + t • (pt g w - e1)) := by
    have hH := hp.ne'
    have ht' : t = q * vec (d := k+1) g w 0 / (p * vec g u 0 + q * vec g w 0) := by
      rw [eq_div_iff hH]; exact ht.symm
    have ht2 : 1 - t = p * vec (d := k+1) g u 0 / (p * vec g u 0 + q * vec g w 0) := by
      rw [ht', eq_div_iff hH, sub_mul, div_mul_cancel₀ _ hH]; ring
    ext i
    have e : pt (d := k+1) g (p • u + q • w) i = (1 - t) * pt g u i + t * pt g w i := by
      have e3 : vec (d := k+1) g (p • u + q • w) i.succ
          = p * vec g u i.succ + q * vec g w i.succ := by rw [hvec]; rfl
      rw [ht2, ht']
      simp only [pt, h0, e3]
      field_simp
    rw [e]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  set E : Pt (k+1) := (1 - t) • pt g u + t • (pt g w - e1) with hE
  have ht4 : |t| ≤ 4 := by rw [abs_le]; rcases htr with h | h <;> constructor <;> linarith [h.1, h.2]
  have ht5 : |1 - t| ≤ 4 := by
    rw [abs_le]; rcases htr with h | h <;> constructor <;> linarith [h.1, h.2]
  have hEn : ‖E‖ ≤ 1/5 := by
    have a1 : ‖pt (d := k+1) g u‖ ≤ 1/40 := mem_closedBall_zero_iff.1 hu1
    have a2 : ‖pt (d := k+1) g w - e1‖ ≤ 1/40 := by rw [← dist_eq_norm]; exact hw1
    calc ‖E‖ ≤ ‖(1 - t) • pt (d := k+1) g u‖ + ‖t • (pt (d := k+1) g w - e1)‖ := norm_add_le _ _
      _ = |1 - t| * ‖pt (d := k+1) g u‖ + |t| * ‖pt (d := k+1) g w - e1‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 4 * (1/40) + 4 * (1/40) := by gcongr
      _ = 1/5 := by norm_num
  have hE0 : |E 0| ≤ 1/5 := (norm_le_pi_norm E 0).trans hEn
  have he1 : ‖(e1 : Pt (k+1))‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    by_cases hi : i = 0 <;> simp [e1, hi]
  have hc0 : pt (d := k+1) g (p • u + q • w) 0 = t + E 0 := by
    rw [hpt]; simp [e1]
  have hE0' := abs_le.1 hE0
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall_zero_iff, hpt]
    calc ‖t • e1 + E‖ ≤ ‖t • (e1 : Pt (k+1))‖ + ‖E‖ := norm_add_le _ _
      _ ≤ |t| * ‖(e1 : Pt (k+1))‖ + 1/5 := by rw [norm_smul, Real.norm_eq_abs]; gcongr
      _ ≤ 10 := by nlinarith [norm_nonneg (e1 : Pt (k+1)), abs_nonneg t]
  · rintro (h | h)
    · have h3 : ‖pt (d := k+1) g (p • u + q • w)‖ ≤ 1/40 := mem_closedBall_zero_iff.1 h
      have h4 := (norm_le_pi_norm _ 0).trans h3
      rw [hc0, Real.norm_eq_abs, abs_le] at h4
      rcases htr with h | h <;> linarith [h.1, h.2, h4.1, h4.2]
    · have h3 : ‖pt (d := k+1) g (p • u + q • w) - e1‖ ≤ 1/40 := by
        rw [← dist_eq_norm]; exact h
      have h4 := (norm_le_pi_norm _ 0).trans h3
      rw [Pi.sub_apply, hc0, Real.norm_eq_abs, abs_le] at h4
      have : (e1 : Pt (k+1)) 0 = 1 := by simp [e1]
      rw [this] at h4
      rcases htr with h | h <;> linarith [h.1, h.2, h4.1, h4.2]

/-- a Poisson process does not have the three-point property -/
lemma not_poisson (P : Measure (Measure (Pt (k+1)))) [IsProbabilityMeasure P]
    (h3 : ∀ᵐ ν ∂P, ν B1 ≠ 0 → ν B2 ≠ 0 → ν B3 ≠ 0) (hne : ∀ᵐ ν ∂P, ν univ ≠ 0) :
    ¬ IsPoisson P := by
  rintro ⟨η, hlaw, hind⟩
  have hzero : ∀ B : Set (Pt (k+1)), MeasurableSet B → volume B ≠ ∞ →
      P {ν | ν B = 0} = ENNReal.ofReal (Real.exp (-(η * (volume B).toNNReal : ℝ≥0))) := by
    intro B hB hv
    have h := hlaw B hB hv
    have h1 := DFunLike.congr_fun h ({0} : Set ℝ≥0∞)
    rw [Measure.map_apply (Measure.measurable_coe hB) (measurableSet_singleton 0),
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton 0)] at h1
    have e : (fun k : ℕ => (k : ℝ≥0∞)) ⁻¹' {0} = {0} := by ext k; simp
    rw [e, ProbabilityTheory.poissonMeasure_singleton] at h1
    refine Eq.trans h1 ?_
    simp
  have m1 : MeasurableSet (B1 (k := k)) := measurableSet_closedBall
  have m2 : MeasurableSet (B2 (k := k)) := measurableSet_closedBall
  have m3 : MeasurableSet (B3 (k := k)) := measurableSet_closedBall.diff (m1.union m2)
  have f1 : volume (B1 (k := k)) ≠ ∞ := measure_closedBall_lt_top.ne
  have f2 : volume (B2 (k := k)) ≠ ∞ := measure_closedBall_lt_top.ne
  have f3 : volume (B3 (k := k)) ≠ ∞ :=
    ((measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top).ne
  have p1 : 0 < volume (B1 (k := k)) := Metric.measure_closedBall_pos _ _ (by norm_num)
  have p2 : 0 < volume (B2 (k := k)) := Metric.measure_closedBall_pos _ _ (by norm_num)
  rcases eq_or_ne η 0 with h0 | h0
  · -- intensity zero: the process would be empty
    have hball : ∀ r : ℕ, ∀ᵐ ν ∂P, ν (Metric.closedBall (0 : Pt (k+1)) r) = 0 := by
      intro r
      have h1 := hzero (Metric.closedBall 0 r) measurableSet_closedBall
        measure_closedBall_lt_top.ne
      rw [h0] at h1
      simp only [zero_mul, NNReal.coe_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one] at h1
      have hms : MeasurableSet {ν : Measure (Pt (k+1)) | ν (Metric.closedBall 0 r) = 0} :=
        Measure.measurable_coe measurableSet_closedBall (measurableSet_singleton 0)
      exact (prob_compl_eq_zero_iff hms).2 h1
    have hall := ae_all_iff.2 hball
    obtain ⟨ν, hν1, hν2⟩ := (hall.and hne).exists
    apply hν2
    rw [← Metric.iUnion_closedBall_nat (0 : Pt (k+1))]
    exact measure_iUnion_null hν1
  · have hdis12 : Disjoint (B1 (k := k)) B2 := by
      refine Metric.closedBall_disjoint_closedBall ?_
      have h5 : ‖(e1 : Pt (k+1)) 0‖ ≤ ‖(e1 : Pt (k+1))‖ := norm_le_pi_norm _ 0
      have : (e1 : Pt (k+1)) 0 = 1 := by simp [e1]
      rw [this, norm_one] at h5
      rw [dist_zero_left]; linarith
    have hdis13 : Disjoint (B1 (k := k)) B3 :=
      disjoint_left.2 fun x hx h => h.2 (Or.inl hx)
    have hdis23 : Disjoint (B2 (k := k)) B3 :=
      disjoint_left.2 fun x hx h => h.2 (Or.inr hx)
    have hi := hind 3 ![B1, B2, B3]
      (by intro i; fin_cases i <;> [exact m1; exact m2; exact m3])
      (by intro i; fin_cases i <;> [exact f1; exact f2; exact f3])
      (by
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          first
          | exact absurd rfl hij
          | exact hdis12
          | exact hdis13
          | exact hdis23
          | exact hdis12.symm
          | exact hdis13.symm
          | exact hdis23.symm)
    have h4 := hi.measure_inter_preimage_eq_mul Finset.univ
      (sets := ![{0}ᶜ, {0}ᶜ, {0}]) (by
        intro i _
        fin_cases i
        · exact (measurableSet_singleton 0).compl
        · exact (measurableSet_singleton 0).compl
        · exact measurableSet_singleton 0)
    rw [Fin.prod_univ_three] at h4
    have hpos : ∀ B : Set (Pt (k+1)), MeasurableSet B → volume B ≠ ∞ → 0 < volume B →
        P ((fun ν : Measure (Pt (k+1)) => ν B) ⁻¹' {0}ᶜ) ≠ 0 := by
      intro B hB hv hp h
      have hms : MeasurableSet ((fun ν : Measure (Pt (k+1)) => ν B) ⁻¹' {0}) :=
        Measure.measurable_coe hB (measurableSet_singleton 0)
      rw [preimage_compl, prob_compl_eq_zero_iff hms] at h
      have h6 := hzero B hB hv
      rw [show {ν : Measure (Pt (k+1)) | ν B = 0} = (fun ν : Measure (Pt (k+1)) => ν B) ⁻¹' {0}
        from rfl, h] at h6
      have h7 : 0 < (η * (volume B).toNNReal : ℝ≥0) :=
        mul_pos (pos_iff_ne_zero.2 h0) (ENNReal.toNNReal_pos hp.ne' hv)
      have h8 : Real.exp (-((η * (volume B).toNNReal : ℝ≥0) : ℝ)) < 1 := by
        rw [Real.exp_lt_one_iff]; exact neg_lt_zero.2 (by exact_mod_cast h7)
      have h9 := (ENNReal.ofReal_lt_one.2 h8)
      rw [← h6] at h9
      exact lt_irrefl _ h9
    have hz3 : P ((fun ν : Measure (Pt (k+1)) => ν B3) ⁻¹' {0}) ≠ 0 := by
      have h6 := hzero B3 m3 f3
      intro h
      rw [show {ν : Measure (Pt (k+1)) | ν B3 = 0} = (fun ν : Measure (Pt (k+1)) => ν B3) ⁻¹' {0}
        from rfl, h] at h6
      have := ENNReal.ofReal_pos.2 (Real.exp_pos (-((η * (volume (B3 (k := k))).toNNReal : ℝ≥0) : ℝ)))
      rw [← h6] at this
      exact lt_irrefl _ this
    have hR : P ((fun ν : Measure (Pt (k+1)) => ν B1) ⁻¹' {0}ᶜ)
        * P ((fun ν : Measure (Pt (k+1)) => ν B2) ⁻¹' {0}ᶜ)
        * P ((fun ν : Measure (Pt (k+1)) => ν B3) ⁻¹' {0}) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hpos _ m1 f1 p1) (hpos _ m2 f2 p2)) hz3
    apply hR
    refine Eq.trans h4.symm ?_
    refine measure_mono_null ?_ (ae_iff.1 h3)
    intro ν hν
    simp only [mem_iInter] at hν
    have a := hν 0 (Finset.mem_univ _)
    have b := hν 1 (Finset.mem_univ _)
    have c := hν 2 (Finset.mem_univ _)
    intro h
    exact h a b c

lemma one_ne0 : (0 : Fin (k+1)).succ ≠ 0 := Fin.succ_ne_zero _

lemma affM_shift (t : ℝ) :
    affM (1 : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (Pi.single 0 t) Matrix.det_one = ee one_ne0 t := by
  apply vact_ext; intro v; ext i
  rw [vact_ee]
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [affM_zero, ite_eq_right one_ne0.symm, add_zero]
  · rw [affM_succ, Matrix.one_mulVec]
    by_cases h : i = 0
    · subst h; simp; ring
    · have h2 : i.succ ≠ (0 : Fin (k+1)).succ := fun hh => h (Fin.succ_injective _ hh)
      rw [ite_eq_right h2]; simp [h]

/-- configurations without multiple points -/
def SimpleConfig (d : ℕ) : Set (Measure (Pt d)) := {ν | ν ∈ Config d ∧ ∀ y, ν {y} ≤ 1}

lemma isPointProcess_of_simple {d : ℕ} {P : Measure (Measure (Pt d))}
    (h : ∃ Q : Measure (SimpleConfig d), IsProbabilityMeasure Q ∧ P = Q.map Subtype.val) :
    IsPointProcess P := by
  obtain ⟨Q, hQ, rfl⟩ := h
  have hi : Measurable (fun ν : SimpleConfig d => (⟨ν.1, ν.2.1⟩ : Config d)) :=
    measurable_subtype_coe.subtype_mk
  refine ⟨Q.map fun ν => ⟨ν.1, ν.2.1⟩, (Measure.isProbabilityMeasure_map_iff hi.aemeasurable).2 inferInstance, ?_⟩
  rw [Measure.map_map measurable_subtype_coe hi]; rfl

/-- The counterexample, in every dimension `k+1 ≥ 1`. It is moreover a simple point process: it is
carried by configurations without multiple points, i.e. it is a random locally finite set. -/
theorem counterexample (k : ℕ) : ∃ P : Measure (Measure (Pt (k+1))),
    (∃ Q : Measure (SimpleConfig (k+1)), IsProbabilityMeasure Q ∧ P = Q.map Subtype.val) ∧ ASLInvariant P ∧ WeaklyMixing P ∧ ¬ IsPoisson P := by
  obtain ⟨m, hm1, hm2, hm3⟩ := exists_haar (k+1)
  have hL : Measurable (Lam (d := k+1)) := Lam_measurable
  let P : Measure (Measure (Pt (k+1))) := m.map Lam
  have hP : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).2 inferInstance
  have hequi : ∀ (A : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) (b : Pt (k+1)) (hA : A.det = 1)
      (x : XX (k+2)), Lam (d := k+1) (affM A b hA • x) = (Lam x).map (fun y => A *ᵥ y + b) := by
    intro A b hA x
    induction x using QuotientGroup.induction_on with
    | H g => exact Lam0_aff A b hA g
  have hinv : ASLInvariant P := by
    intro A b hA
    have hT : Measurable (fun x : Pt (k+1) => A *ᵥ x + b) := by
      have : Continuous (fun x : Pt (k+1) => A *ᵥ x + b) :=
        (continuous_const.matrix_mulVec continuous_id).add continuous_const
      exact this.measurable
    have hTT : Measurable (fun ν : Measure (Pt (k+1)) => ν.map fun x => A *ᵥ x + b) :=
      Measure.measurable_map _ hT
    rw [Measure.map_map hTT hL]
    have e : (fun ν : Measure (Pt (k+1)) => ν.map fun x => A *ᵥ x + b) ∘ Lam
        = Lam ∘ (fun x : XX (k+2) => affM A b hA • x) := by
      ext1 x; exact (hequi A b hA x).symm
    rw [e, ← Measure.map_map hL (measurable_const_smul _),
      (measurePreserving_smul (affM A b hA) m).map_eq]
  refine ⟨P, ?_, hinv, ?_, ?_⟩
  · -- carried by configurations
    have hmem : ∀ x : XX (k+2), Lam (d := k+1) x ∈ SimpleConfig (k+1) := by
      intro x
      induction x using QuotientGroup.induction_on with
      | H g => exact ⟨Lam0_config g, Lam0_simple g⟩
    have hL2 : Measurable (fun x : XX (k+2) =>
      (⟨Lam (d := k+1) x, hmem x⟩ : SimpleConfig (k+1))) := hL.subtype_mk
    refine ⟨m.map fun x => ⟨Lam x, hmem x⟩, (Measure.isProbabilityMeasure_map_iff hL2.aemeasurable).2 inferInstance, ?_⟩
    rw [Measure.map_map measurable_subtype_coe hL2]; rfl
  · -- weak mixing
    intro S hS hSinv
    let T : ℝ → Measure (Pt (k+1)) → Measure (Pt (k+1)) :=
      fun t ν => ν.map fun x => x + Pi.single 0 (-t)
    have hTm : ∀ t, Measurable (T t) := fun t =>
      Measure.measurable_map _ (measurable_add_const _)
    refine prod_ergodic P T (fun t => ⟨hTm t, ?_⟩) ?_ S hS (fun t => hSinv _)
    · have := hinv 1 (Pi.single 0 (-t)) Matrix.det_one
      simpa only [Matrix.one_mulVec] using this
    · intro A B hA hB
      have h1 := mix_sets m (one_ne0 (k := k)) (hL hA) (hL hB)
      have e : ∀ t, P.real (A ∩ T t ⁻¹' B)
          = m.real (Lam ⁻¹' A ∩ (fun x => ee (one_ne0 (k := k)) (-t) • x) ⁻¹' (Lam ⁻¹' B)) := by
        intro t
        unfold Measure.real
        rw [Measure.map_apply hL (hA.inter (hTm t hB))]
        congr 2
        ext x
        have h2 : Lam (d := k+1) (ee (one_ne0 (k := k)) (-t) • x) = T t (Lam x) := by
          rw [← affM_shift, hequi]
          simp only [Matrix.one_mulVec, T]
        simp only [mem_preimage, mem_inter_iff, h2]
      have e2 : ∀ A : Set (Measure (Pt (k+1))), MeasurableSet A → P.real A = m.real (Lam ⁻¹' A) :=
        fun A hA => congrArg ENNReal.toReal (Measure.map_apply hL hA)
      simp_rw [e, e2 A hA, e2 B hB]
      exact h1
  · have m1 : MeasurableSet (B1 (k := k)) := measurableSet_closedBall
    have m2 : MeasurableSet (B2 (k := k)) := measurableSet_closedBall
    have m3 : MeasurableSet (B3 (k := k)) := measurableSet_closedBall.diff (m1.union m2)
    have c : ∀ B : Set (Pt (k+1)), MeasurableSet B → MeasurableSet {ν : Measure (Pt (k+1)) | ν B = 0} :=
      fun B hB => Measure.measurable_coe hB (measurableSet_singleton 0)
    refine not_poisson P ?_ ?_
    · have hms : MeasurableSet {ν : Measure (Pt (k+1)) | ν B1 ≠ 0 → ν B2 ≠ 0 → ν B3 ≠ 0} := by
        have : {ν : Measure (Pt (k+1)) | ν B1 ≠ 0 → ν B2 ≠ 0 → ν B3 ≠ 0}
          = {ν | ν B1 = 0} ∪ ({ν | ν B2 = 0} ∪ {ν | ν B3 = 0}ᶜ) := by
          ext ν; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
        rw [this]
        exact (c _ m1).union ((c _ m2).union (c _ m3).compl)
      refine (ae_map_iff hL.aemeasurable hms).2 (Eventually.of_forall fun x => ?_)
      induction x using QuotientGroup.induction_on with
      | H g => exact third_point g
    · exact (ae_map_iff hL.aemeasurable (c _ MeasurableSet.univ).compl).2 (ae_nonempty m hm3)

theorem solution : ¬ statement := by
  rintro ⟨d, hd, h⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨P, h1, h2, h3, h4⟩ := counterexample k
  exact h4 (h P (isPointProcess_of_simple h1) h2 h3)

end final

end Problems.A2605_16921_02
