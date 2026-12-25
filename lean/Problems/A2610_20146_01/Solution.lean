import Problems.A2610_20146_01.Statement

set_option linter.all false

namespace Problems.A2610_20146_01

open MvPolynomial Polynomial TensorProduct

open scoped Matrix

noncomputable section

section Operators

variable {n : ℕ} (W : Subgroup (Gl n))

end Operators

section Dunkl

variable {n : ℕ} (W : Subgroup (Gl n)) [Finite W] (α : W → Fin n → ℂ)

variable (B : Subalgebra ℂ (RatFun n))

end Dunkl

/-! ## Basic relations in the ambient algebra -/

section Relations

variable {n : ℕ} (W : Subgroup (Gl n))

lemma op_eq (P : Ops n) :
    op W P = SkewMonoidAlgebra.single 1 (Polynomial.C (Polynomial.C P)) := rfl

lemma hbar_comm (x : Amb W) : hbar W * x = x * hbar W := by
  refine SkewMonoidAlgebra.ext fun w => ?_
  rw [hbar, SkewMonoidAlgebra.coeff_single_one_mul, SkewMonoidAlgebra.coeff_mul_single_one,
    Polynomial.smul_X, Polynomial.X_mul]

lemma grp_mul_grp (v w : W) : grp W v * grp W w = grp W (v * w) := by
  simp [grp, SkewMonoidAlgebra.single_mul_single]

lemma grp_one : grp W 1 = 1 := rfl

lemma grp_mul_op (w : W) (P : Ops n) : grp W w * op W P = op W (conjOp w.1 P) * grp W w := by
  rw [grp, op_eq, op_eq, SkewMonoidAlgebra.single_mul_single, SkewMonoidAlgebra.single_mul_single,
    mul_one, one_mul, one_mul, smul_one, mul_one, Polynomial.smul_C, Polynomial.smul_C]
  rfl

/-- Multiplication operator. -/
def mulOp (f : RatFun n) : Ops n := (Algebra.lmul ℂ (RatFun n) f : Module.End ℂ (RatFun n))

/-- Vector field as an operator. -/
def vecOp (ξ : Derivation ℂ (RatFun n) (RatFun n)) : Ops n :=
  (ξ.toLinearMap : Module.End ℂ (RatFun n))

lemma mulOp_app (f z : RatFun n) : mulOp f z = f * z := rfl

lemma vecOp_app (ξ : Derivation ℂ (RatFun n) (RatFun n)) (z : RatFun n) : vecOp ξ z = ξ z := rfl

lemma fn_eq (f : RatFun n) : fn W f = op W (mulOp f) := rfl

lemma vec_eq (ξ : Derivation ℂ (RatFun n) (RatFun n)) : vec W ξ = op W (vecOp ξ) := rfl

lemma grp_mul_fn (w : W) (f : RatFun n) : grp W w * fn W f = fn W (act w.1 f) * grp W w := by
  rw [fn_eq, fn_eq, grp_mul_op]
  congr 2
  refine Ops.ext' fun z => ?_
  rw [conjOp_app, mulOp_app, mulOp_app, map_mul, act_act_inv]

/-- The vector field `g ξ g⁻¹`. -/
def conjDer (g : Gl n) (ξ : Derivation ℂ (RatFun n) (RatFun n)) :
    Derivation ℂ (RatFun n) (RatFun n) :=
  Derivation.mk' ((act g).toLinearMap ∘ₗ ξ.toLinearMap ∘ₗ (act g⁻¹).toLinearMap) (by
    intro a b
    show act g (ξ (act g⁻¹ (a * b))) = a * act g (ξ (act g⁻¹ b)) + b * act g (ξ (act g⁻¹ a))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      act_act_inv, act_act_inv])

lemma conjDer_app (g : Gl n) (ξ : Derivation ℂ (RatFun n) (RatFun n)) (z : RatFun n) :
    conjDer g ξ z = act g (ξ (act g⁻¹ z)) := rfl

lemma grp_mul_vec (w : W) (ξ : Derivation ℂ (RatFun n) (RatFun n)) :
    grp W w * vec W ξ = vec W (conjDer w.1 ξ) * grp W w := by
  rw [vec_eq, vec_eq, grp_mul_op]
  rfl

lemma vec_mul_fn (ξ : Derivation ℂ (RatFun n) (RatFun n)) (f : RatFun n) :
    vec W ξ * fn W f = fn W f * vec W ξ + fn W (ξ f) := by
  rw [vec_eq, fn_eq, fn_eq, ← map_mul, ← map_mul, ← map_add]
  congr 1
  refine Ops.ext' fun z => ?_
  rw [Ops.mul_app, Ops.add_app, Ops.mul_app, mulOp_app, mulOp_app, mulOp_app, vecOp_app, vecOp_app,
    Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

lemma vec_add (ξ η : Derivation ℂ (RatFun n) (RatFun n)) :
    vec W (ξ + η) = vec W ξ + vec W η := by
  rw [vec_eq, vec_eq, vec_eq, ← map_add]; rfl

lemma vec_fsmul (f : RatFun n) (ξ : Derivation ℂ (RatFun n) (RatFun n)) :
    vec W (f • ξ) = fn W f * vec W ξ := by
  rw [vec_eq, vec_eq, fn_eq, ← map_mul]; rfl

lemma op_injective : Function.Injective (op W : Ops n → Amb W) := by
  intro P Q h
  exact Polynomial.C_injective (Polynomial.C_injective (SkewMonoidAlgebra.single_injective 1 h))

lemma mulOp_injective : Function.Injective (mulOp : RatFun n → Ops n) := by
  intro f g h
  have := congrArg (fun P : Ops n => P 1) h
  simpa [mulOp_app] using this

/-- Two derivations of `ℂ(V)` agreeing on coordinates are equal. -/
lemma der_ext {ξ η : Derivation ℂ (RatFun n) (RatFun n)}
    (h : ∀ i, ξ (algebraMap (Poly n) _ (MvPolynomial.X i)) =
      η (algebraMap (Poly n) _ (MvPolynomial.X i))) : ξ = η := by
  have hp : ∀ p : Poly n, ξ (algebraMap _ _ p) = η (algebraMap _ _ p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      have : algebraMap (Poly n) (RatFun n) (MvPolynomial.C a) = algebraMap ℂ (RatFun n) a :=
        (IsScalarTower.algebraMap_apply ℂ (Poly n) (RatFun n) a).symm
      rw [this, Derivation.map_algebraMap, Derivation.map_algebraMap]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp, h i]
  refine Derivation.ext fun z => ?_
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Poly n) z
  have hb0 : algebraMap (Poly n) (RatFun n) b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have key : ∀ ζ : Derivation ℂ (RatFun n) (RatFun n),
      algebraMap (Poly n) (RatFun n) b * ζ (algebraMap _ _ a / algebraMap _ _ b) =
      ζ (algebraMap _ _ a) - (algebraMap _ _ a / algebraMap _ _ b) * ζ (algebraMap _ _ b) := by
    intro ζ
    have h1 := Derivation.leibniz ζ (algebraMap (Poly n) (RatFun n) b)
      (algebraMap _ _ a / algebraMap _ _ b)
    rw [mul_div_cancel₀ _ hb0, smul_eq_mul, smul_eq_mul] at h1
    rw [h1]; ring
  apply mul_left_cancel₀ hb0
  rw [key, key, hp, hp]

end Relations

/-! ## Reflections and linear forms -/

section Reflections

variable {n : ℕ} (W : Subgroup (Gl n)) [Finite W] (α : W → Fin n → ℂ)

lemma mem_refl {s : W} : s ∈ refl W ↔ IsReflection s.1 := by simp [refl]

lemma mv_add (g : Gl n) (u v : Fin n → ℂ) : mv g (u + v) = mv g u + mv g v :=
  Matrix.mulVec_add _ _ _

lemma mv_sub (g : Gl n) (u v : Fin n → ℂ) : mv g (u - v) = mv g u - mv g v :=
  Matrix.mulVec_sub _ _ _

lemma mv_smul (g : Gl n) (a : ℂ) (v : Fin n → ℂ) : mv g (a • v) = a • mv g v :=
  Matrix.mulVec_smul _ _ _

lemma mv_inv_mv (g : Gl n) (v : Fin n → ℂ) : mv g⁻¹ (mv g v) = v := by
  rw [← mv_mul, inv_mul_cancel, mv_one]

lemma mv_mv_inv (g : Gl n) (v : Fin n → ℂ) : mv g (mv g⁻¹ v) = v := by
  rw [← mv_mul, mul_inv_cancel, mv_one]

lemma mv_inv_eq_iff (g : Gl n) (v : Fin n → ℂ) : mv g⁻¹ v = v ↔ mv g v = v :=
  ⟨fun h => by rw [← h, mv_mv_inv, h], fun h => by rw [← h, mv_inv_mv, h]⟩

lemma mv_conj_eq_iff (w s : Gl n) (v : Fin n → ℂ) :
    mv (w * s * w⁻¹) v = v ↔ mv s (mv w⁻¹ v) = mv w⁻¹ v := by
  rw [mv_mul, mv_mul]
  constructor
  · intro h
    have := congrArg (mv w⁻¹) h
    rwa [mv_inv_mv] at this
  · intro h; rw [h, mv_mv_inv]

lemma gl_ext {g h : Gl n} (H : ∀ v, mv g v = mv h v) : g = h := by
  apply Units.ext
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => ?_
  simpa [mv] using H v

lemma refl_conj {s : W} (w : W) (hs : s ∈ refl W) : w * s * w⁻¹ ∈ refl W := by
  rw [mem_refl] at hs ⊢
  obtain ⟨h1, h2⟩ := hs
  refine ⟨fun h => h1 ?_, ?_⟩
  · have : w * s * w⁻¹ = 1 := Subtype.ext h
    have : s = 1 := by simpa using this
    rw [this]; rfl
  · have hU : IsUnit w.1.1 := w.1.isUnit
    have e : Matrix.toLin' (w * s * w⁻¹ : W).1.1 - LinearMap.id =
        Matrix.toLin' w.1.1 ∘ₗ (Matrix.toLin' s.1.1 - LinearMap.id) ∘ₗ Matrix.toLin' (w.1⁻¹).1 := by
      refine LinearMap.ext fun v => ?_
      show mv (w.1 * s.1 * w.1⁻¹) v - v = mv w.1 (mv s.1 (mv w.1⁻¹ v) - mv w.1⁻¹ v)
      rw [mv_sub, mv_mv_inv, mv_mul, mv_mul]
    have hbij : ∀ g : Gl n, Function.Bijective (Matrix.toLin' g.1) := fun g =>
      Function.bijective_iff_has_inverse.2 ⟨Matrix.toLin' (g⁻¹).1, fun v => mv_inv_mv g v,
        fun v => mv_mv_inv g v⟩
    rw [e, ← LinearMap.comp_assoc, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 (hbij w.1⁻¹).2), LinearMap.range_comp]
    rw [← h2]
    exact LinearEquiv.finrank_map_eq (LinearEquiv.ofBijective _ (hbij w.1)) _

lemma refl_inv {s : W} (hs : s ∈ refl W) : s⁻¹ ∈ refl W := by
  rw [mem_refl] at hs ⊢
  obtain ⟨h1, h2⟩ := hs
  refine ⟨fun h => h1 (by simpa using h), ?_⟩
  have e : Matrix.toLin' (s⁻¹ : W).1.1 - LinearMap.id =
      -((Matrix.toLin' s.1.1 - LinearMap.id) ∘ₗ Matrix.toLin' (s.1⁻¹).1) := by
    refine LinearMap.ext fun v => ?_
    show mv s.1⁻¹ v - v = -(mv s.1 (mv s.1⁻¹ v) - mv s.1⁻¹ v)
    rw [mv_mv_inv]; abel
  have hs' : Function.Surjective (Matrix.toLin' (s.1⁻¹).1) := fun v => ⟨mv s.1 v, mv_inv_mv s.1 v⟩
  rw [e, LinearMap.range_neg, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hs'), h2]

/-- Two linear forms with the same kernel are proportional. -/
lemma ker_cross {a b : (Fin n → ℂ) →ₗ[ℂ] ℂ} (h : ∀ v, a v = 0 → b v = 0) (u v : Fin n → ℂ) :
    a u * b v = a v * b u := by
  have h1 : a (a u • v - a v • u) = 0 := by simp [mul_comm]
  have h2 := h _ h1
  simp only [map_sub, map_smul, smul_eq_mul] at h2
  exact sub_eq_zero.1 h2

variable {W α}

/-- Evaluation of a root. -/
def dotL (a : Fin n → ℂ) : (Fin n → ℂ) →ₗ[ℂ] ℂ where
  toFun v := v ⬝ᵥ a
  map_add' u v := add_dotProduct _ _ _
  map_smul' r v := smul_dotProduct _ _ _

/-- `mv` as a linear map -/
def mvL (g : Gl n) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := Matrix.toLin' g.1

lemma mvL_app (g : Gl n) (v : Fin n → ℂ) : mvL g v = mv g v := rfl

lemma dotL_app (a v : Fin n → ℂ) : dotL a v = v ⬝ᵥ a := rfl

lemma root_swap (hα : IsRootChoice W α) {s : W} (hs : s ∈ refl W) (u v : Fin n → ℂ) :
    (u ⬝ᵥ α s) • (v - mv s.1 v) = (v ⬝ᵥ α s) • (u - mv s.1 u) := by
  have h1 : ((u ⬝ᵥ α s) • v - (v ⬝ᵥ α s) • u) ⬝ᵥ α s = 0 := by
    rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  have h2 := (hα s hs _).1 h1
  rw [mv_sub, mv_smul, mv_smul] at h2
  rw [smul_sub, smul_sub]
  have h3 := sub_eq_zero.2 h2
  rw [← sub_eq_zero, ← neg_eq_zero, ← h3]
  abel

lemma root_swap_inv (hα : IsRootChoice W α) {s : W} (hs : s ∈ refl W) (u v : Fin n → ℂ) :
    (u ⬝ᵥ α s) • (mv s.1⁻¹ v - v) = (v ⬝ᵥ α s) • (mv s.1⁻¹ u - u) := by
  have := congrArg (mv s.1⁻¹) (root_swap hα hs u v)
  simpa only [mv_smul, mv_sub, mv_inv_mv] using this

lemma root_ne (hα : IsRootChoice W α) {s : W} (hs : s ∈ refl W) : ∃ v, v ⬝ᵥ α s ≠ 0 := by
  by_contra h
  push Not at h
  refine ((mem_refl W).1 hs).1 (gl_ext fun v => ?_)
  rw [mv_one]; exact (hα s hs v).1 (h v)

lemma eval_lin (a v : Fin n → ℂ) :
    MvPolynomial.eval v (∑ i, MvPolynomial.C (a i) * MvPolynomial.X i) = v ⬝ᵥ a := by
  simp [dotProduct, mul_comm]

lemma act_algebraMap (g : Gl n) (p : Poly n) :
    act g (algebraMap _ (RatFun n) p) = algebraMap _ _ (polyAct g p) :=
  IsFractionRing.algEquivOfAlgEquiv_algebraMap _ _

lemma act_const (g : Gl n) (a : ℂ) : act g (algebraMap ℂ (RatFun n) a) = algebraMap ℂ _ a :=
  AlgEquiv.commutes _ _

lemma algebraMap_C (a : ℂ) :
    algebraMap ℂ (RatFun n) a = algebraMap (Poly n) (RatFun n) (MvPolynomial.C a) :=
  IsScalarTower.algebraMap_apply ℂ (Poly n) (RatFun n) a

lemma polyMap_inj : Function.Injective (algebraMap (Poly n) (RatFun n)) :=
  IsFractionRing.injective _ _

lemma lin_ne (hα : IsRootChoice W α) {s : W} (hs : s ∈ refl W) : lin (α s) ≠ 0 := by
  obtain ⟨v, hv⟩ := root_ne hα hs
  intro h
  rw [lin, ← map_zero (algebraMap (Poly n) (RatFun n))] at h
  have := congrArg (MvPolynomial.eval v) (polyMap_inj h)
  rw [eval_lin, map_zero] at this
  exact hv this

/-- The coefficient of `s` in the Dunkl operator `D_v`. -/
def bc (α : W → Fin n → ℂ) (s : W) (v : Fin n → ℂ) : RatFun n :=
  algebraMap ℂ _ (s.1.1.det * (v ⬝ᵥ α s)) / lin (α s)

/-- Cross-multiplied comparison of linear forms. -/
lemma lin_cross {a b : Fin n → ℂ} {x y : ℂ} (h : ∀ v : Fin n → ℂ, x * (v ⬝ᵥ a) = y * (v ⬝ᵥ b)) :
    algebraMap ℂ (RatFun n) x * lin a = algebraMap ℂ _ y * lin b := by
  rw [lin, lin, algebraMap_C, algebraMap_C, ← map_mul, ← map_mul]
  refine congrArg (algebraMap (Poly n) (RatFun n)) (MvPolynomial.funext fun v => ?_)
  rw [map_mul, map_mul, eval_lin, eval_lin, MvPolynomial.eval_C, MvPolynomial.eval_C, h]

lemma act_lin_cross {g : Gl n} {a b : Fin n → ℂ} {x y : ℂ}
    (h : ∀ v : Fin n → ℂ, x * (mv g⁻¹ v ⬝ᵥ a) = y * (v ⬝ᵥ b)) :
    algebraMap ℂ (RatFun n) x * act g (lin a) = algebraMap ℂ _ y * lin b := by
  rw [lin, lin, act_algebraMap, algebraMap_C, algebraMap_C, ← map_mul, ← map_mul]
  refine congrArg (algebraMap (Poly n) (RatFun n)) (MvPolynomial.funext fun v => ?_)
  rw [map_mul, map_mul, eval_polyAct, eval_lin, eval_lin, MvPolynomial.eval_C, MvPolynomial.eval_C, h]

lemma det_conj (w s : Gl n) : (w * s * w⁻¹).1.det = s.1.det := by
  have h1 : (w * s * w⁻¹).1.det = Matrix.GeneralLinearGroup.det (w * s * w⁻¹) := rfl
  have h2 : s.1.det = Matrix.GeneralLinearGroup.det s := rfl
  rw [h1, h2, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]

lemma act_lin_ne (hα : IsRootChoice W α) {s : W} (hs : s ∈ refl W) (w : Gl n) :
    act w (lin (α s)) ≠ 0 := (map_ne_zero_iff _ (act w).injective).2 (lin_ne hα hs)

lemma root_conj (hα : IsRootChoice W α) {s : W} (hs : s ∈ refl W) (w : W) (u v : Fin n → ℂ) :
    (mv w.1 u ⬝ᵥ α (w * s * w⁻¹)) * (mv w.1⁻¹ v ⬝ᵥ α s) = (u ⬝ᵥ α s) * (v ⬝ᵥ α (w * s * w⁻¹)) := by
  have ht := refl_conj W w hs
  have hk : ∀ z, (dotL (α s)) z = 0 → (dotL (α (w * s * w⁻¹)) ∘ₗ mvL w.1) z = 0 := by
    intro z hz
    refine (hα _ ht _).2 ?_
    show mv (w.1 * s.1 * w.1⁻¹) (mv w.1 z) = mv w.1 z
    rw [mv_conj_eq_iff, mv_inv_mv]
    exact (hα _ hs _).1 hz
  have := ker_cross hk u (mv w.1⁻¹ v)
  simp only [LinearMap.comp_apply, dotL_app, mvL_app, mv_mv_inv] at this
  rw [mul_comm]
  exact this.symm

lemma act_bc (hα : IsRootChoice W α) {s : W} (hs : s ∈ refl W) (w : W) (u : Fin n → ℂ) :
    act w.1 (bc α s u) = bc α (w * s * w⁻¹) (mv w.1 u) := by
  have ht := refl_conj W w hs
  have hdet : (w * s * w⁻¹ : W).1.1.det = s.1.1.det := det_conj w.1 s.1
  have hc := act_lin_cross (g := w.1) (a := α s) (b := α (w * s * w⁻¹))
    (x := mv w.1 u ⬝ᵥ α (w * s * w⁻¹)) (y := u ⬝ᵥ α s) (root_conj hα hs w u)
  have e1 := map_div₀ (act w.1) (algebraMap ℂ (RatFun n) (s.1.1.det * (u ⬝ᵥ α s))) (lin (α s))
  rw [bc, bc, e1, act_const, hdet, div_eq_div_iff (act_lin_ne hα hs w.1) (lin_ne hα ht),
    RingHom.map_mul, RingHom.map_mul, mul_assoc (algebraMap ℂ (RatFun n) _),
    mul_assoc (algebraMap ℂ (RatFun n) _), hc]

lemma bc_mul_diff (hα : IsRootChoice W α) {s : W} (hs : s ∈ refl W) (u x : Fin n → ℂ) :
    bc α s u * (act s.1 (lin x) - lin x) =
      algebraMap ℂ _ (s.1.1.det * ((mv s.1⁻¹ u - u) ⬝ᵥ x)) := by
  rw [bc, div_mul_eq_mul_div, div_eq_iff (lin_ne hα hs), lin, lin, act_algebraMap, algebraMap_C,
    algebraMap_C, ← map_sub, ← map_mul, ← map_mul]
  refine congrArg (algebraMap (Poly n) (RatFun n)) (MvPolynomial.funext fun v => ?_)
  simp only [map_mul, map_sub, eval_polyAct, eval_lin, MvPolynomial.eval_C]
  rw [← sub_dotProduct]
  have := congrArg (· ⬝ᵥ x) (root_swap_inv hα hs u v)
  simp only [smul_dotProduct, smul_eq_mul] at this
  linear_combination s.1.1.det * this

end Reflections

/-! ## The Dunkl operators commute -/

section Commute

variable {n : ℕ} {W : Subgroup (Gl n)} [Finite W] {α : W → Fin n → ℂ}

/-- The part of the Dunkl operator without derivatives. -/
def Bop (α : W → Fin n → ℂ) (v : Fin n → ℂ) : Amb W :=
  ∑ s ∈ refl W, fn W (bc α s v) * grp W s

lemma dunkl_eq (v : Fin n → ℂ) :
    dunkl W α v = hbar W * vec W (constField v) - cc W * Bop α v := rfl

lemma bc_add (s : W) (u v : Fin n → ℂ) : bc α s (u + v) = bc α s u + bc α s v := by
  rw [bc, bc, bc, add_dotProduct, mul_add, RingHom.map_add, add_div]

lemma bc_smul (s : W) (r : ℂ) (v : Fin n → ℂ) :
    bc α s (r • v) = algebraMap ℂ _ r * bc α s v := by
  rw [bc, bc, smul_dotProduct, smul_eq_mul, mul_left_comm, RingHom.map_mul, mul_div_assoc]

lemma Bop_add (u v : Fin n → ℂ) : Bop α (u + v) = Bop α u + Bop α v := by
  rw [Bop, Bop, Bop, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by rw [bc_add, (fn W).map_add, add_mul]

lemma Bop_smul (r : ℂ) (v : Fin n → ℂ) :
    Bop α (r • v) = fn W (algebraMap ℂ _ r) * Bop α v := by
  rw [Bop, Bop, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [bc_smul, (fn W).map_mul, mul_assoc]

lemma Bop_sub (u v : Fin n → ℂ) : Bop α (u - v) = Bop α u - Bop α v := by
  rw [eq_sub_iff_add_eq, ← Bop_add, sub_add_cancel]

lemma fn_comm (f g : RatFun n) : fn W f * fn W g = fn W g * fn W f := by
  rw [← (fn W).map_mul, ← (fn W).map_mul, mul_comm]

lemma grp_mul_const (w : W) (r : ℂ) :
    grp W w * fn W (algebraMap ℂ _ r) = fn W (algebraMap ℂ _ r) * grp W w := by
  rw [grp_mul_fn, act_const]

lemma const_comm_Bop (r : ℂ) (v : Fin n → ℂ) :
    fn W (algebraMap ℂ _ r) * Bop α v = Bop α v * fn W (algebraMap ℂ _ r) := by
  rw [Bop, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by
    rw [mul_assoc, grp_mul_const, ← mul_assoc, ← mul_assoc, fn_comm]

lemma grp_mul_Bop (hα : IsRootChoice W α) (w : W) (v : Fin n → ℂ) :
    grp W w * Bop α v = Bop α (mv w.1 v) * grp W w := by
  rw [Bop, Bop, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_bij (fun s _ => w * s * w⁻¹) (fun s hs => refl_conj W w hs)
    (fun s _ t _ h => by simpa using h)
    (fun t ht => ⟨w⁻¹ * t * w, by simpa using refl_conj W w⁻¹ ht, by group⟩) (fun s hs => ?_)
  rw [← mul_assoc, grp_mul_fn, act_bc hα hs, mul_assoc (fn W _), mul_assoc (fn W _), grp_mul_grp, grp_mul_grp]
  exact congrArg (fun x => fn W (bc α (w * s * w⁻¹) (mv w.1 v)) * grp W x) (by group)

lemma Bop_mul_fn (v : Fin n → ℂ) (f : RatFun n) :
    Bop α v * fn W f = fn W f * Bop α v +
      ∑ s ∈ refl W, fn W (bc α s v * (act s.1 f - f)) * grp W s := by
  rw [Bop, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_assoc, grp_mul_fn, ← mul_assoc, ← mul_assoc, ← (fn W).map_mul, ← (fn W).map_mul,
    ← add_mul, ← (fn W).map_add]
  congr 2
  ring

/-- The constants in `[B_v, x]`. -/
def kc (x : Fin n → ℂ) (s : W) (v : Fin n → ℂ) : ℂ := s.1.1.det * ((mv s.1⁻¹ v - v) ⬝ᵥ x)

lemma kc_swap (hα : IsRootChoice W α) (x : Fin n → ℂ) {s : W} (hs : s ∈ refl W) (u v : Fin n → ℂ) :
    kc x s v • (u - mv s.1 u) = kc x s u • (v - mv s.1 v) := by
  obtain ⟨z, hz⟩ := root_ne hα hs
  have h1 : ∀ v, v - mv s.1 v = ((v ⬝ᵥ α s) / (z ⬝ᵥ α s)) • (z - mv s.1 z) := fun v => by
    have := root_swap hα hs z v
    rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ hz, one_smul]
  have h2 : ∀ v, mv s.1⁻¹ v - v = ((v ⬝ᵥ α s) / (z ⬝ᵥ α s)) • (mv s.1⁻¹ z - z) := fun v => by
    have := root_swap_inv hα hs z v
    rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ hz, one_smul]
  rw [kc, kc, h1 u, h1 v, h2 u, h2 v, smul_dotProduct, smul_dotProduct, smul_smul, smul_smul]
  congr 1
  simp only [smul_eq_mul]
  ring

/-- `K_v = [B_v, x]`. -/
def Kop (x v : Fin n → ℂ) : Amb W :=
  ∑ s ∈ refl W, fn W (algebraMap ℂ _ (kc x s v)) * grp W s

lemma Bop_mul_lin (hα : IsRootChoice W α) (x v : Fin n → ℂ) :
    Bop α v * fn W (lin x) = fn W (lin x) * Bop α v + Kop x v := by
  rw [Bop_mul_fn, Kop]
  exact congrArg (fun y => fn W (lin x) * Bop α v + y)
    (Finset.sum_congr rfl fun s hs => by rw [bc_mul_diff hα hs, kc])

lemma BK (hα : IsRootChoice W α) (x u v : Fin n → ℂ) :
    Bop α u * Kop x v - Kop x v * Bop α u = Bop α v * Kop x u - Kop x u * Bop α v := by
  have key : ∀ u v : Fin n → ℂ, Bop α u * Kop x v - Kop x v * Bop α u =
      ∑ s ∈ refl W, Bop α (kc x s v • (u - mv s.1 u)) * grp W s := by
    intro u v
    rw [Kop, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [mul_assoc, grp_mul_Bop hα, ← mul_assoc, ← mul_assoc, ← const_comm_Bop, Bop_smul, Bop_sub,
      mul_sub, sub_mul]
  rw [key, key]
  exact Finset.sum_congr rfl fun s hs => by rw [kc_swap hα x hs]

/-- `[B_u, B_v]` commutes with linear forms. -/
lemma comm_lin (hα : IsRootChoice W α) (x u v : Fin n → ℂ) :
    (Bop α u * Bop α v - Bop α v * Bop α u) * fn W (lin x) =
      fn W (lin x) * (Bop α u * Bop α v - Bop α v * Bop α u) := by
  have h1 := Bop_mul_lin hα x u
  have h2 := Bop_mul_lin hα x v
  have e1 : Bop α u * Bop α v * fn W (lin x) = fn W (lin x) * Bop α u * Bop α v +
      Kop x u * Bop α v + Bop α u * Kop x v := by
    rw [mul_assoc, h2, mul_add, ← mul_assoc, h1, add_mul]
  have e2 : Bop α v * Bop α u * fn W (lin x) = fn W (lin x) * Bop α v * Bop α u +
      Kop x v * Bop α u + Bop α v * Kop x u := by
    rw [mul_assoc, h1, mul_add, ← mul_assoc, h2, add_mul]
  have h3 := BK hα x u v
  rw [sub_mul, e1, e2, mul_sub, ← mul_assoc, ← mul_assoc]
  rw [sub_eq_sub_iff_add_eq_add] at h3
  rw [← sub_eq_zero]
  have h4 := sub_eq_zero.2 h3
  rw [← h4]
  abel

/-- Coefficient functions of elements of `ℂ(V) ⋊ W`. -/
def IsFunc (Q : Amb W) : Prop := ∃ q : W → RatFun n, ∀ w,
  Q.coeff w = Polynomial.C (Polynomial.C (mulOp (q w)))

lemma mulOp_add (f g : RatFun n) : mulOp (f + g) = mulOp f + mulOp g :=
  Ops.ext' fun z => by rw [Ops.add_app, mulOp_app, mulOp_app, mulOp_app, add_mul]

lemma mulOp_mul (f g : RatFun n) : mulOp (f * g) = mulOp f * mulOp g :=
  Ops.ext' fun z => by rw [Ops.mul_app, mulOp_app, mulOp_app, mulOp_app, mul_assoc]

lemma mulOp_zero : mulOp (0 : RatFun n) = 0 :=
  Ops.ext' fun z => by rw [Ops.zero_app, mulOp_app, zero_mul]

lemma mulOp_neg (f : RatFun n) : mulOp (-f) = -mulOp f := by
  rw [eq_neg_iff_add_eq_zero, ← mulOp_add, neg_add_cancel, mulOp_zero]

lemma coeff_fn_grp (f : RatFun n) (v w : W) [Decidable (v = w)] :
    (fn W f * grp W v).coeff w =
      Polynomial.C (Polynomial.C (mulOp (if v = w then f else 0))) := by
  rw [fn_eq, op_eq, grp, SkewMonoidAlgebra.single_mul_single, one_mul, one_smul, mul_one,
    SkewMonoidAlgebra.coeff_single_apply]
  split_ifs
  · rfl
  · rw [mulOp_zero, map_zero, map_zero]

lemma IsFunc.add {P Q : Amb W} (hP : IsFunc P) (hQ : IsFunc Q) : IsFunc (P + Q) := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hQ
  exact ⟨fun w => p w + q w, fun w => by
    rw [SkewMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, mulOp_add, map_add, map_add]⟩

lemma IsFunc.neg {P : Amb W} (hP : IsFunc P) : IsFunc (-P) := by
  obtain ⟨p, hp⟩ := hP
  exact ⟨fun w => - p w, fun w => by
    rw [SkewMonoidAlgebra.coeff_neg, Finsupp.neg_apply, hp, mulOp_neg, map_neg, map_neg]⟩

lemma isFunc_zero : IsFunc (0 : Amb W) := ⟨fun _ => 0, fun w => by
  rw [mulOp_zero, map_zero, map_zero]; rfl⟩

lemma isFunc_sum {ι : Type*} (S : Finset ι) (P : ι → Amb W) (h : ∀ i ∈ S, IsFunc (P i)) :
    IsFunc (∑ i ∈ S, P i) :=
  Finset.sum_induction _ IsFunc (fun _ _ => IsFunc.add) isFunc_zero h

lemma isFunc_term (f : RatFun n) (w : W) : IsFunc (fn W f * grp W w) := by
  classical exact ⟨_, fun v => coeff_fn_grp f w v⟩

lemma term_mul (f g : RatFun n) (v w : W) : (fn W f * grp W v) * (fn W g * grp W w) =
    fn W (f * act v.1 g) * grp W (v * w) := by
  rw [mul_assoc, ← mul_assoc (grp W v), grp_mul_fn, mul_assoc, grp_mul_grp, ← mul_assoc,
    ← (fn W).map_mul]

lemma Bop_mul_Bop (u v : Fin n → ℂ) : Bop α u * Bop α v =
    ∑ s ∈ refl W, ∑ t ∈ refl W, fn W (bc α s u * act s.1 (bc α t v)) * grp W (s * t) := by
  rw [Bop, Bop, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => term_mul _ _ _ _

lemma isFunc_BB (u v : Fin n → ℂ) : IsFunc (Bop α u * Bop α v) := by
  rw [Bop_mul_Bop]
  exact isFunc_sum _ _ fun s _ => isFunc_sum _ _ fun t _ => isFunc_term _ _

lemma CC_inj {P Q : Ops n} (h : (Polynomial.C (Polynomial.C P) : (Ops n)[X][X]) =
    Polynomial.C (Polynomial.C Q)) : P = Q :=
  Polynomial.C_injective (Polynomial.C_injective h)

/-- A nontrivial element moves some coordinate function. -/
lemma exists_moved {w : W} (hw : w ≠ 1) : ∃ x : Fin n → ℂ, act w.1 (lin x) ≠ lin x := by
  by_contra h
  push Not at h
  refine hw (inv_eq_one.1 (Subtype.ext (gl_ext fun v => ?_)))
  show mv w.1⁻¹ v = mv 1 v
  rw [mv_one]
  funext i
  have h1 := h (Pi.single i 1)
  rw [lin, act_algebraMap] at h1
  have h2 := congrArg (MvPolynomial.eval v) (polyMap_inj h1)
  rw [eval_polyAct, eval_lin, eval_lin] at h2
  simpa using h2

lemma func_central {Q : Amb W} (hQ : IsFunc Q)
    (h : ∀ x : Fin n → ℂ, Q * fn W (lin x) = fn W (lin x) * Q) (w : W) (hw : w ≠ 1) :
    Q.coeff w = 0 := by
  obtain ⟨q, hq⟩ := hQ
  obtain ⟨x, hx⟩ := exists_moved hw
  have h1 := congrArg (fun P : Amb W => P.coeff w) (h x)
  simp only [fn_eq, op_eq] at h1
  rw [SkewMonoidAlgebra.coeff_single_one_mul, SkewMonoidAlgebra.coeff_mul_single_one, hq,
    Polynomial.smul_C, Polynomial.smul_C, ← map_mul, ← map_mul, ← map_mul, ← map_mul] at h1
  have h2 := congrArg (fun P : Ops n => P (act w.1 1)) (CC_inj h1)
  change q w * act w.1 (lin x * act w.1⁻¹ (act w.1 1)) = lin x * (q w * act w.1 1) at h2
  rw [act_inv_act, mul_one, map_one, mul_one] at h2
  have h3 : q w * (act w.1 (lin x) - lin x) = 0 := by rw [mul_sub, h2]; ring
  rcases mul_eq_zero.1 h3 with h4 | h4
  · rw [hq, h4, mulOp_zero, map_zero, map_zero]
  · exact absurd (sub_eq_zero.1 h4) hx

lemma bc_inv_symm (hα : IsRootChoice W α) {s : W} (hs : s ∈ refl W) (u v : Fin n → ℂ) :
    bc α s u * act s.1 (bc α s⁻¹ v) = bc α s v * act s.1 (bc α s⁻¹ u) := by
  have hi := refl_inv W hs
  have e : s * s⁻¹ * s⁻¹ = s⁻¹ := by group
  rw [act_bc hα hi, act_bc hα hi, e, bc, bc, bc, bc, div_mul_div_comm, div_mul_div_comm,
    ← RingHom.map_mul, ← RingHom.map_mul]
  congr 2
  have hk : ∀ z, (dotL (α s)) z = 0 → (dotL (α s⁻¹) ∘ₗ mvL s.1) z = 0 := by
    intro z hz
    have hz' := (hα _ hs _).1 hz
    refine (hα _ hi _).2 ?_
    show mv s.1⁻¹ (mv s.1 z) = mv s.1 z
    rw [mv_inv_mv, hz']
  have := ker_cross hk u v
  simp only [LinearMap.comp_apply, dotL_app, mvL_app] at this
  linear_combination s.1.1.det * (s⁻¹ : W).1.1.det * this

lemma BB_coeff_one (hα : IsRootChoice W α) (u v : Fin n → ℂ) :
    (Bop α u * Bop α v).coeff 1 = (Bop α v * Bop α u).coeff 1 := by
  classical
  have hs : ∀ (S : Finset W) (P : W → Amb W), (∑ i ∈ S, P i).coeff 1 = ∑ i ∈ S, (P i).coeff 1 := by
    intro S P
    induction S using Finset.induction_on with
    | empty => rfl
    | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih,
      SkewMonoidAlgebra.coeff_add, Finsupp.add_apply]
  rw [Bop_mul_Bop, Bop_mul_Bop, hs, hs]
  refine Finset.sum_congr rfl fun s hs' => ?_
  rw [hs, hs]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [coeff_fn_grp, coeff_fn_grp]
  split_ifs with h
  · have ht : t = s⁻¹ := (inv_eq_of_mul_eq_one_right h).symm
    rw [ht, bc_inv_symm hα hs']
  · rfl

lemma Bop_comm (hα : IsRootChoice W α) (u v : Fin n → ℂ) :
    Bop α u * Bop α v = Bop α v * Bop α u := by
  rw [← sub_eq_zero]
  refine SkewMonoidAlgebra.ext fun w => ?_
  by_cases hw : w = 1
  · rw [hw, SkewMonoidAlgebra.coeff_sub, Finsupp.sub_apply, BB_coeff_one hα, sub_self]; rfl
  · refine func_central ?_ (fun x => comm_lin hα x u v) w hw
    rw [sub_eq_add_neg]
    exact (isFunc_BB u v).add (isFunc_BB v u).neg

end Commute

section Commute2

variable {n : ℕ} {W : Subgroup (Gl n)} [Finite W] {α : W → Fin n → ℂ}

lemma constField_const (v : Fin n → ℂ) (r : ℂ) : constField v (algebraMap ℂ (RatFun n) r) = 0 :=
  Derivation.map_algebraMap _ _

lemma constField_lin (v a : Fin n → ℂ) : constField v (lin a) = algebraMap ℂ _ (v ⬝ᵥ a) := by
  rw [lin, constField_algebraMap, map_sum]
  simp only [Derivation.leibniz, MvPolynomial.mkDerivation_X, MvPolynomial.derivation_C,
    smul_zero, add_zero]
  rw [dotProduct, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, ← algebraMap_C, ← map_mul, mul_comm]

lemma constField_add (u v : Fin n → ℂ) : constField (u + v) = constField u + constField v :=
  der_ext fun i => by
    rw [Derivation.add_apply, constField_X, constField_X, constField_X, Pi.add_apply, map_add]

lemma constField_smul (r : ℂ) (v : Fin n → ℂ) :
    constField (r • v) = algebraMap ℂ (RatFun n) r • constField v :=
  der_ext fun i => by
    rw [Derivation.smul_apply, constField_X, constField_X, Pi.smul_apply, smul_eq_mul, map_mul,
      smul_eq_mul]

lemma X_eq_lin (i : Fin n) :
    algebraMap (Poly n) (RatFun n) (MvPolynomial.X i) = lin (Pi.single i 1) := by
  rw [lin]
  refine congrArg _ (MvPolynomial.funext fun v => ?_)
  rw [eval_lin, MvPolynomial.eval_X]
  simp

lemma act_lin_eq (g : Gl n) (a : Fin n → ℂ) : act g⁻¹ (lin a) = lin (a ᵥ* g.1) := by
  rw [lin, lin, act_algebraMap]
  refine congrArg _ (MvPolynomial.funext fun v => ?_)
  rw [eval_polyAct, eval_lin, eval_lin, inv_inv, mv, dotProduct_comm, Matrix.dotProduct_mulVec,
    dotProduct_comm]

lemma conjDer_constField (g : Gl n) (v : Fin n → ℂ) :
    conjDer g (constField v) = constField (mv g v) :=
  der_ext fun i => by
    rw [X_eq_lin, conjDer_app, act_lin_eq, constField_lin, constField_lin, act_const]
    congr 1
    rw [mv, dotProduct_comm, ← Matrix.dotProduct_mulVec, dotProduct_comm]

lemma constField_comm (u v : Fin n → ℂ) (z : RatFun n) :
    constField u (constField v z) = constField v (constField u z) := by
  have h : ⁅constField u, constField v⁆ = 0 := der_ext fun i => by
    rw [Derivation.commutator_apply, constField_X, constField_X, constField_const, constField_const,
      sub_zero]; rfl
  have h2 := DFunLike.congr_fun h z
  rw [Derivation.commutator_apply] at h2
  exact sub_eq_zero.1 h2

lemma vec_comm (u v : Fin n → ℂ) : vec W (constField u) * vec W (constField v) =
    vec W (constField v) * vec W (constField u) := by
  rw [vec_eq, vec_eq, ← map_mul, ← map_mul]
  exact congrArg _ (Ops.ext' fun z => constField_comm u v z)

lemma bc_eq (s : W) (v : Fin n → ℂ) :
    bc α s v = algebraMap ℂ _ (v ⬝ᵥ α s) * (algebraMap ℂ _ s.1.1.det * (lin (α s))⁻¹) := by
  rw [bc, RingHom.map_mul, div_eq_mul_inv]; ring

lemma der_bc (s : W) (u v : Fin n → ℂ) :
    constField u (bc α s v) = constField v (bc α s u) := by
  have key : ∀ u v : Fin n → ℂ, constField u (bc α s v) =
      algebraMap ℂ _ (v ⬝ᵥ α s) * (algebraMap ℂ _ s.1.1.det *
        (-((lin (α s))⁻¹ ^ 2) * algebraMap ℂ _ (u ⬝ᵥ α s))) := by
    intro u v
    rw [bc_eq, Derivation.leibniz, constField_const, smul_zero, add_zero, smul_eq_mul,
      Derivation.leibniz, constField_const, smul_zero, add_zero, smul_eq_mul,
      Derivation.leibniz_inv, constField_lin, smul_eq_mul]
  rw [key, key]; ring

lemma vec_sub_const (u v : Fin n → ℂ) :
    vec W (constField (u - v)) = vec W (constField u) - vec W (constField v) := by
  rw [eq_sub_iff_add_eq, ← vec_add, ← constField_add, sub_add_cancel]

lemma bc_vec (hα : IsRootChoice W α) {s : W} (hs : s ∈ refl W) (u v : Fin n → ℂ) :
    fn W (bc α s v) * vec W (constField (u - mv s.1 u)) =
      fn W (bc α s u) * vec W (constField (v - mv s.1 v)) := by
  have key : ∀ u v : Fin n → ℂ, fn W (bc α s v) * vec W (constField (u - mv s.1 u)) =
      fn W (algebraMap ℂ _ s.1.1.det * (lin (α s))⁻¹) *
        vec W (constField ((v ⬝ᵥ α s) • (u - mv s.1 u))) := by
    intro u v
    rw [bc_eq, constField_smul, vec_fsmul, (fn W).map_mul (algebraMap ℂ _ (v ⬝ᵥ α s)), fn_comm,
      mul_assoc]
  rw [key, key, root_swap hα hs]

lemma vec_Bop (hα : IsRootChoice W α) (u v : Fin n → ℂ) :
    vec W (constField u) * Bop α v - Bop α v * vec W (constField u) =
      vec W (constField v) * Bop α u - Bop α u * vec W (constField v) := by
  have key : ∀ u v : Fin n → ℂ, vec W (constField u) * Bop α v - Bop α v * vec W (constField u) =
      ∑ s ∈ refl W, (fn W (bc α s v) * vec W (constField (u - mv s.1 u)) +
        fn W (constField u (bc α s v))) * grp W s := by
    intro u v
    rw [Bop, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_assoc (fn W _), grp_mul_vec, conjDer_constField, ← mul_assoc, ← mul_assoc, vec_mul_fn,
      ← sub_mul, vec_sub_const, mul_sub]
    congr 1
    abel
  rw [key, key]
  exact Finset.sum_congr rfl fun s hs => by rw [bc_vec hα hs, der_bc]

lemma ring_comm_aux {R : Type*} [Ring R] {h c U V P Q : R} (hh : ∀ x, h * x = x * h)
    (hc : ∀ x, c * x = x * c) (h1 : U * V = V * U) (h2 : P * Q = Q * P)
    (h3 : U * Q - Q * U = V * P - P * V) :
    (h * U - c * P) * (h * V - c * Q) = (h * V - c * Q) * (h * U - c * P) := by
  have e : ∀ a b : R, (∀ x, b * x = x * b) → ∀ x y, (a * x) * (b * y) = a * b * (x * y) := by
    intro a b hb x y
    rw [mul_assoc, ← mul_assoc x, ← hb x, mul_assoc, mul_assoc]
  have hq : U * Q + P * V = V * P + Q * U := by
    rw [sub_eq_sub_iff_add_eq_add] at h3; exact h3
  rw [sub_mul, mul_sub, mul_sub, sub_mul, mul_sub, mul_sub, e h h hh, e h c hc, e c h hh, e c c hc,
    e h h hh, e h c hc, e c h hh, e c c hc, h1, h2, ← hh c]
  have : h * c * (U * Q) + h * c * (P * V) = h * c * (V * P) + h * c * (Q * U) := by
    rw [← mul_add, ← mul_add, hq]
  rw [← sub_eq_zero] at this ⊢
  rw [← neg_eq_zero, ← this]
  abel

/-- The Dunkl operators commute (Dunkl, Dunkl–Opdam). -/
lemma dunkl_comm (hα : IsRootChoice W α) (u v : Fin n → ℂ) :
    dunkl W α u * dunkl W α v = dunkl W α v * dunkl W α u :=
  ring_comm_aux (hbar_comm W) (cc_comm W) (vec_comm u v) (Bop_comm hα u v) (vec_Bop hα u v)

lemma grp_mul_dunkl (hα : IsRootChoice W α) (w : W) (v : Fin n → ℂ) :
    grp W w * dunkl W α v = dunkl W α (mv w.1 v) * grp W w := by
  rw [dunkl_eq, dunkl_eq, mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, ← hbar_comm, ← cc_comm,
    mul_assoc, mul_assoc, grp_mul_vec, grp_mul_Bop hα, conjDer_constField, ← mul_assoc, ← mul_assoc]

lemma dunkl_mul_fn (v : Fin n → ℂ) (f : RatFun n) :
    dunkl W α v * fn W f = fn W f * dunkl W α v + (hbar W * fn W (constField v f) -
      cc W * ∑ s ∈ refl W, fn W (bc α s v * (act s.1 f - f)) * grp W s) := by
  rw [dunkl_eq, sub_mul, mul_assoc, mul_assoc, vec_mul_fn, Bop_mul_fn, mul_add, mul_add, mul_sub,
    ← mul_assoc (fn W f), ← mul_assoc (fn W f), ← hbar_comm, ← cc_comm, mul_assoc, mul_assoc]
  abel

lemma dunkl_add (u v : Fin n → ℂ) : dunkl W α (u + v) = dunkl W α u + dunkl W α v := by
  rw [dunkl_eq, dunkl_eq, dunkl_eq, constField_add, vec_add, Bop_add, mul_add, mul_add]
  abel

lemma dunkl_smul (r : ℂ) (v : Fin n → ℂ) :
    dunkl W α (r • v) = fn W (algebraMap ℂ _ r) * dunkl W α v := by
  rw [dunkl_eq, dunkl_eq, constField_smul, vec_fsmul, Bop_smul, mul_sub, ← mul_assoc, ← mul_assoc,
    ← mul_assoc, ← mul_assoc, hbar_comm, cc_comm]

lemma dunkl_zero : dunkl W α 0 = 0 := by
  have := dunkl_add (W := W) (α := α) 0 0
  rw [add_zero] at this
  exact left_eq_add.1 this

lemma dunkl_expand (v : Fin n → ℂ) : dunkl W α v =
    ∑ i, fn W (algebraMap ℂ _ (v i)) * dunkl W α (Pi.single i 1) := by
  have h : ∀ S : Finset (Fin n), dunkl W α (∑ i ∈ S, v i • Pi.single i (1 : ℂ)) =
      ∑ i ∈ S, fn W (algebraMap ℂ _ (v i)) * dunkl W α (Pi.single i 1) := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, dunkl_zero]
    | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dunkl_add, dunkl_smul, ih]
  rw [← h]
  congr 1
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

end Commute2

/-! ## Monomials in commuting elements -/

section Mon

variable {n : ℕ} {M : Type*} [Monoid M]

/-- `∏ dᵢ ^ aᵢ` for commuting `dᵢ`. -/
def mon (d : Fin n → M) (hd : ∀ i j, Commute (d i) (d j)) (a : Fin n → ℕ) : M :=
  MonoidHom.noncommPiCoprod (N := fun _ : Fin n => Multiplicative ℕ) (fun i => powersHom M (d i))
    (fun i j _ x y => ((hd i j).pow_pow _ _)) (fun i => Multiplicative.ofAdd (a i))

lemma mon_zero (d : Fin n → M) (hd) : mon d hd 0 = 1 := map_one (MonoidHom.noncommPiCoprod _ _)

lemma mon_add (d : Fin n → M) (hd) (a b : Fin n → ℕ) : mon d hd (a + b) = mon d hd a * mon d hd b :=
  map_mul (MonoidHom.noncommPiCoprod _ _) _ _

lemma mon_single (d : Fin n → M) (hd) (i : Fin n) : mon d hd (Pi.single i 1) = d i := by
  have : (fun j => Multiplicative.ofAdd ((Pi.single i 1 : Fin n → ℕ) j)) =
      Pi.mulSingle (M := fun _ : Fin n => Multiplicative ℕ) i (Multiplicative.ofAdd 1) := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  refine (congrArg _ this).trans ((MonoidHom.noncommPiCoprod_mulSingle _ _ _).trans ?_)
  exact pow_one (d i)

lemma fun_induction {P : (Fin n → ℕ) → Prop} (h0 : P 0) (h1 : ∀ i, P (Pi.single i 1))
    (hadd : ∀ a b, P a → P b → P (a + b)) (a : Fin n → ℕ) : P a := by
  have hs : ∀ i k, P (Pi.single i k) := by
    intro i k
    induction k with
    | zero => rw [Pi.single_zero]; exact h0
    | succ k ih => rw [Pi.single_add]; exact hadd _ _ ih (h1 i)
  rw [← Finset.univ_sum_single a]
  exact Finset.sum_induction _ P hadd h0 fun i _ => hs i _

end Mon

/-! ## Independence of the operators `∂ᵃ` over `ℂ(V)` -/

section Indep

variable {n : ℕ}

/-- `∂ᵢ` as an operator -/
def dd (i : Fin n) : Ops n := vecOp (constField (Pi.single i 1))

lemma dd_comm (i j : Fin n) : Commute (dd i) (dd j) := Ops.ext' fun z => constField_comm _ _ z

lemma dd_poly (i : Fin n) (p : Poly n) :
    dd i (algebraMap _ _ p) = algebraMap _ _ (MvPolynomial.pderiv i p) := by
  show constField _ (algebraMap _ _ p) = _
  induction p using MvPolynomial.induction_on with
  | C a => rw [← algebraMap_C, constField_const, MvPolynomial.pderiv_C, map_zero]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, constField_X, hp, map_add, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, MvPolynomial.pderiv_X, algebraMap_C]
    congr 2
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_apply, h, Ne.symm h]

/-- The effect of `∂ᵇ` on monomials. -/
def DDProp (b : Fin n → ℕ) : Prop := ∀ s : Fin n →₀ ℕ,
    ((∀ i, b i ≤ s i) → ∃ r : ℂ, r ≠ 0 ∧ ∀ z, mon dd dd_comm b
      (algebraMap (Poly n) _ (MvPolynomial.monomial s z)) =
      algebraMap (Poly n) _ (MvPolynomial.monomial (s - Finsupp.equivFunOnFinite.symm b) (z * r))) ∧
    ((¬ ∀ i, b i ≤ s i) → ∀ z, mon dd dd_comm b
      (algebraMap (Poly n) _ (MvPolynomial.monomial s z)) = 0)

lemma dd_mon (b : Fin n → ℕ) : DDProp b := by
  refine fun_induction (P := DDProp) ?_ ?_ ?_ b
  · intro s
    refine ⟨fun _ => ⟨1, one_ne_zero, fun z => ?_⟩, fun h => absurd (fun i => Nat.zero_le _) h⟩
    have e : s - Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = s := by ext i; simp
    rw [mon_zero, Ops.one_app, mul_one, e]
  · intro i s
    have hf : Finsupp.equivFunOnFinite.symm (Pi.single i 1) = Finsupp.single i 1 := by
      ext j; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
    refine ⟨fun h => ⟨s i, ?_, fun z => ?_⟩, fun h z => ?_⟩
    · have := h i
      rw [Pi.single_eq_same] at this
      exact_mod_cast (by omega : s i ≠ 0)
    · rw [mon_single, dd_poly, MvPolynomial.pderiv_monomial, hf]
    · rw [mon_single, dd_poly, MvPolynomial.pderiv_monomial]
      have : s i = 0 := by
        by_contra h0
        refine h fun j => ?_
        by_cases hj : j = i
        · subst hj; rw [Pi.single_eq_same]; omega
        · rw [Pi.single_eq_of_ne hj]; omega
      rw [this]; simp
  · intro a b ha hb s
    refine ⟨fun h => ?_, fun h z => ?_⟩
    · obtain ⟨r, hr, h1⟩ := (hb s).1 fun i => by have := h i; rw [Pi.add_apply] at this; omega
      obtain ⟨r', hr', h2⟩ := (ha (s - Finsupp.equivFunOnFinite.symm b)).1 fun i => by
        have := h i; rw [Pi.add_apply] at this
        rw [Finsupp.tsub_apply]; simp only [Finsupp.equivFunOnFinite_symm_apply_apply]; omega
      refine ⟨r * r', mul_ne_zero hr hr', fun z => ?_⟩
      have e : s - Finsupp.equivFunOnFinite.symm b - Finsupp.equivFunOnFinite.symm a =
          s - Finsupp.equivFunOnFinite.symm (a + b) := Finsupp.ext fun i => by
        simp only [Finsupp.tsub_apply, Finsupp.equivFunOnFinite_symm_apply_apply, Pi.add_apply]
        omega
      rw [mon_add, Ops.mul_app, h1, h2, mul_assoc, e]
    · rw [mon_add, Ops.mul_app]
      by_cases hb' : ∀ i, b i ≤ s i
      · obtain ⟨r, hr, h1⟩ := (hb s).1 hb'
        rw [h1]
        refine (ha _).2 (fun h' => h fun i => ?_) _
        have h2 := h' i
        rw [Finsupp.tsub_apply] at h2
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply] at h2
        have := hb' i
        rw [Pi.add_apply]; omega
      · rw [(hb s).2 hb']
        exact map_zero (show Module.End ℂ (RatFun n) from mon dd dd_comm a)

lemma ops_sum_app {ι : Type*} (T : Finset ι) (P : ι → Ops n) (z : RatFun n) :
    (∑ x ∈ T, P x) z = ∑ x ∈ T, P x z := by
  classical
  induction T using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Ops.add_app, ih]

lemma dd_indep {ι : Type*} (T : Finset ι) (e : ι → Fin n → ℕ) (g : ι → RatFun n)
    (hinj : ∀ x ∈ T, ∀ y ∈ T, g x ≠ 0 → g y ≠ 0 → e x = e y → x = y)
    (h : ∑ x ∈ T, mulOp (g x) * mon dd dd_comm (e x) = 0) : ∀ x ∈ T, g x = 0 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨x0, hx0, hg0⟩ := hne
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (T.filter fun x => g x ≠ 0) (fun x => ∑ i, e x i)
    ⟨x0, Finset.mem_filter.2 ⟨hx0, hg0⟩⟩
  obtain ⟨haT, hga⟩ := Finset.mem_filter.1 ha
  have h1 := congrArg (fun P : Ops n => P (algebraMap (Poly n) _
    (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (e a)) 1))) h
  simp only [ops_sum_app, Ops.mul_app, mulOp_app, Ops.zero_app] at h1
  rw [Finset.sum_eq_single a] at h1
  · obtain ⟨r, hr, h2⟩ := (dd_mon (e a) (Finsupp.equivFunOnFinite.symm (e a))).1 fun i => by simp
    rw [h2, tsub_self, one_mul] at h1
    rcases mul_eq_zero.1 h1 with h3 | h3
    · exact hga h3
    · rw [← map_zero (algebraMap (Poly n) (RatFun n))] at h3
      have := polyMap_inj h3
      rw [MvPolynomial.monomial_eq_zero] at this
      exact hr this
  · intro b hb hba
    by_cases hgb : g b = 0
    · rw [hgb, zero_mul]
    · rw [(dd_mon (e b) _).2, mul_zero]
      intro hle
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply] at hle
      have hm := hmin b (Finset.mem_filter.2 ⟨hb, hgb⟩)
      have heq : ∑ i, e b i = ∑ i, e a i := le_antisymm (Finset.sum_le_sum fun i _ => hle i) hm
      have := (Finset.sum_eq_sum_iff_of_le fun i _ => hle i).1 heq
      exact hba (hinj b hb a haT hgb hga (funext fun i => this i (Finset.mem_univ _)))
  · intro h'; exact absurd haT h'

end Indep

/-! ## Independence of the Dunkl monomials over `ℂ(V)[c][ħ] ⋊ W` -/

section PBW

variable {n : ℕ} {W : Subgroup (Gl n)} [Finite W] {α : W → Fin n → ℂ}

/-- multiplication operators, as a ring homomorphism -/
def mulHom : RatFun n →+* Ops n := (Algebra.lmul ℂ (RatFun n)).toRingHom

lemma mulHom_app (f : RatFun n) : mulHom f = mulOp f := rfl

/-- Elements of `ℂ(V)[c][ħ]` in the ambient algebra. -/
def polyIn (W : Subgroup (Gl n)) : (RatFun n)[X][X] →+* Amb W :=
  SkewMonoidAlgebra.singleOneRingHom.comp (Polynomial.mapRingHom (Polynomial.mapRingHom mulHom))

lemma polyIn_eq (p : (RatFun n)[X][X]) : polyIn W p =
    SkewMonoidAlgebra.single 1 (p.map (Polynomial.mapRingHom mulHom)) := rfl

lemma polyIn_C (f : RatFun n) : polyIn W (Polynomial.C (Polynomial.C f)) = fn W f := by
  rw [polyIn_eq, Polynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_C]; rfl

lemma polyIn_X : polyIn W Polynomial.X = hbar W := by
  rw [polyIn_eq, Polynomial.map_X]; rfl

lemma polyIn_CX : polyIn W (Polynomial.C Polynomial.X) = cc W := by
  rw [polyIn_eq, Polynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_X]; rfl

lemma hbar_pow (m : ℕ) : hbar W ^ m = SkewMonoidAlgebra.single 1 (Polynomial.X ^ m) :=
  (map_pow (SkewMonoidAlgebra.singleOneRingHom (k := (Ops n)[X][X]) (G := W)) Polynomial.X m).symm

lemma cc_pow (m : ℕ) : cc W ^ m = SkewMonoidAlgebra.single 1 (Polynomial.C (Polynomial.X ^ m)) := by
  rw [Polynomial.C_pow]
  exact (map_pow (SkewMonoidAlgebra.singleOneRingHom (k := (Ops n)[X][X]) (G := W))
    (Polynomial.C Polynomial.X) m).symm

/-- The coefficient of `w ħⁱ cʲ`, twisted by `w⁻¹`. -/
def cf (w : W) (i j : ℕ) : Amb W →+ Ops n where
  toFun x := w⁻¹ • ((x.coeff w).coeff i).coeff j
  map_zero' := by
    rw [SkewMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_zero,
      Polynomial.coeff_zero, smul_zero]
  map_add' x y := by
    rw [SkewMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, Polynomial.coeff_add,
      smul_add]

lemma cf_app (w : W) (i j : ℕ) (x : Amb W) :
    cf w i j x = w⁻¹ • ((x.coeff w).coeff i).coeff j := rfl

lemma cf_cc_pow (w : W) (i k : ℕ) (x : Amb W) : cf w i k (cc W ^ (k + 1) * x) = 0 := by
  rw [cf_app, cc_pow, SkewMonoidAlgebra.coeff_single_one_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul', if_neg (by omega), smul_zero]

lemma cf_term (v w : W) [Decidable (v = w)] (i k m : ℕ) (p : (RatFun n)[X][X]) (P : Ops n) :
    cf w i k (grp W v * polyIn W p * (hbar W ^ m * op W P)) =
      mulOp (if v = w ∧ m ≤ i then (p.coeff (i - m)).coeff k else 0) * P := by
  have e : grp W v * polyIn W p * (hbar W ^ m * op W P) = SkewMonoidAlgebra.single v
      (v • (p.map (Polynomial.mapRingHom mulHom) * (Polynomial.C (Polynomial.C P) *
        Polynomial.X ^ m))) := by
    rw [polyIn_eq, hbar_pow, op_eq, grp, SkewMonoidAlgebra.single_mul_single,
      SkewMonoidAlgebra.single_mul_single, SkewMonoidAlgebra.single_mul_single, one_smul, one_mul,
      one_mul, mul_one, mul_one, Polynomial.X_pow_mul, ← smul_mul']
  rw [cf_app, e, SkewMonoidAlgebra.coeff_single_apply]
  by_cases hv : v = w
  · subst hv
    rw [if_pos rfl, Polynomial.coeff_smul, Polynomial.coeff_smul, inv_smul_smul, ← mul_assoc,
      Polynomial.coeff_mul_X_pow']
    by_cases hm : m ≤ i
    · rw [if_pos hm, if_pos ⟨rfl, hm⟩, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C,
        Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map, mulHom_app]
    · rw [if_neg hm, if_neg (fun h => hm h.2), Polynomial.coeff_zero, mulOp_zero, zero_mul]
  · rw [if_neg hv, if_neg (fun h => hv h.1), Polynomial.coeff_zero, Polynomial.coeff_zero, smul_zero,
      mulOp_zero, zero_mul]

/-- The Dunkl operators of the coordinate directions. -/
def du (α : W → Fin n → ℂ) (i : Fin n) : Amb W := dunkl W α (Pi.single i 1)

lemma du_comm (hα : IsRootChoice W α) (i j : Fin n) : Commute (du α i) (du α j) :=
  dunkl_comm hα _ _

/-- Total degree. -/
def deg (a : Fin n → ℕ) : ℕ := ∑ i, a i

/-- Modulo `c`, the Dunkl monomial `Dᵃ` is `ħ^|a| ∂ᵃ`. -/
lemma mon_mod (hα : IsRootChoice W α) (a : Fin n → ℕ) : ∃ E : Amb W,
    mon (du α) (du_comm hα) a = hbar W ^ deg a * op W (mon dd dd_comm a) + cc W * E := by
  refine fun_induction (P := fun a => ∃ E : Amb W,
    mon (du α) (du_comm hα) a = hbar W ^ deg a * op W (mon dd dd_comm a) + cc W * E) ?_ ?_ ?_ a
  · refine ⟨0, ?_⟩
    rw [mon_zero, mon_zero, map_one, mul_zero, add_zero, mul_one]
    simp [deg]
  · intro i
    refine ⟨-Bop α (Pi.single i 1), ?_⟩
    have : deg (Pi.single i 1 : Fin n → ℕ) = 1 := by simp [deg]
    rw [mon_single, mon_single, this, pow_one, du, dunkl_eq, mul_neg, sub_eq_add_neg]
    rfl
  · rintro a b ⟨E, hE⟩ ⟨F, hF⟩
    refine ⟨E * (hbar W ^ deg b * op W (mon dd dd_comm b)) +
      hbar W ^ deg a * op W (mon dd dd_comm a) * F + E * (cc W * F), ?_⟩
    have hd : deg (a + b) = deg a + deg b := by simp [deg, Finset.sum_add_distrib]
    have hc : ∀ x, Commute (hbar W ^ deg b) x := fun x => Commute.pow_left (hbar_comm W x) _
    rw [mon_add, mon_add, hE, hF, hd, pow_add, map_mul, add_mul, mul_add, mul_add, mul_add, mul_add]
    have e1 : hbar W ^ deg a * op W (mon dd dd_comm a) * (hbar W ^ deg b * op W (mon dd dd_comm b)) =
        hbar W ^ deg a * hbar W ^ deg b * (op W (mon dd dd_comm a) * op W (mon dd dd_comm b)) := by
      rw [mul_assoc, ← mul_assoc (op W _), ← (hc _).eq]; simp only [mul_assoc]
    have e2 : ∀ x : Amb W, x * (cc W * F) = cc W * (x * F) := fun x => by
      rw [← mul_assoc, ← cc_comm, mul_assoc]
    rw [e1, e2 (hbar W ^ deg a * op W (mon dd dd_comm a)), mul_assoc (cc W) E,
      mul_assoc (cc W) E]
    abel

/-- The normal form map `∑ w p Dᵃ`. -/
def nf (hα : IsRootChoice W α) : ((W × (Fin n → ℕ)) →₀ (RatFun n)[X][X]) →+ Amb W :=
  Finsupp.liftAddHom fun x =>
    ((AddMonoidHom.mulRight (mon (du α) (du_comm hα) x.2)).comp
      (AddMonoidHom.mulLeft (grp W x.1))).comp (polyIn W).toAddMonoidHom

lemma nf_app (hα : IsRootChoice W α) (t : (W × (Fin n → ℕ)) →₀ (RatFun n)[X][X]) :
    nf hα t = ∑ x ∈ t.support, grp W x.1 * polyIn W (t x) * mon (du α) (du_comm hα) x.2 := rfl

lemma nf_single (hα : IsRootChoice W α) (w : W) (a : Fin n → ℕ) (p : (RatFun n)[X][X]) :
    nf hα (Finsupp.single (w, a) p) = grp W w * polyIn W p * mon (du α) (du_comm hα) a :=
  Finsupp.liftAddHom_apply_single _ _ _

lemma nf_inj (hα : IsRootChoice W α) (t : (W × (Fin n → ℕ)) →₀ (RatFun n)[X][X])
    (h : nf hα t = 0) : t = 0 := by
  classical
  have main : ∀ k, ∀ x ∈ t.support, ∀ i j, j < k → ((t x).coeff i).coeff j = 0 := by
    intro k
    induction k with
    | zero => intro x _ i j hj; omega
    | succ k ih =>
      have hdiv : ∀ x : W × (Fin n → ℕ), ∃ y : Amb W, x ∈ t.support →
          polyIn W (t x) = cc W ^ k * y := by
        intro x
        by_cases hx : x ∈ t.support
        · have : Polynomial.C (Polynomial.X ^ k) ∣ t x := by
            rw [Polynomial.C_dvd_iff_dvd_coeff]
            intro i
            rw [Polynomial.X_pow_dvd_iff]
            intro d hd
            exact ih x hx i d hd
          obtain ⟨q, hq⟩ := this
          refine ⟨polyIn W q, fun _ => ?_⟩
          rw [hq, map_mul, Polynomial.C_pow, map_pow, polyIn_CX]
        · exact ⟨0, fun h => absurd h hx⟩
      choose y hy using hdiv
      choose E hE using fun a => mon_mod hα a
      have hZ : ∑ x ∈ t.support, grp W x.1 * polyIn W (t x) *
          (hbar W ^ deg x.2 * op W (mon dd dd_comm x.2)) =
          cc W ^ (k + 1) * (-∑ x ∈ t.support, grp W x.1 * y x * E x.2) := by
        rw [nf_app] at h
        rw [mul_neg, eq_neg_iff_add_eq_zero, Finset.mul_sum, ← Finset.sum_add_distrib, ← h]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hc : ∀ z : Amb W, z * cc W ^ k = cc W ^ k * z := fun z =>
          (Commute.pow_left (cc_comm W z) k).eq.symm
        have hc1 : ∀ z : Amb W, z * cc W ^ (k + 1) = cc W ^ (k + 1) * z := fun z =>
          (Commute.pow_left (cc_comm W z) (k + 1)).eq.symm
        have e : grp W x.1 * polyIn W (t x) * (cc W * E x.2) =
            cc W ^ (k + 1) * (grp W x.1 * y x * E x.2) := by
          rw [hy x hx, ← mul_assoc (grp W x.1), hc, pow_succ]
          simp only [mul_assoc]
          rw [← mul_assoc (y x), ← cc_comm, ← mul_assoc (grp W x.1), ← mul_assoc (grp W x.1),
            ← cc_comm]
          simp only [mul_assoc]
        rw [hE x.2, mul_add, e]
      intro x0 hx0 i j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact ih x0 hx0 i j hj
      have h1 := congrArg (cf x0.1 (i + deg x0.2) j) hZ
      rw [cf_cc_pow, map_sum] at h1
      simp only [cf_term] at h1
      have h2 := dd_indep t.support (fun x => x.2) _ ?_ h1 x0 hx0
      · rwa [if_pos ⟨rfl, Nat.le_add_left _ _⟩, Nat.add_sub_cancel] at h2
      · intro x hx y hy hgx hgy he
        have a1 : x.1 = x0.1 := by by_contra h'; exact hgx (if_neg fun h => h' h.1)
        have a2 : y.1 = x0.1 := by by_contra h'; exact hgy (if_neg fun h => h' h.1)
        exact Prod.ext (a1.trans a2.symm) he
  by_contra hne
  obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.2 hne
  refine Finsupp.mem_support_iff.1 hx (Polynomial.ext fun i => Polynomial.ext fun j => ?_)
  rw [main (j + 1) x hx i j (by omega)]; simp

end PBW

/-! ## Good Dunkl operators: stability under `W`, commutators with functions -/

section Good

variable {n : ℕ} {W : Subgroup (Gl n)} [Finite W] {α : W → Fin n → ℂ}
  {B : Subalgebra ℂ (RatFun n)}

lemma polyMap_ne {b : Poly n} {v : Fin n → ℂ} (h : MvPolynomial.eval v b ≠ 0) :
    algebraMap (Poly n) (RatFun n) b ≠ 0 := by
  intro h0
  rw [← map_zero (algebraMap (Poly n) (RatFun n))] at h0
  rw [polyMap_inj h0, map_zero] at h
  exact h rfl

/-- `s f - f` vanishes on `H'_s`. -/
lemma diff_mem_idealH (hB : IsStable W B) (s : W) {f : RatFun n} (hf : f ∈ B) :
    act s.1 f - f ∈ idealH s.1 B := by
  refine ⟨B.sub_mem (hB s f hf) hf, fun hreg => ?_⟩
  obtain ⟨a, b, ⟨v, hv, hbv⟩, rfl⟩ := hreg f hf
  have hi : ∀ v, mv s.1 v = v → ∀ p : Poly n,
      MvPolynomial.eval v (polyAct s.1 p) = MvPolynomial.eval v p := fun v hv p => by
    rw [eval_polyAct, (mv_inv_eq_iff _ _).2 hv]
  have hb' : MvPolynomial.eval v (polyAct s.1 b) ≠ 0 := by rwa [hi v hv]
  refine ⟨polyAct s.1 a * b - a * polyAct s.1 b, polyAct s.1 b * b, ⟨v, hv, ?_⟩, ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero hb' hbv
  · intro u hu
    rw [map_sub, map_mul, map_mul, hi u hu, hi u hu]; ring
  · rw [map_div₀, act_algebraMap, act_algebraMap, div_sub_div _ _ (polyMap_ne hb') (polyMap_ne hbv),
      map_sub, map_mul, map_mul, map_mul, mul_comm (algebraMap _ _ a)]

lemma mv_fix_conj (w t : Gl n) {v : Fin n → ℂ} (h : mv t v = v) :
    mv (w * t * w⁻¹) (mv w v) = mv w v := by
  rw [mv_conj_eq_iff, mv_inv_mv, h]

lemma eval_polyAct_mv (w : Gl n) (p : Poly n) (v : Fin n → ℂ) :
    MvPolynomial.eval (mv w v) (polyAct w p) = MvPolynomial.eval v p := by
  rw [eval_polyAct, mv_inv_mv]

lemma RegularAlong.act {t : Gl n} {z : RatFun n} (w : Gl n) (h : RegularAlong t z) :
    RegularAlong (w * t * w⁻¹) (act w z) := by
  obtain ⟨a, b, ⟨v, hv, hb⟩, rfl⟩ := h
  exact ⟨polyAct w a, polyAct w b, ⟨mv w v, mv_fix_conj w t hv, by rwa [eval_polyAct_mv]⟩, by
    rw [map_div₀, act_algebraMap, act_algebraMap]⟩

lemma VanishesAlong.act {t : Gl n} {z : RatFun n} (w : Gl n) (h : VanishesAlong t z) :
    VanishesAlong (w * t * w⁻¹) (act w z) := by
  obtain ⟨a, b, ⟨v, hv, hb⟩, ha, rfl⟩ := h
  refine ⟨polyAct w a, polyAct w b, ⟨mv w v, mv_fix_conj w t hv, by rwa [eval_polyAct_mv]⟩, ?_, by
    rw [map_div₀, act_algebraMap, act_algebraMap]⟩
  intro u hu
  rw [eval_polyAct]
  exact ha _ ((mv_conj_eq_iff _ _ _).1 hu)

lemma idealH_act (hB : IsStable W B) (w t : W) {g : RatFun n} (hg : g ∈ idealH t.1 B) :
    act w.1 g ∈ idealH (w * t * w⁻¹ : W).1 B := by
  refine ⟨hB w g hg.1, fun hreg => ?_⟩
  refine (hg.2 fun f hf => ?_).act w.1
  have h1 := (hreg _ (hB w f hf)).act (w⁻¹ : W).1
  have e : (w⁻¹ : W).1 * (w * t * w⁻¹ : W).1 * (w⁻¹ : W).1⁻¹ = t.1 := by
    show w.1⁻¹ * (w.1 * t.1 * w.1⁻¹) * w.1⁻¹⁻¹ = t.1
    group
  rw [e] at h1
  have e2 : act (w⁻¹ : W).1 (act w.1 f) = f := act_inv_act w.1 f
  rwa [e2] at h1

/-- Commutator of an Etingof–Dunkl operator with a function. -/
lemma etingof_fn (hB : IsStable W B) {D : Amb W} (hD : D ∈ etingofDunkl W B) {f : RatFun n}
    (hf : f ∈ B) : ∃ g0 ∈ B, ∃ g : W → RatFun n, (∀ s ∈ refl W, g s ∈ B) ∧
      D * fn W f = fn W f * D + (hbar W * fn W g0 + cc W * ∑ s ∈ refl W, fn W (g s) * grp W s) := by
  induction hD using AddSubgroup.closure_induction with
  | zero =>
    refine ⟨0, B.zero_mem, 0, fun _ _ => B.zero_mem, ?_⟩
    simp
  | add x y _ _ hx hy =>
    obtain ⟨g0, h0, g, hg, e⟩ := hx
    obtain ⟨g0', h0', g', hg', e'⟩ := hy
    refine ⟨g0 + g0', B.add_mem h0 h0', fun s => g s + g' s, fun s hs => B.add_mem (hg s hs) (hg' s hs), ?_⟩
    have : ∑ s ∈ refl W, fn W (g s + g' s) * grp W s =
        ∑ s ∈ refl W, fn W (g s) * grp W s + ∑ s ∈ refl W, fn W (g' s) * grp W s := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by rw [(fn W).map_add, add_mul]
    rw [add_mul, e, e', this, (fn W).map_add, mul_add, mul_add, mul_add]
    abel
  | neg x _ hx =>
    obtain ⟨g0, h0, g, hg, e⟩ := hx
    refine ⟨-g0, B.neg_mem h0, fun s => -g s, fun s hs => B.neg_mem (hg s hs), ?_⟩
    have : ∑ s ∈ refl W, fn W (-g s) * grp W s = -∑ s ∈ refl W, fn W (g s) * grp W s := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s _ => by rw [(fn W).map_neg, neg_mul]
    rw [neg_mul, e, this, (fn W).map_neg, mul_neg, mul_neg, mul_neg]
    abel
  | mem x hx =>
    obtain ⟨g, hg, ξ, hξ, r, hr, rfl⟩ := hx
    refine ⟨g * ξ f, B.mul_mem hg (hξ f hf), fun s => g * (r s * (act s.1 f - f)), fun s hs => ?_, ?_⟩
    · have h1 := diff_mem_idealH hB s hf
      have h2 := (hr s hs _ h1).1
      have h3 := B.add_mem h2 (hξ _ h1.1)
      rw [sub_add_cancel] at h3
      exact B.mul_mem hg h3
    · have e1 : (∑ s ∈ refl W, fn W (r s) * grp W s) * fn W f =
          fn W f * (∑ s ∈ refl W, fn W (r s) * grp W s) +
          ∑ s ∈ refl W, fn W (r s * (act s.1 f - f)) * grp W s := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [mul_assoc, grp_mul_fn, ← mul_assoc, ← mul_assoc, ← (fn W).map_mul, ← (fn W).map_mul,
          ← add_mul, ← (fn W).map_add]
        congr 2
        ring
      have e2 : ∑ s ∈ refl W, fn W (g * (r s * (act s.1 f - f))) * grp W s =
          fn W g * ∑ s ∈ refl W, fn W (r s * (act s.1 f - f)) * grp W s := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by rw [(fn W).map_mul, mul_assoc]
      have e3 : ∀ x y : Amb W, x * (hbar W * y) = hbar W * (x * y) := fun x y => by
        rw [← mul_assoc, ← hbar_comm, mul_assoc]
      have e4 : ∀ x y : Amb W, x * (cc W * y) = cc W * (x * y) := fun x y => by
        rw [← mul_assoc, ← cc_comm, mul_assoc]
      rw [mul_assoc, add_mul, mul_assoc (hbar W), mul_assoc (cc W), vec_mul_fn, e1, e2,
        (fn W).map_mul]
      simp only [mul_add, e3, e4]
      rw [← mul_assoc (fn W g) (fn W f), ← mul_assoc (fn W g) (fn W f), fn_comm g f]
      simp only [mul_assoc]
      abel

lemma conj_term (w : W) (g : RatFun n) (x : Amb W) :
    grp W w * (fn W g * x) * grp W w⁻¹ = fn W (act w.1 g) * (grp W w * x * grp W w⁻¹) := by
  rw [← mul_assoc, grp_mul_fn]; simp only [mul_assoc]

lemma grp_inv_mul (w : W) : grp W w⁻¹ * grp W w = 1 := by
  rw [grp_mul_grp, inv_mul_cancel, grp_one]

lemma grp_mul_inv (w : W) : grp W w * grp W w⁻¹ = 1 := by
  rw [grp_mul_grp, mul_inv_cancel, grp_one]

lemma conj_sum (w : W) (r : W → RatFun n) :
    grp W w * (∑ s ∈ refl W, fn W (r s) * grp W s) * grp W w⁻¹ =
      ∑ s ∈ refl W, fn W (act w.1 (r (w⁻¹ * s * w))) * grp W s := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_bij (fun s _ => w * s * w⁻¹) (fun s hs => refl_conj W w hs)
    (fun s _ t _ h => by simpa using h)
    (fun t ht => ⟨w⁻¹ * t * w, by simpa using refl_conj W w⁻¹ ht, by group⟩) (fun s hs => ?_)
  have e : w⁻¹ * (w * s * w⁻¹) * w = s := by group
  rw [conj_term, e, grp_mul_grp, grp_mul_grp]

lemma etingof_conj (hB : IsStable W B) (w : W) {D : Amb W} (hD : D ∈ etingofDunkl W B) :
    grp W w * D * grp W w⁻¹ ∈ etingofDunkl W B := by
  induction hD using AddSubgroup.closure_induction with
  | zero => rw [mul_zero, zero_mul]; exact AddSubgroup.zero_mem _
  | add x y _ _ hx hy => rw [mul_add, add_mul]; exact AddSubgroup.add_mem _ hx hy
  | neg x _ hx => rw [mul_neg, neg_mul]; exact AddSubgroup.neg_mem _ hx
  | mem x hx =>
    obtain ⟨g, hg, ξ, hξ, r, hr, rfl⟩ := hx
    refine AddSubgroup.subset_closure ⟨act w.1 g, hB w g hg, conjDer w.1 ξ, ?_,
      fun s => act w.1 (r (w⁻¹ * s * w)), ?_, ?_⟩
    · intro f hf
      rw [conjDer_app]
      exact hB w _ (hξ _ (hB w⁻¹ f hf))
    · intro s hs g hg
      have ht : w⁻¹ * s * w ∈ refl W := by simpa using refl_conj W w⁻¹ hs
      have h1 : act w.1⁻¹ g ∈ idealH (w⁻¹ * s * w : W).1 B := by
        have := idealH_act hB w⁻¹ s hg
        rwa [inv_inv] at this
      have h2 := idealH_act hB w _ (hr _ ht _ h1)
      have e : w * (w⁻¹ * s * w) * w⁻¹ = s := by group
      rw [e, map_sub, map_mul, act_act_inv] at h2
      exact h2
    · have e3 : ∀ x y : Amb W, x * (hbar W * y) = hbar W * (x * y) := fun x y => by
        rw [← mul_assoc, ← hbar_comm, mul_assoc]
      have e4 : ∀ x y : Amb W, x * (cc W * y) = cc W * (x * y) := fun x y => by
        rw [← mul_assoc, ← cc_comm, mul_assoc]
      rw [conj_term, mul_add, add_mul, e3, e4, mul_assoc (hbar W), mul_assoc (cc W), conj_sum,
        grp_mul_vec, mul_assoc (vec W _), grp_mul_inv, mul_one]

lemma act_lin_root (hα : IsRootChoice W α) {s : W} (hs : s ∈ refl W) (w : W) :
    ∃ k : ℂ, k ≠ 0 ∧ act w.1 (lin (α s)) = algebraMap ℂ _ k * lin (α (w * s * w⁻¹)) := by
  obtain ⟨u, hu⟩ := root_ne hα hs
  have ht := refl_conj W w hs
  have hx : mv w.1 u ⬝ᵥ α (w * s * w⁻¹) ≠ 0 := by
    intro h
    have h1 := (hα _ ht _).1 h
    refine hu ((hα s hs u).2 ?_)
    have h2 := (mv_conj_eq_iff w.1 s.1 (mv w.1 u)).1 h1
    rwa [mv_inv_mv] at h2
  have hc := act_lin_cross (g := w.1) (a := α s) (b := α (w * s * w⁻¹))
    (x := mv w.1 u ⬝ᵥ α (w * s * w⁻¹)) (y := u ⬝ᵥ α s) (root_conj hα hs w u)
  refine ⟨(u ⬝ᵥ α s) / (mv w.1 u ⬝ᵥ α (w * s * w⁻¹)), div_ne_zero hu hx, ?_⟩
  have hx' : algebraMap ℂ (RatFun n) (mv w.1 u ⬝ᵥ α (w * s * w⁻¹)) ≠ 0 := by
    rw [Ne, map_eq_zero]; exact hx
  apply mul_left_cancel₀ hx'
  rw [hc, map_div₀, ← mul_assoc, mul_div_cancel₀ _ hx']

lemma act_prod (hα : IsRootChoice W α) (w : W) : ∃ k : ℂ, k ≠ 0 ∧
    act w.1 (∏ s ∈ refl W, lin (α s)) = algebraMap ℂ _ k * ∏ s ∈ refl W, lin (α s) := by
  classical
  have h : ∀ s : W, ∃ k : ℂ, k ≠ 0 ∧ (s ∈ refl W →
      act w.1 (lin (α s)) = algebraMap ℂ _ k * lin (α (w * s * w⁻¹))) := by
    intro s
    by_cases hs : s ∈ refl W
    · obtain ⟨k, hk, e⟩ := act_lin_root hα hs w
      exact ⟨k, hk, fun _ => e⟩
    · exact ⟨1, one_ne_zero, fun h => absurd h hs⟩
  choose k hk e using h
  refine ⟨∏ s ∈ refl W, k s, Finset.prod_ne_zero_iff.2 fun s _ => hk s, ?_⟩
  rw [map_prod, map_prod, Finset.prod_congr rfl fun s hs => e s hs, Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_bij (fun s _ => w * s * w⁻¹) (fun s hs => refl_conj W w hs)
    (fun s _ t _ h => by simpa using h)
    (fun t ht => ⟨w⁻¹ * t * w, by simpa using refl_conj W w⁻¹ ht, by group⟩) (fun s hs => rfl)

lemma regFunctions_act (hα : IsRootChoice W α) (hB : IsStable W B) (w : W) {g : RatFun n}
    (hg : g ∈ regFunctions W α B) : act w.1 g ∈ regFunctions W α B := by
  obtain ⟨m, hm⟩ := hg
  obtain ⟨k, hk, e⟩ := act_prod hα w
  refine ⟨m, ?_⟩
  have h1 := hB w _ hm
  rw [map_mul, map_pow, e, mul_pow, ← map_pow] at h1
  have h2 := B.mul_mem (B.algebraMap_mem ((k ^ m)⁻¹)) h1
  have hk' : algebraMap ℂ (RatFun n) (k ^ m)⁻¹ * algebraMap ℂ (RatFun n) (k ^ m) = 1 := by
    rw [← RingHom.map_mul, inv_mul_cancel₀ (pow_ne_zero _ hk), RingHom.map_one]
  have e2 : algebraMap ℂ (RatFun n) (k ^ m)⁻¹ * (act w.1 g * (algebraMap ℂ (RatFun n) (k ^ m) *
      (∏ s ∈ refl W, lin (α s)) ^ m)) = act w.1 g * (∏ s ∈ refl W, lin (α s)) ^ m := by
    rw [mul_left_comm (act w.1 g), ← mul_assoc, hk', one_mul]
  rwa [e2] at h2

lemma standard_conj (hα : IsRootChoice W α) (hB : IsStable W B) (w : W) {D : Amb W}
    (hD : D ∈ standardDunkl W α B) : grp W w * D * grp W w⁻¹ ∈ standardDunkl W α B := by
  induction hD using AddSubgroup.closure_induction with
  | zero => rw [mul_zero, zero_mul]; exact AddSubgroup.zero_mem _
  | add x y _ _ hx hy => rw [mul_add, add_mul]; exact AddSubgroup.add_mem _ hx hy
  | neg x _ hx => rw [mul_neg, neg_mul]; exact AddSubgroup.neg_mem _ hx
  | mem x hx =>
    obtain ⟨g, hg, v, rfl⟩ := hx
    refine AddSubgroup.subset_closure ⟨act w.1 g, regFunctions_act hα hB w hg, mv w.1 v, ?_⟩
    rw [conj_term, grp_mul_dunkl hα, mul_assoc (dunkl W α _), grp_mul_inv, mul_one]

lemma good_conj (hα : IsRootChoice W α) (hB : IsStable W B) (w : W) {D : Amb W}
    (hD : D ∈ goodDunkl W α B) : grp W w * D * grp W w⁻¹ ∈ goodDunkl W α B :=
  ⟨etingof_conj hB w hD.1, standard_conj hα hB w hD.2⟩

end Good

/-! ## The span of the Dunkl monomials contains `H°` -/

section Span

variable {n : ℕ} {W : Subgroup (Gl n)} [Finite W] {α : W → Fin n → ℂ}
  {B : Subalgebra ℂ (RatFun n)}

lemma nf_central (hα : IsRootChoice W α) {z : Amb W} (hz : ∀ x, z * x = x * z)
    (q : (RatFun n)[X][X]) (hq : polyIn W q = z) (s : (W × (Fin n → ℕ)) →₀ (RatFun n)[X][X]) :
    nf hα (s.mapRange (q * ·) (mul_zero _)) = z * nf hα s := by
  induction s using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapRange_zero, map_zero, mul_zero]
  | add a b ha hb =>
    rw [Finsupp.mapRange_add (fun x y => mul_add _ x y), map_add, map_add, mul_add, ha, hb]
  | single x p =>
    obtain ⟨w, a⟩ := x
    rw [Finsupp.mapRange_single, nf_single, nf_single, map_mul, hq, ← mul_assoc z, ← mul_assoc z,
      hz (grp W w), mul_assoc (grp W w) z]

/-- The constant `-1`. -/
def mone (n : ℕ) : (RatFun n)[X][X] := Polynomial.C (Polynomial.C (-1))

lemma mone_add (p : (RatFun n)[X][X]) : p + mone n * p = 0 := by
  have h : (1 : (RatFun n)[X][X]) + mone n = 0 := by
    have h1 : (1 : (RatFun n)[X][X]) = Polynomial.C (Polynomial.C 1) := by
      rw [Polynomial.C_1, Polynomial.C_1]
    rw [h1, mone, ← Polynomial.C_add, ← Polynomial.C_add, add_neg_cancel, Polynomial.C_0,
      Polynomial.C_0]
  calc p + mone n * p = (1 + mone n) * p := by rw [add_mul, one_mul]
    _ = 0 := by rw [h, zero_mul]

lemma nf_neg (hα : IsRootChoice W α) (s : (W × (Fin n → ℕ)) →₀ (RatFun n)[X][X]) :
    nf hα (s.mapRange (mone n * ·) (mul_zero _)) = -nf hα s := by
  have h : polyIn W (mone n) = -1 := by rw [mone, polyIn_C, (fn W).map_neg, (fn W).map_one]
  rw [nf_central hα (z := -1) (fun x => by rw [neg_one_mul, mul_neg_one]) _ h, neg_one_mul]

lemma nf_inj' (hα : IsRootChoice W α) {a b : (W × (Fin n → ℕ)) →₀ (RatFun n)[X][X]}
    (h : nf hα a = nf hα b) : a = b := by
  have h1 : nf hα (a + b.mapRange (mone n * ·) (mul_zero _)) = 0 := by
    rw [map_add, nf_neg, h, add_neg_cancel]
  have h2 := nf_inj hα _ h1
  refine Finsupp.ext fun x => ?_
  have h3 := DFunLike.congr_fun h2 x
  rw [Finsupp.add_apply, Finsupp.mapRange_apply, Finsupp.zero_apply] at h3
  have h4 := mone_add (b x)
  calc a x = a x + (b x + mone n * b x) := by rw [h4, add_zero]
    _ = (a x + mone n * b x) + b x := by rw [add_assoc, add_comm (b x)]
    _ = b x := by rw [h3, zero_add]

/-- The span of all `w p Dᵃ`. -/
def SS (hα : IsRootChoice W α) : AddSubgroup (Amb W) where
  carrier := {y | ∃ t, nf hα t = y}
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨s + t, map_add _ _ _⟩
  neg_mem' := by
    rintro _ ⟨s, rfl⟩
    exact ⟨_, nf_neg hα s⟩

lemma mem_SS (hα : IsRootChoice W α) (w : W) (p : (RatFun n)[X][X]) (a : Fin n → ℕ) :
    grp W w * polyIn W p * mon (du α) (du_comm hα) a ∈ SS hα :=
  ⟨Finsupp.single (w, a) p, nf_single hα w a p⟩

lemma mon_mem_SS (hα : IsRootChoice W α) (a : Fin n → ℕ) : mon (du α) (du_comm hα) a ∈ SS hα := by
  have := mem_SS hα 1 1 a
  rwa [map_one, grp_one, one_mul, one_mul] at this

lemma SS_left (hα : IsRootChoice W α) {x : Amb W}
    (h : ∀ w p a, x * (grp W w * polyIn W p * mon (du α) (du_comm hα) a) ∈ SS hα) {y : Amb W}
    (hy : y ∈ SS hα) : x * y ∈ SS hα := by
  obtain ⟨t, rfl⟩ := hy
  induction t using Finsupp.induction_linear with
  | zero => rw [map_zero, mul_zero]; exact AddSubgroup.zero_mem _
  | add s t hs ht => rw [map_add, mul_add]; exact AddSubgroup.add_mem _ hs ht
  | single x p => obtain ⟨w, a⟩ := x; rw [nf_single]; exact h w p a

lemma SS_grp (hα : IsRootChoice W α) (v : W) {y : Amb W} (hy : y ∈ SS hα) :
    grp W v * y ∈ SS hα := by
  refine SS_left hα (fun w p a => ?_) hy
  rw [← mul_assoc, ← mul_assoc, grp_mul_grp]
  exact mem_SS hα _ _ _

lemma SS_fn (hα : IsRootChoice W α) (g : RatFun n) {y : Amb W} (hy : y ∈ SS hα) :
    fn W g * y ∈ SS hα := by
  refine SS_left hα (fun w p a => ?_) hy
  have e : fn W g * grp W w = grp W w * polyIn W (Polynomial.C (Polynomial.C (act w.1⁻¹ g))) := by
    rw [polyIn_C, grp_mul_fn, act_act_inv]
  rw [← mul_assoc, ← mul_assoc, e, mul_assoc (grp W w), ← map_mul]
  exact mem_SS hα _ _ _

lemma SS_central (hα : IsRootChoice W α) {z : Amb W} (hz : ∀ x, z * x = x * z)
    (q : (RatFun n)[X][X]) (hq : polyIn W q = z) {y : Amb W} (hy : y ∈ SS hα) : z * y ∈ SS hα := by
  refine SS_left hα (fun w p a => ?_) hy
  rw [← mul_assoc, ← mul_assoc, hz, mul_assoc (grp W w), ← hq, ← map_mul]
  exact mem_SS hα _ _ _

lemma SS_hbar (hα : IsRootChoice W α) {y : Amb W} (hy : y ∈ SS hα) : hbar W * y ∈ SS hα :=
  SS_central hα (hbar_comm W) _ polyIn_X hy

lemma SS_cc (hα : IsRootChoice W α) {y : Amb W} (hy : y ∈ SS hα) : cc W * y ∈ SS hα :=
  SS_central hα (cc_comm W) _ polyIn_CX hy

lemma dunkl_mon (hα : IsRootChoice W α) (v : Fin n → ℂ) (a : Fin n → ℕ) :
    dunkl W α v * mon (du α) (du_comm hα) a ∈ SS hα := by
  rw [dunkl_expand, Finset.sum_mul]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  have e : dunkl W α (Pi.single i 1) = mon (du α) (du_comm hα) (Pi.single i 1) := by
    rw [mon_single]; rfl
  rw [mul_assoc, e, ← mon_add]
  exact SS_fn hα _ (mon_mem_SS hα _)

lemma SS_dunkl (hα : IsRootChoice W α) (v : Fin n → ℂ) {y : Amb W} (hy : y ∈ SS hα) :
    dunkl W α v * y ∈ SS hα := by
  refine SS_left hα (fun w p a => ?_) hy
  have e : dunkl W α v * grp W w = grp W w * dunkl W α (mv w.1⁻¹ v) := by
    rw [grp_mul_dunkl hα, mv_mv_inv]
  rw [← mul_assoc, ← mul_assoc, e, mul_assoc, mul_assoc]
  refine SS_grp hα w ?_
  generalize mv w.1⁻¹ v = u
  have hpow : ∀ (z : Amb W), (∀ y ∈ SS hα, z * y ∈ SS hα) → ∀ (k : ℕ), ∀ y ∈ SS hα,
      z ^ k * y ∈ SS hα := by
    intro z hz k
    induction k with
    | zero => intro y hy; rwa [pow_zero, one_mul]
    | succ k ih => intro y hy; rw [pow_succ, mul_assoc]; exact ih _ (hz y hy)
  have base : ∀ f : RatFun n, dunkl W α u * (fn W f * mon (du α) (du_comm hα) a) ∈ SS hα := by
    intro f
    rw [← mul_assoc, dunkl_mul_fn, add_mul, sub_mul, mul_assoc, mul_assoc, mul_assoc, Finset.sum_mul]
    refine AddSubgroup.add_mem _ (SS_fn hα _ (dunkl_mon hα _ _)) (AddSubgroup.sub_mem _
      (SS_hbar hα (SS_fn hα _ (mon_mem_SS hα _))) (SS_cc hα (AddSubgroup.sum_mem _ fun s _ => ?_)))
    rw [mul_assoc]
    exact SS_fn hα _ (SS_grp hα _ (mon_mem_SS hα _))
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul, mul_add]; exact AddSubgroup.add_mem _ hp hq
  | monomial i q =>
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [(Polynomial.monomial i).map_add, map_add, add_mul, mul_add]
      exact AddSubgroup.add_mem _ hp hq
    | monomial j f =>
      have e1 : polyIn W (Polynomial.monomial i (Polynomial.monomial j f)) =
          hbar W ^ i * (cc W ^ j * fn W f) := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
          Polynomial.C_mul, Polynomial.C_pow, map_mul, map_mul, map_pow, map_pow, polyIn_C,
          polyIn_X, polyIn_CX, (Commute.pow_left (hbar_comm W _) i).eq,
          (Commute.pow_left (cc_comm W _) j).eq]
      have e2 : ∀ x y : Amb W, x * (hbar W ^ i * y) = hbar W ^ i * (x * y) := fun x y => by
        rw [← mul_assoc, ← (Commute.pow_left (hbar_comm W x) i).eq, mul_assoc]
      have e3 : ∀ x y : Amb W, x * (cc W ^ j * y) = cc W ^ j * (x * y) := fun x y => by
        rw [← mul_assoc, ← (Commute.pow_left (cc_comm W x) j).eq, mul_assoc]
      rw [e1, mul_assoc, mul_assoc, e2, e3]
      exact hpow _ (fun y => SS_hbar hα) i _ (hpow _ (fun y => SS_cc hα) j _ (base f))

lemma cherednik_SS (hα : IsRootChoice W α) {x : Amb W} (hx : x ∈ smallCherednik W α B) :
    ∀ y ∈ SS hα, x * y ∈ SS hα := by
  induction hx using Subring.closure_induction with
  | zero => intro y _; rw [zero_mul]; exact AddSubgroup.zero_mem _
  | one => intro y hy; rwa [one_mul]
  | add a b _ _ ha hb => intro y hy; rw [add_mul]; exact AddSubgroup.add_mem _ (ha y hy) (hb y hy)
  | neg a _ ha => intro y hy; rw [neg_mul]; exact AddSubgroup.neg_mem _ (ha y hy)
  | mul a b _ _ ha hb => intro y hy; rw [mul_assoc]; exact ha _ (hb y hy)
  | mem x hx =>
    intro y hy
    rcases hx with ((⟨f, _, rfl⟩ | ⟨w, rfl⟩) | hD) | (rfl | rfl)
    · exact SS_fn hα f hy
    · exact SS_grp hα w hy
    · have hD' := hD.2
      clear hD
      induction hD' using AddSubgroup.closure_induction with
      | zero => rw [zero_mul]; exact AddSubgroup.zero_mem _
      | add a b _ _ ha hb => rw [add_mul]; exact AddSubgroup.add_mem _ ha hb
      | neg a _ ha => rw [neg_mul]; exact AddSubgroup.neg_mem _ ha
      | mem x hx =>
        obtain ⟨g, _, v, rfl⟩ := hx
        rw [mul_assoc]
        exact SS_fn hα g (SS_dunkl hα v hy)
    · exact SS_hbar hα hy
    · exact SS_cc hα hy

/-- Normal forms without constant term. -/
def NN (hα : IsRootChoice W α) : AddSubgroup (Amb W) where
  carrier := {x | ∃ t : (W × (Fin n → ℕ)) →₀ (RatFun n)[X][X], (∀ w, t (w, 0) = 0) ∧ nf hα t = x}
  zero_mem' := ⟨0, fun _ => rfl, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    exact ⟨s + t, fun w => by rw [Finsupp.add_apply, hs, ht, add_zero], map_add _ _ _⟩
  neg_mem' := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, fun w => by rw [Finsupp.mapRange_apply, hs, mul_zero], nf_neg hα s⟩

lemma SS_mul_du (hα : IsRootChoice W α) (i : Fin n) {y : Amb W} (hy : y ∈ SS hα) :
    y * dunkl W α (Pi.single i 1) ∈ NN hα := by
  classical
  obtain ⟨t, rfl⟩ := hy
  induction t using Finsupp.induction_linear with
  | zero => rw [map_zero, zero_mul]; exact AddSubgroup.zero_mem _
  | add s t hs ht => rw [map_add, add_mul]; exact AddSubgroup.add_mem _ hs ht
  | single x p =>
    obtain ⟨w, a⟩ := x
    have e : dunkl W α (Pi.single i 1) = mon (du α) (du_comm hα) (Pi.single i 1) := by
      rw [mon_single]; rfl
    refine ⟨Finsupp.single (w, a + Pi.single i 1) p, fun v => ?_, ?_⟩
    · refine Finsupp.single_eq_of_ne fun h => ?_
      have h1 := congrFun (Prod.ext_iff.1 h).2 i
      simp at h1
    · rw [nf_single, nf_single, mon_add, e]
      simp only [mul_assoc]

lemma good_NN (hα : IsRootChoice W α) {x D : Amb W} (hx : x ∈ smallCherednik W α B)
    (hD : D ∈ goodDunkl W α B) : x * D ∈ NN hα := by
  have hD' := hD.2
  clear hD
  induction hD' using AddSubgroup.closure_induction with
  | zero => rw [mul_zero]; exact AddSubgroup.zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact AddSubgroup.add_mem _ ha hb
  | neg a _ ha => rw [mul_neg]; exact AddSubgroup.neg_mem _ ha
  | mem z hz =>
    obtain ⟨g, _, v, rfl⟩ := hz
    rw [dunkl_expand, Finset.mul_sum, Finset.mul_sum]
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    rw [← mul_assoc, ← mul_assoc, mul_assoc x, ← (fn W).map_mul]
    refine SS_mul_du hα i (cherednik_SS hα hx _ ?_)
    have h1 : (1 : Amb W) ∈ SS hα := by
      have := mon_mem_SS hα (0 : Fin n → ℕ)
      rwa [mon_zero] at this
    have := SS_fn hα (g * algebraMap ℂ _ (v i)) h1
    rwa [mul_one] at this

lemma one_mem_SS (hα : IsRootChoice W α) : (1 : Amb W) ∈ SS hα := by
  have := mon_mem_SS hα (0 : Fin n → ℕ)
  rwa [mon_zero] at this

lemma cherednik_mem_SS (hα : IsRootChoice W α) {x : Amb W} (hx : x ∈ smallCherednik W α B) :
    x ∈ SS hα := by
  have := cherednik_SS hα hx 1 (one_mem_SS hα)
  rwa [mul_one] at this

end Span

/-! ## The quotients -/

section Quot

set_option synthInstance.maxHeartbeats 400000

set_option maxHeartbeats 1000000

variable {n : ℕ} {W : Subgroup (Gl n)} [Finite W] {α : W → Fin n → ℂ}
  {B : Subalgebra ℂ (RatFun n)}

lemma specialize_surj : Function.Surjective (specialize W α B) := RingCon.mk'_surjective _

/-- The two-sided ideal generated by `ħ` consists of the multiples of `ħ`. -/
lemma specialize_ker {x : smallCherednik W α B} (h : specialize W α B x = 0) :
    ∃ y : smallCherednik W α B, x = hbarH W α B * y := by
  have hc : ∀ x : smallCherednik W α B, hbarH W α B * x = x * hbarH W α B := fun x =>
    Subtype.ext (hbar_comm W x.1)
  have h1 : x ∈ TwoSidedIdeal.span {hbarH W α B} := by
    rw [TwoSidedIdeal.mem_iff]
    exact (RingCon.eq _).1 h
  let I : TwoSidedIdeal (smallCherednik W α B) :=
    TwoSidedIdeal.mk' {x | ∃ y, x = hbarH W α B * y} ⟨0, (mul_zero _).symm⟩
      (by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, (mul_add _ _ _).symm⟩)
      (by rintro _ ⟨a, rfl⟩; exact ⟨-a, (mul_neg _ _).symm⟩)
      (by rintro x _ ⟨a, rfl⟩; exact ⟨x * a, by rw [← mul_assoc, ← hc, mul_assoc]⟩)
      (by rintro _ y ⟨a, rfl⟩; exact ⟨a * y, by rw [mul_assoc]⟩)
  have h2 : TwoSidedIdeal.span {hbarH W α B} ≤ I := by
    rw [TwoSidedIdeal.span_le]
    rintro _ rfl
    exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).2 ⟨1, (mul_one _).symm⟩
  exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).1 (h2 h1)

lemma specialize_hbar : specialize W α B (hbarH W α B) = 0 := by
  have h1 : hbarH W α B ∈ TwoSidedIdeal.span {hbarH W α B} := TwoSidedIdeal.subset_span rfl
  rw [TwoSidedIdeal.mem_iff] at h1
  exact (RingCon.eq _).2 h1

/-- `N + ħ S`. -/
def ZZ (hα : IsRootChoice W α) : AddSubgroup (Amb W) where
  carrier := {x | ∃ a ∈ NN hα, ∃ b ∈ SS hα, x = a + hbar W * b}
  zero_mem' := ⟨0, AddSubgroup.zero_mem _, 0, AddSubgroup.zero_mem _, by rw [mul_zero, add_zero]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
    exact ⟨a + a', AddSubgroup.add_mem _ ha ha', b + b', AddSubgroup.add_mem _ hb hb', by
      rw [mul_add]; abel⟩
  neg_mem' := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨-a, AddSubgroup.neg_mem _ ha, -b, AddSubgroup.neg_mem _ hb, by rw [mul_neg]; abel⟩

lemma hbar_mem_ZZ (hα : IsRootChoice W α) (r y : smallCherednik W α B) :
    ((r * (hbarH W α B * y) : smallCherednik W α B) : Amb W) ∈ ZZ hα := by
  refine ⟨0, AddSubgroup.zero_mem _, (r * y : smallCherednik W α B),
    cherednik_mem_SS hα (r * y).2, ?_⟩
  show r.1 * (hbar W * y.1) = 0 + hbar W * (r.1 * y.1)
  rw [zero_add, ← mul_assoc, ← hbar_comm, mul_assoc]

lemma leftIdealJ_lift (hα : IsRootChoice W α) {z : smallCherednikZero W α B}
    (hz : z ∈ leftIdealJ W α B) : ∀ x : smallCherednik W α B, specialize W α B x = z →
      ∀ r : smallCherednik W α B, ((r * x : smallCherednik W α B) : Amb W) ∈ ZZ hα := by
  have step : ∀ x x' : smallCherednik W α B, specialize W α B x = specialize W α B x' →
      ∀ r : smallCherednik W α B, ((r * x' : smallCherednik W α B) : Amb W) ∈ ZZ hα →
        ((r * x : smallCherednik W α B) : Amb W) ∈ ZZ hα := by
    intro x x' h r hr
    obtain ⟨y, hy⟩ := specialize_ker (x := x - x') (by rw [map_sub, h, sub_self])
    have e : r * x = r * x' + r * (hbarH W α B * y) := by
      rw [← hy, ← mul_add, add_sub_cancel]
    rw [e]
    exact AddSubgroup.add_mem _ hr (hbar_mem_ZZ hα r y)
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨D, hD, rfl⟩ := hz
    intro x hx r
    refine step x D hx r ?_
    exact ⟨_, good_NN hα r.2 hD, 0, AddSubgroup.zero_mem _, by rw [mul_zero, add_zero]; rfl⟩
  | zero =>
    intro x hx r
    refine step x 0 (by rw [hx, map_zero]) r ?_
    rw [mul_zero]; exact AddSubgroup.zero_mem _
  | add z z' _ _ hz hz' =>
    intro x hx r
    obtain ⟨y, rfl⟩ := specialize_surj z
    obtain ⟨y', rfl⟩ := specialize_surj z'
    refine step x (y + y') (by rw [hx, map_add]) r ?_
    rw [mul_add]
    exact AddSubgroup.add_mem _ (hz y rfl r) (hz' y' rfl r)
  | smul s z _ hz =>
    intro x hx r
    obtain ⟨y, rfl⟩ := specialize_surj z
    obtain ⟨s', rfl⟩ := specialize_surj s
    refine step x (s' * y) (by rw [hx, map_mul]; rfl) r ?_
    rw [← mul_assoc]
    exact hz y rfl (r * s')

/-! ## Injectivity of `ρ` -/

/-- The basis `w cʲ` of `𝐤W` over `ℂ`. -/
def kWBasis (W : Subgroup (Gl n)) : Module.Basis (Σ _ : W, ℕ) ℂ (MonoidAlgebra (Polynomial ℂ) W) :=
  (Finsupp.basis fun _ : W => Polynomial.basisMonomials ℂ).map
    (MonoidAlgebra.coeffLinearEquiv ℂ).symm

lemma kWBasis_repr (a : MonoidAlgebra (Polynomial ℂ) W) (w : W) (j : ℕ) :
    (kWBasis W).repr a ⟨w, j⟩ = (a.coeff w).coeff j := rfl

/-- `ℂ[c] → ℂ(V)[c][ħ]` -/
def parP : Polynomial ℂ →+* (RatFun n)[X][X] :=
  Polynomial.C.comp (Polynomial.mapRingHom (algebraMap ℂ (RatFun n)))

lemma parH_coe (p : Polynomial ℂ) : ((parH W α B p : smallCherednik W α B) : Amb W) =
    polyIn W (parP p) := by
  have : (smallCherednik W α B).subtype.comp (parH W α B) = (polyIn W).comp parP := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · show ((parH W α B (Polynomial.C a) : smallCherednik W α B) : Amb W) =
        polyIn W (parP (Polynomial.C a))
      have h1 : parH W α B (Polynomial.C a) = fnH W α B (algebraMap ℂ B a) :=
        Polynomial.eval₂_C _ _
      have h2 : parP (n := n) (Polynomial.C a) =
          Polynomial.C (Polynomial.C (algebraMap ℂ (RatFun n) a)) := by
        rw [parP, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
      rw [h1, h2, polyIn_C]; rfl
    · show ((parH W α B Polynomial.X : smallCherednik W α B) : Amb W) = polyIn W (parP Polynomial.X)
      have h1 : parH W α B Polynomial.X = ⟨cc W, Subring.subset_closure (Or.inr (Or.inr rfl))⟩ :=
        Polynomial.eval₂_X _ _
      have h2 : parP (n := n) Polynomial.X = Polynomial.C Polynomial.X := by
        rw [parP, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X]
      rw [h1, h2, polyIn_CX]
  exact DFunLike.congr_fun this p

lemma par_grp (p : Polynomial ℂ) (w : W) :
    polyIn W (parP p) * grp W w = grp W w * polyIn W (parP p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
  | monomial j r =>
    have : polyIn W (parP (Polynomial.monomial j r)) =
        fn W (algebraMap ℂ (RatFun n) r) * cc W ^ j := by
      rw [parP, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_pow, map_mul, map_pow,
        polyIn_C, polyIn_CX]
    rw [this, mul_assoc, (Commute.pow_left (cc_comm W (grp W w)) j).eq, ← mul_assoc, ← mul_assoc,
      grp_mul_const]

lemma incl_tmul (f : B) (a : MonoidAlgebra (Polynomial ℂ) W) :
    incl W α B (f ⊗ₜ a) = fnH W α B f * kWH W α B a := rfl

lemma kWH_single (w : W) (p : Polynomial ℂ) :
    kWH W α B (MonoidAlgebra.single w p) = parH W α B p * grpH W α B w :=
  MonoidAlgebra.liftNC_single _ _ _ _

lemma incl_nf (hα : IsRootChoice W α) (x : B ⊗[ℂ] MonoidAlgebra (Polynomial ℂ) W) :
    ∃ T : (W × (Fin n → ℕ)) →₀ (RatFun n)[X][X], ((incl W α B x : smallCherednik W α B) : Amb W) =
      nf hα T ∧ ∀ w j, ((T (w, 0)).coeff 0).coeff j =
        act w.1⁻¹ ((TensorProduct.equivFinsuppOfBasisRight (kWBasis W) x ⟨w, j⟩ : B) : RatFun n) := by
  classical
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [map_zero, map_zero]; rfl, fun w j => by simp⟩
  | add x y hx hy =>
    obtain ⟨S, h1, h2⟩ := hx
    obtain ⟨T, h3, h4⟩ := hy
    refine ⟨S + T, by rw [map_add, map_add, ← h1, ← h3]; rfl, fun w j => ?_⟩
    rw [Finsupp.add_apply, Polynomial.coeff_add, Polynomial.coeff_add, h2, h4, map_add,
      Finsupp.add_apply, ← map_add]; rfl
  | tmul f a =>
    induction a using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by rw [tmul_zero, map_zero, map_zero]; rfl, fun w j => by simp⟩
    | add a b hx hy =>
      obtain ⟨S, h1, h2⟩ := hx
      obtain ⟨T, h3, h4⟩ := hy
      refine ⟨S + T, by rw [tmul_add, map_add, map_add, ← h1, ← h3]; rfl, fun w j => ?_⟩
      rw [Finsupp.add_apply, Polynomial.coeff_add, Polynomial.coeff_add, h2, h4, tmul_add, map_add,
        Finsupp.add_apply, ← map_add]; rfl
    | single v p =>
      refine ⟨Finsupp.single (v, 0) (Polynomial.C (Polynomial.C (act v.1⁻¹ f)) * parP p), ?_, ?_⟩
      · rw [incl_tmul, kWH_single, nf_single, mon_zero, mul_one, map_mul, polyIn_C]
        show fn W f * (((parH W α B p : smallCherednik W α B) : Amb W) * grp W v) = _
        rw [parH_coe, par_grp, ← mul_assoc, ← mul_assoc, grp_mul_fn, act_act_inv]
      · intro w j
        rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, kWBasis_repr]
        by_cases h : v = w
        · subst h
          rw [Finsupp.single_eq_same, parP, RingHom.comp_apply, ← Polynomial.C_mul,
            Polynomial.coeff_C_zero, Polynomial.coeff_C_mul, Polynomial.coe_mapRingHom,
            Polynomial.coeff_map]
          have e : (MonoidAlgebra.single v p).coeff v = p := by simp
          rw [e]
          have e2 : ((p.coeff j • f : B) : RatFun n) = algebraMap ℂ _ (p.coeff j) * (f : RatFun n) := by
            rw [← Algebra.smul_def]; rfl
          rw [e2, map_mul, act_const, mul_comm]
        · have e : (MonoidAlgebra.single v p).coeff w = 0 := by simp [Finsupp.single_apply, h]
          rw [e, Polynomial.coeff_zero, zero_smul, Finsupp.single_eq_of_ne
            (fun h' => h (Prod.ext_iff.1 h').1.symm)]
          simp

lemma rho_app (x : B ⊗[ℂ] MonoidAlgebra (Polynomial ℂ) W) :
    rho W α B x = (leftIdealJ W α B).mkQ (specialize W α B (incl W α B x)) := rfl

lemma rho_inj (hα : IsRootChoice W α) : Function.Injective (rho W α B) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [rho_app, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  have h1 := leftIdealJ_lift hα hx _ rfl 1
  rw [one_mul] at h1
  obtain ⟨_, ⟨t, ht, rfl⟩, _, ⟨s, rfl⟩, h2⟩ := h1
  obtain ⟨T, h3, h4⟩ := incl_nf hα x
  -- `ħ` times a normal form
  have h5 : hbar W * nf hα s = nf hα (s.mapRange (Polynomial.X * ·) (mul_zero _)) :=
    (nf_central hα (hbar_comm W) _ polyIn_X s).symm
  rw [h3, h5, ← map_add] at h2
  have h6 := nf_inj' hα h2
  apply (TensorProduct.equivFinsuppOfBasisRight (kWBasis W)).injective
  rw [map_zero]
  refine Finsupp.ext fun ⟨w, j⟩ => ?_
  have h7 := h4 w j
  rw [h6, Finsupp.add_apply, ht, zero_add, Finsupp.mapRange_apply, Polynomial.coeff_X_mul_zero,
    Polynomial.coeff_zero] at h7
  have h8 := (map_eq_zero_iff _ (act w.1⁻¹).injective).1 h7.symm
  exact Subtype.ext h8

/-! ## Surjectivity of `ρ` -/

/-- The projection `H°_c → M_{0,c}`. -/
def proj (W : Subgroup (Gl n)) [Finite W] (α : W → Fin n → ℂ) (B : Subalgebra ℂ (RatFun n)) :
    smallCherednik W α B →+ MZero W α B :=
  (leftIdealJ W α B).mkQ.toAddMonoidHom.comp (specialize W α B).toAddMonoidHom

lemma proj_mul (x y : smallCherednik W α B) :
    proj W α B (x * y) = specialize W α B x • proj W α B y := by
  show (leftIdealJ W α B).mkQ (specialize W α B (x * y)) = _
  rw [map_mul]; rfl

lemma proj_incl (x : B ⊗[ℂ] MonoidAlgebra (Polynomial ℂ) W) :
    proj W α B (incl W α B x) = rho W α B x := rfl

lemma proj_J {D : smallCherednik W α B} (hD : (D : Amb W) ∈ goodDunkl W α B) :
    proj W α B D = 0 := by
  show (leftIdealJ W α B).mkQ (specialize W α B D) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨D, hD, rfl⟩

lemma proj_mul_J (x : smallCherednik W α B) {D : smallCherednik W α B}
    (hD : (D : Amb W) ∈ goodDunkl W α B) : proj W α B (x * D) = 0 := by
  rw [proj_mul, proj_J hD, smul_zero]

lemma proj_hbar (x : smallCherednik W α B) : proj W α B (hbarH W α B * x) = 0 := by
  rw [proj_mul, specialize_hbar, zero_smul]

/-- Elements of `H°` whose class is in the image of `ρ`. -/
def Good (W : Subgroup (Gl n)) [Finite W] (α : W → Fin n → ℂ) (B : Subalgebra ℂ (RatFun n)) :
    AddSubgroup (smallCherednik W α B) where
  carrier := {x | ∃ t, rho W α B t = proj W α B x}
  zero_mem' := ⟨0, by rw [map_zero, map_zero]⟩
  add_mem' := by
    rintro x y ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨s + t, by rw [map_add, map_add, hs, ht]⟩
  neg_mem' := by
    rintro x ⟨s, hs⟩
    refine ⟨(-1 : ℂ) • s, ?_⟩
    have h : (-1 : ℂ) • s + s = 0 := by
      calc (-1 : ℂ) • s + s = (-1 : ℂ) • s + (1 : ℂ) • s := by rw [one_smul]
        _ = 0 := by rw [← add_smul, neg_add_cancel, zero_smul]
    rw [(proj W α B).map_neg, ← hs, eq_neg_iff_add_eq_zero, ← map_add, h, map_zero]

lemma good_basic (f : B) (p : Polynomial ℂ) (w : W) :
    fnH W α B f * (parH W α B p * grpH W α B w) ∈ Good W α B :=
  ⟨f ⊗ₜ MonoidAlgebra.single w p, by rw [← proj_incl, incl_tmul, kWH_single]⟩

lemma good_step {x : smallCherednik W α B}
    (h : ∀ f p w, x * (fnH W α B f * (parH W α B p * grpH W α B w)) ∈ Good W α B)
    {y : smallCherednik W α B} (hy : y ∈ Good W α B) : x * y ∈ Good W α B := by
  obtain ⟨t, ht⟩ := hy
  have h1 : ∀ t : B ⊗[ℂ] MonoidAlgebra (Polynomial ℂ) W, x * incl W α B t ∈ Good W α B := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, mul_zero]; exact AddSubgroup.zero_mem _
    | add a b ha hb => rw [map_add, mul_add]; exact AddSubgroup.add_mem _ ha hb
    | tmul f a =>
      induction a using MonoidAlgebra.induction_linear with
      | zero => rw [tmul_zero, map_zero, mul_zero]; exact AddSubgroup.zero_mem _
      | add a b ha hb => rw [tmul_add, map_add, mul_add]; exact AddSubgroup.add_mem _ ha hb
      | single w p => rw [incl_tmul, kWH_single]; exact h f p w
  have h2 : proj W α B (x * y) = proj W α B (x * incl W α B t) := by
    rw [proj_mul, proj_mul, proj_incl]
    exact congrArg _ ht.symm
  obtain ⟨t', ht'⟩ := h1 t
  exact ⟨t', ht'.trans h2.symm⟩

lemma parH_comm (p : Polynomial ℂ) (f : B) (w : W) :
    parH W α B p * fnH W α B f = fnH W α B f * parH W α B p := by
  refine Subtype.ext ?_
  show (parH W α B p : Amb W) * fn W f = fn W f * (parH W α B p : Amb W)
  rw [parH_coe]
  clear w
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
  | monomial j r =>
    have : polyIn W (parP (Polynomial.monomial j r)) =
        fn W (algebraMap ℂ (RatFun n) r) * cc W ^ j := by
      rw [parP, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_pow, map_mul, map_pow,
        polyIn_C, polyIn_CX]
    rw [this, mul_assoc, (Commute.pow_left (cc_comm W _) j).eq, ← mul_assoc, ← mul_assoc, fn_comm]

lemma parH_grp (p : Polynomial ℂ) (w : W) :
    parH W α B p * grpH W α B w = grpH W α B w * parH W α B p := by
  refine Subtype.ext ?_
  show (parH W α B p : Amb W) * grp W w = grp W w * (parH W α B p : Amb W)
  rw [parH_coe, par_grp]

lemma parH_X : parH W α B Polynomial.X = ⟨cc W, Subring.subset_closure (Or.inr (Or.inr rfl))⟩ :=
  Polynomial.eval₂_X _ _

lemma good_mul (hα : IsRootChoice W α) (hB : IsStable W B) {x : Amb W}
    (hx : x ∈ smallCherednik W α B) :
    ∀ y ∈ Good W α B, (⟨x, hx⟩ : smallCherednik W α B) * y ∈ Good W α B := by
  induction hx using Subring.closure_induction with
  | zero => intro y _; exact (zero_mul y).symm ▸ AddSubgroup.zero_mem _
  | one => intro y hy; exact (one_mul y).symm ▸ hy
  | add a b ha' hb' ha hb =>
    intro y hy
    exact (add_mul (⟨a, ha'⟩ : smallCherednik W α B) ⟨b, hb'⟩ y).symm ▸
      AddSubgroup.add_mem _ (ha y hy) (hb y hy)
  | neg a ha' ha =>
    intro y hy
    exact (neg_mul (⟨a, ha'⟩ : smallCherednik W α B) y).symm ▸ AddSubgroup.neg_mem _ (ha y hy)
  | mul a b ha' hb' ha hb =>
    intro y hy
    exact (mul_assoc (⟨a, ha'⟩ : smallCherednik W α B) ⟨b, hb'⟩ y).symm ▸ ha _ (hb y hy)
  | mem x hx =>
    intro y hy
    refine good_step (fun f p w => ?_) hy
    have hx' := hx
    rcases hx with ((⟨g, hg, rfl⟩ | ⟨v, rfl⟩) | hD) | (rfl | rfl)
    · have e : (⟨fn W g, Subring.subset_closure hx'⟩ : smallCherednik W α B) = fnH W α B ⟨g, hg⟩ := rfl
      rw [e, ← mul_assoc, ← map_mul]
      exact good_basic _ _ _
    · have e : (⟨grp W v, Subring.subset_closure hx'⟩ : smallCherednik W α B) = grpH W α B v := rfl
      have e2 : grpH W α B v * fnH W α B f = fnH W α B ⟨act v.1 f, hB v f f.2⟩ * grpH W α B v :=
        Subtype.ext (grp_mul_fn W v f)
      rw [e, ← mul_assoc, e2, mul_assoc, ← mul_assoc (grpH W α B v), ← parH_grp, mul_assoc, ← map_mul]
      exact good_basic _ _ _
    · -- move the good Dunkl operator to the right
      obtain ⟨g0, h0, g, hg, e⟩ := etingof_fn hB hD.1 f.2
      set D : smallCherednik W α B := ⟨x, Subring.subset_closure hx'⟩ with hDdef
      have hD' : grp W w⁻¹ * x * grp W w ∈ goodDunkl W α B := by
        have := good_conj hα hB w⁻¹ hD
        rwa [inv_inv] at this
      let D' : smallCherednik W α B :=
        ⟨grp W w⁻¹ * x * grp W w, Subring.subset_closure (Or.inl (Or.inr hD'))⟩
      have hw : D * grpH W α B w = grpH W α B w * D' := Subtype.ext (by
        show x * grp W w = grp W w * (grp W w⁻¹ * x * grp W w)
        rw [← mul_assoc, ← mul_assoc, grp_mul_inv, one_mul])
      let gB : W → B := fun s => if h : s ∈ refl W then ⟨g s, hg s h⟩ else 0
      have hgB : ∀ s ∈ refl W, (gB s : RatFun n) = g s := fun s hs => by simp [gB, hs]
      let c' : smallCherednik W α B := parH W α B Polynomial.X
      have hDp : D * parH W α B p = parH W α B p * D := by
        refine Subtype.ext ?_
        show x * (parH W α B p : Amb W) = (parH W α B p : Amb W) * x
        rw [parH_coe]
        induction p using Polynomial.induction_on' with
        | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
        | monomial j r =>
          have h1 : polyIn W (parP (Polynomial.monomial j r)) =
              fn W (algebraMap ℂ (RatFun n) r) * cc W ^ j := by
            rw [parP, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_monomial,
              ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_pow, map_mul,
              map_pow, polyIn_C, polyIn_CX]
          have h2 : x * fn W (algebraMap ℂ (RatFun n) r) = fn W (algebraMap ℂ (RatFun n) r) * x := by
            have h3 := hD.2
            clear_value D
            clear e hD hD' D' hw hDdef hx'
            induction h3 using AddSubgroup.closure_induction with
            | zero => rw [zero_mul, mul_zero]
            | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
            | neg a _ ha => rw [neg_mul, mul_neg, ha]
            | mem x hx =>
              obtain ⟨g, _, v, rfl⟩ := hx
              have h4 : dunkl W α v * fn W (algebraMap ℂ (RatFun n) r) =
                  fn W (algebraMap ℂ (RatFun n) r) * dunkl W α v := by
                rw [dunkl_mul_fn, constField_const, map_zero, mul_zero]
                have : ∑ s ∈ refl W, fn W (bc α s v * (act s.1 (algebraMap ℂ (RatFun n) r) -
                    algebraMap ℂ (RatFun n) r)) * grp W s = 0 :=
                  Finset.sum_eq_zero fun s _ => by
                    rw [act_const, sub_self, mul_zero, map_zero, zero_mul]
                rw [this, mul_zero, sub_zero, add_zero]
              rw [mul_assoc, h4, ← mul_assoc, ← mul_assoc, fn_comm]
          rw [h1, ← mul_assoc, h2, mul_assoc, mul_assoc, (Commute.pow_left (cc_comm W x) j).eq]
      have main : D * fnH W α B f = fnH W α B f * D + (hbarH W α B * fnH W α B ⟨g0, h0⟩ +
          c' * ∑ s ∈ refl W, fnH W α B (gB s) * grpH W α B s) := by
        refine Subtype.ext ?_
        have hs : ((∑ s ∈ refl W, fnH W α B (gB s) * grpH W α B s : smallCherednik W α B) : Amb W) =
            ∑ s ∈ refl W, fn W (g s) * grp W s := by
          rw [← Subring.subtype_apply, map_sum]
          exact Finset.sum_congr rfl fun s hs => by rw [← hgB s hs]; rfl
        have hc' : (c' : Amb W) = cc W := by
          show ((parH W α B Polynomial.X : smallCherednik W α B) : Amb W) = _
          rw [parH_X]
        show x * fn W f = fn W f * x + (hbar W * fn W g0 + (c' : Amb W) *
          ((∑ s ∈ refl W, fnH W α B (gB s) * grpH W α B s : smallCherednik W α B) : Amb W))
        rw [hs, hc', e]
      rw [← mul_assoc, main, add_mul, add_mul]
      refine AddSubgroup.add_mem _ ?_ (AddSubgroup.add_mem _ ?_ ?_)
      · have : fnH W α B f * D * (parH W α B p * grpH W α B w) =
            fnH W α B f * (parH W α B p * grpH W α B w) * D' := by
          rw [mul_assoc, ← mul_assoc D, hDp, mul_assoc (parH W α B p), hw]
          simp only [mul_assoc]
        rw [this]
        exact ⟨0, by rw [map_zero, proj_mul_J _ hD']⟩
      · exact ⟨0, by rw [map_zero, mul_assoc, proj_hbar]⟩
      · rw [Finset.mul_sum, Finset.sum_mul]
        refine AddSubgroup.sum_mem _ fun s _ => ?_
        have : c' * (fnH W α B (gB s) * grpH W α B s) * (parH W α B p * grpH W α B w) =
            fnH W α B (gB s) * (parH W α B (Polynomial.X * p) * grpH W α B (s * w)) := by
          rw [map_mul, map_mul, ← mul_assoc c', parH_comm _ _ w]
          simp only [mul_assoc]
          rw [← mul_assoc (grpH W α B s), ← parH_grp, mul_assoc (parH W α B p)]
        rw [this]
        exact good_basic _ _ _
    · exact ⟨0, (map_zero _).trans (proj_hbar _).symm⟩
    · have e : (⟨cc W, Subring.subset_closure hx'⟩ : smallCherednik W α B) =
          parH W α B Polynomial.X := parH_X.symm
      rw [e, ← mul_assoc, parH_comm _ _ w, mul_assoc, ← mul_assoc (parH W α B _), ← map_mul]
      exact good_basic _ _ _

lemma rho_surj (hα : IsRootChoice W α) (hB : IsStable W B) : Function.Surjective (rho W α B) := by
  intro z
  obtain ⟨z', rfl⟩ := Submodule.mkQ_surjective _ z
  obtain ⟨x, rfl⟩ := specialize_surj z'
  have h1 : (1 : smallCherednik W α B) ∈ Good W α B := by
    have := good_basic (W := W) (α := α) (B := B) 1 1 1
    rwa [map_one, map_one, map_one, one_mul, one_mul] at this
  have h2 := good_mul hα hB x.2 1 h1
  rw [mul_one] at h2
  exact h2

lemma rho_smul (f : B) (x : B ⊗[ℂ] MonoidAlgebra (Polynomial ℂ) W) :
    rho W α B (f • x) = specialize W α B (fnH W α B f) • rho W α B x := by
  rw [← proj_incl, ← proj_incl, ← proj_mul]
  congr 1
  induction x using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, mul_zero]
  | add x y hx hy => rw [smul_add, map_add, map_add, mul_add, hx, hy]
  | tmul g a =>
    rw [TensorProduct.smul_tmul', incl_tmul, incl_tmul, smul_eq_mul, map_mul, mul_assoc]

end Quot

/-- Conjecture 3.2 holds for every finite complex reflection group. -/
theorem solution : statement := by
  intro n W _ _ α hα B _ hB
  exact ⟨rho_smul, rho_inj hα, rho_surj hα hB⟩

end

end Problems.A2610_20146_01
