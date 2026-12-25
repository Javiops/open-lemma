import Mathlib

/-!
# A counterexample in type `E₈` to `br(A) ⊆ cl(A)`

We formalize Conjecture 4.1 of arXiv:2609.25395 (for every set `A` of reflections of a Coxeter
system the Bruhat preclosure of `A` is contained in the 2-closure of `A`) and refute it
in the finite Coxeter group of type `E₈`: a set `A` of 15 reflections, whose
roots form a 2-closed set, has the reflection in the highest root in its Bruhat preclosure.
-/

namespace Problems.A2609_25395_02

open Real

section Definitions

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The symmetric bilinear form of the geometric representation on the real vector space
`B →₀ ℝ` with basis the simple roots: `(α_i, α_j) = -cos (π / m_ij)`, and `-1` if `m_ij = ∞`
(which Mathlib encodes as `m_ij = 0`). -/
noncomputable def form (M : CoxeterMatrix B) (x y : B →₀ ℝ) : ℝ :=
  x.sum fun i a => y.sum fun j b =>
    a * b * (if M i j = 0 then -1 else -Real.cos (π / (M i j : ℝ)))

/-- `ρ` is the geometric representation of the Coxeter system: the simple reflection `s_i` acts by
`v ↦ v - 2 (α_i, v) α_i`. (There is exactly one such `ρ`.) -/
def IsGeometricRep (cs : CoxeterSystem M W) (ρ : W →* Module.End ℝ (B →₀ ℝ)) : Prop :=
  ∀ (i : B) (v : B →₀ ℝ), ρ (cs.simple i) v =
    v - (2 * form M (Finsupp.single i 1) v) • Finsupp.single i 1

/-- The positive roots: the vectors `w α_i` with nonnegative coordinates in the simple roots. -/
def posRoots (ρ : W →* Module.End ℝ (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  {α | (∃ (w : W) (i : B), α = ρ w (Finsupp.single i 1)) ∧ ∀ j, 0 ≤ α j}

/-- `t` is the reflection `s_α` in the root `α`: `α = w α_i` and `t = w s_i w⁻¹` for some
`w` and `i`. -/
def IsReflectionIn (cs : CoxeterSystem M W) (ρ : W →* Module.End ℝ (B →₀ ℝ)) (t : W)
    (α : B →₀ ℝ) : Prop :=
  ∃ (w : W) (i : B), α = ρ w (Finsupp.single i 1) ∧ t = w * cs.simple i * w⁻¹

/-- A set `A` of positive roots is 2-closed if `α, β ∈ A`, `a, b ≥ 0` and
`a α + b β ∈ Φ⁺` imply `a α + b β ∈ A`. -/
def TwoClosed (ρ : W →* Module.End ℝ (B →₀ ℝ)) (A : Set (B →₀ ℝ)) : Prop :=
  ∀ α ∈ A, ∀ β ∈ A, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    a • α + b • β ∈ posRoots ρ → a • α + b • β ∈ A

/-- The 2-closure of a set of positive roots: the intersection of all 2-closed subsets of `Φ⁺`
containing it. -/
def twoClosure (ρ : W →* Module.End ℝ (B →₀ ℝ)) (A : Set (B →₀ ℝ)) : Set (B →₀ ℝ) :=
  ⋂₀ {C | A ⊆ C ∧ C ⊆ posRoots ρ ∧ TwoClosed ρ C}

/-- The 2-closure transported to sets of reflections by the bijection `α ↦ s_α` from the
positive roots to the reflections. -/
def reflTwoClosure (cs : CoxeterSystem M W) (ρ : W →* Module.End ℝ (B →₀ ℝ)) (A : Set W) :
    Set W :=
  {t | ∃ α ∈ twoClosure ρ {β | β ∈ posRoots ρ ∧ ∃ u ∈ A, IsReflectionIn cs ρ u β},
    IsReflectionIn cs ρ t α}

/-- The Bruhat preclosure of a set `A` of reflections: the reflections `t = t_1 t_2 ⋯ t_m` with all
`t_r ∈ A` and `ℓ (t_1 ⋯ t_r) < ℓ (t_1 ⋯ t_r t_{r+1})` for `0 ≤ r ≤ m - 1`. -/
def bruhatPreclosure (cs : CoxeterSystem M W) (A : Set W) : Set W :=
  {t | cs.IsReflection t ∧ ∃ l : List W, (∀ u ∈ l, u ∈ A) ∧ t = l.prod ∧
    ∀ r < l.length, cs.length (l.take r).prod < cs.length (l.take (r + 1)).prod}

/-- The assertion of Conjecture 4.1 for one Coxeter system. -/
def HoldsFor (cs : CoxeterSystem M W) : Prop :=
  ∀ ρ : W →* Module.End ℝ (B →₀ ℝ), IsGeometricRep cs ρ →
    ∀ A : Set W, (∀ t ∈ A, cs.IsReflection t) → bruhatPreclosure cs A ⊆ reflTwoClosure cs ρ A

end Definitions

/-- Conjecture 4.1 of arXiv:2609.25395 ("On inversion sets of joins in weak Bruhat order"):
for every Coxeter system `(W, S)` and every set `A` of reflections of `W`, the Bruhat preclosure
of `A` is contained in the 2-closure of `A`. -/
def statement : Prop :=
  ∀ (B W : Type) [Group W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W), HoldsFor cs

end Problems.A2609_25395_02
