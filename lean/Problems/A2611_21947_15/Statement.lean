import Mathlib

namespace Problems.A2611_21947_15

/-- Euclidean `n`-space. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A convex body of `E n`: a compact convex set with nonempty interior. -/
def IsBody {n : ℕ} (K : Set (E n)) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- `z` is a center of symmetry of `M`: the reflection of any point of `M` in `z` is in `M`. -/
def IsCenter {n : ℕ} (z : E n) (M : Set (E n)) : Prop :=
  ∀ x ∈ M, (2 : ℝ) • z - x ∈ M

/-- `M` is centrally symmetric. -/
def CentrallySymmetric {n : ℕ} (M : Set (E n)) : Prop := ∃ z, IsCenter z M

/-- The ratio `lam > 0` is admissible for `C` and `M`: there is an affine transformation `a` with
`M ⊆ a(C) ⊆ h(M)`, where `h` is the homothety with ratio `lam` and center the center of `M`. -/
def Admissible {n : ℕ} (C M : Set (E n)) (lam : ℝ) : Prop :=
  0 < lam ∧ ∃ a : E n ≃ᵃ[ℝ] E n, ∃ z : E n, IsCenter z M ∧
    M ⊆ a '' C ∧ a '' C ⊆ AffineMap.homothety z lam '' M

/-- The centered Banach-Mazur distance: the infimum of the admissible ratios. -/
noncomputable def ctrDist {n : ℕ} (C M : Set (E n)) : ENNReal :=
  sInf {d | ∃ lam : ℝ, Admissible C M lam ∧ d = ENNReal.ofReal lam}

/-- The capability `ξ_M`: the supremum of `ctrDist C M` over all convex bodies `C`. -/
noncomputable def capability {n : ℕ} (M : Set (E n)) : ENNReal :=
  sSup {d | ∃ C : Set (E n), IsBody C ∧ d = ctrDist C M}

/-- Lassak's conjecture, Problem 15 of arXiv:2611.21947: `ξ_M = 3` for every centrally symmetric
convex body `M` of Euclidean `3`-space. -/
def statement : Prop :=
  ∀ M : Set (E 3), IsBody M → CentrallySymmetric M → capability M = 3

end Problems.A2611_21947_15
