import Mathlib

open Set Metric Topology Filter

open scoped RealInnerProductSpace

namespace Problems.A2611_21947_09

/-- Euclidean `n`-space. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A convex body of `E n`: a compact convex set with nonempty interior. -/
structure Body (n : ℕ) where
  /-- the underlying set of points -/
  carrier : Set (E n)
  convex : Convex ℝ carrier
  isCompact : IsCompact carrier
  interior_nonempty : (interior carrier).Nonempty

/-- The Banach-Mazur distance (Definition 1 of the source):
`d_BM(C, D) = inf {l : D ⊆ a(C) ⊆ h_l(D)}`, where `a` runs over the (invertible) affine
transformations of `E n` and `h_l` over the homotheties with an arbitrary centre `c` and ratio
`l > 0`.  The value is taken in `[0, ∞]`, so that no junk values can occur. -/
noncomputable def dBM {n : ℕ} (C D : Body n) : ENNReal :=
  ⨅ (a : E n ≃ᵃ[ℝ] E n) (c : E n) (l : ℝ) (_ : 0 < l)
    (_ : D.carrier ⊆ a '' C.carrier ∧
      a '' C.carrier ⊆ (AffineMap.homothety c l : E n →ᵃ[ℝ] E n) '' D.carrier),
    ENNReal.ofReal l

/-- The radius of the class of all convex bodies of `E n` for the Banach-Mazur distance:
the infimum over all centres `K` of the supremum over all `L` of `d_BM(K, L)`.  (The distance is
invariant under affine equivalence, so using bodies instead of their affine classes changes
nothing.) -/
noncomputable def radius (n : ℕ) : ENNReal := ⨅ K : Body n, ⨆ L : Body n, dBM K L

/-- M. Lassak and S. J. Szarek, "Banach-Mazur distance and related methods of comparing convex
bodies", arXiv:2611.21947, Problem 9 (i), first question, answered affirmatively: for every
`n ≥ 3` the radius of the class of `n`-dimensional convex bodies is strictly smaller than `n`. -/
def statement : Prop := ∀ n : ℕ, 3 ≤ n → radius n < (n : ENNReal)

end Problems.A2611_21947_09
