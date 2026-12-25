import Mathlib

namespace Problems.A2610_35502_11

open MeasureTheory Set Metric Filter Topology

open scoped ENNReal NNReal RealInnerProductSpace

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Pure `1`-unrectifiability of `E ⊆ ℝ³`: `E` meets every (rotated) graph of a Lipschitz function
over a line in a set of zero `ℋ¹`-measure. The graph over the line spanned by the unit vector `e`
is `{t e + F t : t ∈ ℝ}`, where `F` is Lipschitz with values in the plane orthogonal to `e`. -/
def PurelyUnrectifiable (E : Set E3) : Prop :=
  ∀ (e : E3), ‖e‖ = 1 → ∀ (F : ℝ → E3) (K : ℝ≥0), LipschitzWith K F → (∀ t, ⟪e, F t⟫ = 0) →
    μH[1] (E ∩ range fun t : ℝ => t • e + F t) = 0

/-- The curve `γ(θ) = (cos 2πθ, sin 2πθ, 1)/√2` on the unit sphere of `ℝ³`. -/
noncomputable def γ (θ : ℝ) : E3 :=
  (1 / √2) • !₂[Real.cos (2 * Real.pi * θ), Real.sin (2 * Real.pi * θ), 1]

/-- The projection `ρ_θ(x) = x · γ(θ)`. -/
noncomputable def ρ (θ : ℝ) (x : E3) : ℝ := ⟪x, γ θ⟫

/-- Restricted Besicovitch–Federer projection problem (survey on Favard length and rectifiability,
arXiv:2610.35502, Problem 5.6, answered in the affirmative): if `E ⊆ ℝ³` is a compact purely
`1`-unrectifiable set with `0 < ℋ¹(E) < ∞`, then `ℋ¹(ρ_θ(E)) = 0` for `ℋ¹`-a.e. `θ ∈ [0,1)`. -/
def statement : Prop :=
  ∀ E : Set E3, IsCompact E → PurelyUnrectifiable E → 0 < μH[1] E → μH[1] E < ∞ →
    ∀ᵐ θ ∂((μH[1] : Measure ℝ).restrict (Ico 0 1)), μH[1] (ρ θ '' E) = 0

end Problems.A2610_35502_11
