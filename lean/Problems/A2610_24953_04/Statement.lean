import Mathlib

open Real Set intervalIntegral

namespace Problems.A2610_24953_04

/-- The centred average `A_r f(x) = (1/2r) ∫_{x-r}^{x+r} f` for `r ≠ 0`, and `A_0 f(x) = f(x)`. -/
noncomputable def avg (f : ℝ → ℝ) (x r : ℝ) : ℝ :=
  if r = 0 then f x else (1 / (2 * r)) * ∫ t in (x - r)..(x + r), f t

/-- The frequency function `r_f(x) = inf {r ≥ 0 : A_r f(x) = sup_{s ≥ 0} A_s f(x)}`. -/
noncomputable def freq (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ avg f x r = ⨆ s : Set.Ici (0 : ℝ), avg f x s}

variable {f : ℝ → ℝ}

open scoped NNReal

/-- The rigidity question for the joint range of the frequency functions
(Steinerberger, arXiv:1410.0588, remark after Theorem 2; Garzón–Madrid, arXiv:2610.24953,
Hölder-class question), in its weakest form: for at least one Hölder exponent `0 < α ≤ 1`, every
periodic `f : ℝ → ℝ` of class `C^α` for which `R(f) ∪ R(-f)` (the set of all values of `r_f` and
`r_{-f}`) is finite is a single frequency `f(x) = a + b sin (c x + d)`.
Its negation says that rigidity fails for every exponent `α ∈ (0, 1]`. -/
def statement : Prop :=
  ∃ α : ℝ≥0, 0 < α ∧ α ≤ 1 ∧ ∀ f : ℝ → ℝ,
    (∃ C : ℝ≥0, HolderWith C α f) →
    (∃ P : ℝ, 0 < P ∧ Function.Periodic f P) →
    (Set.range (freq f) ∪ Set.range (freq (fun x => - f x))).Finite →
    ∃ a b c d : ℝ, ∀ x, f x = a + b * sin (c * x + d)

end Problems.A2610_24953_04
