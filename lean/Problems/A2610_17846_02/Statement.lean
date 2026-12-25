import Mathlib

set_option linter.unusedSectionVars false

namespace Problems.A2610_17846_02

universe u v w w'

/-- The Archimedean property of a Riesz space (Luxemburg--Zaanen): for every `u ≥ 0` the
infimum of the sequence `u, u/2, u/3, ...` is `0`. (Mathlib's class `Archimedean` is a
different notion for spaces that are not totally ordered.) -/
def RieszArchimedean (X : Type u) [Lattice X] [AddCommGroup X] [Module ℝ X] : Prop :=
  ∀ e : X, 0 ≤ e → IsGLB (Set.range fun n : ℕ => (1 / ((n : ℝ) + 1)) • e) 0

/-- `x` and `y` are disjoint: `|x| ∧ |y| = 0`. -/
def Disj {X : Type u} [Lattice X] [AddCommGroup X] (x y : X) : Prop :=
  |x| ⊓ |y| = 0

/-- `T` is orthogonally additive: `T (x + y) = T x + T y` whenever `x ⊥ y`. -/
def OrthogonallyAdditive {X : Type u} {Y : Type v} [Lattice X] [AddCommGroup X]
    [AddCommGroup Y] (T : X → Y) : Prop :=
  ∀ x y : X, Disj x y → T (x + y) = T x + T y

/-- Order convergence of a net `x : ι → X` to `a` (Definition 2.6(ii) of the paper): there is a
net `z : κ → X` (possibly with another index set) with `z ↓ 0` such that for every `β` there
is `α₀` with `|x α - a| ≤ z β` for all `α ≥ α₀`. Nets are indexed by nonempty directed
preordered sets. The index set `κ` is taken in the universe of `X`; this is no restriction, see
`OrderTendsto.of_any_universe`. -/
def OrderTendsto {X : Type u} [Lattice X] [AddCommGroup X] {ι : Type w} [Preorder ι]
    (x : ι → X) (a : X) : Prop :=
  ∃ (κ : Type u) (_ : Preorder κ) (_ : IsDirected κ (· ≤ ·)) (_ : Nonempty κ) (z : κ → X),
    Antitone z ∧ IsGLB (Set.range z) 0 ∧ ∀ β : κ, ∃ α₀ : ι, ∀ α, α₀ ≤ α → |x α - a| ≤ z β

/-- `T` is order continuous: `x_α → a` in order implies `T x_α → T a` in order, for all nets
(index sets in the universe of `X`). -/
def OrderContinuous {X : Type u} {Y : Type v} [Lattice X] [AddCommGroup X]
    [Lattice Y] [AddCommGroup Y] (T : X → Y) : Prop :=
  ∀ (ι : Type u) [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] (x : ι → X) (a : X),
    OrderTendsto x a → OrderTendsto (fun i => T (x i)) (T a)

/-- `T` is order bounded: it maps order bounded sets (sets contained in an order interval) to
order bounded sets. -/
def OrderBounded {X : Type u} {Y : Type v} [Lattice X] [Lattice Y] (T : X → Y) : Prop :=
  ∀ A : Set X, (∃ a b : X, A ⊆ Set.Icc a b) → ∃ c d : Y, T '' A ⊆ Set.Icc c d

/-- Open Problem 3.10 of A. Uyar, "Order Boundedness of Order Continuous Orthogonally Additive
Operators", arXiv:2610.17846, answered in the affirmative: every order continuous orthogonally
additive operator between arbitrary (Archimedean, as throughout the paper) Riesz spaces is order
bounded. -/
def generalStatement : Prop :=
  ∀ (X : Type u) (Y : Type v)
    [Lattice X] [AddCommGroup X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    [Lattice Y] [AddCommGroup Y] [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y],
    RieszArchimedean X → RieszArchimedean Y →
    ∀ T : X → Y, OrthogonallyAdditive T → OrderContinuous T → OrderBounded T

/-- **Open Problem 3.10** of arXiv:2610.17846, answered in the affirmative, for Riesz spaces in
`Type`. `Solution.lean` proves the same for all universes (`solution_general`). -/
def statement : Prop := generalStatement.{0, 0}

end Problems.A2610_17846_02
