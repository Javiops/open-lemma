import Mathlib

open Filter Asymptotics Finset Topology

namespace Problems.A2609_09366_03

/-- Partial sums `A(n) = ∑_{k=1}^n a_k`. -/
def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, a k

/-- `a` solves the defining equation `∑_{k=1}^n a_k G(n,k) = r(n)` for every `n ≥ 1`. -/
def SolvesDefiningEq (G : ℕ → ℕ → ℝ) (r : ℕ → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Icc 1 n, a k * G n k = r n

/-- The power forcing `r(n) = n^{-β}`. -/
noncomputable def powForcing (β : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-β)

/-- `β` is transparent for `G`: `A(n) = Ξ n^{-β} + o(n^{-β})` for a constant `Ξ`. -/
def Transparent (G : ℕ → ℕ → ℝ) (β : ℝ) : Prop :=
  ∃ Ξ : ℝ, ∀ a : ℕ → ℝ, SolvesDefiningEq G (powForcing β) a →
    (fun n : ℕ => partialSum a n - Ξ * (n : ℝ) ^ (-β)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ (-β))

/-- The transparency threshold `τ(G) = sup {a ∈ ℝ : every β < a is transparent}`,
in `EReal` (so `-∞` when the set is empty, `+∞` when it is unbounded). -/
noncomputable def transparencyThreshold (G : ℕ → ℕ → ℝ) : EReal :=
  sSup ((fun x : ℝ => (x : EReal)) '' {x : ℝ | ∀ β : ℝ, β < x → Transparent G β})

/-- `G` is a regular arithmetic function (RAF): `τ(G)` is finite and for every `β ≥ τ(G)` and
every `ε > 0`, `A(n) = O(n^{-τ(G)+ε})`. Its regularity index is then `α(G) = τ(G)`. -/
def IsRAF (G : ℕ → ℕ → ℝ) : Prop :=
  ∃ t : ℝ, transparencyThreshold G = (t : EReal) ∧
    ∀ β : ℝ, t ≤ β → ∀ ε : ℝ, 0 < ε → ∀ a : ℕ → ℝ, SolvesDefiningEq G (powForcing β) a →
      (partialSum a) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-t + ε))

/-- The arithmetic Mellin transform of `G` (Definition 6.1),
`G*(z) = lim_n (-z/n) ∑_{k=1}^n G(n,k) (k/n)^{-z-1}`, exists and equals the constant `c`
for every `z` with `Re z < 0`. -/
def HasConstantTransform (G : ℕ → ℕ → ℝ) (c : ℂ) : Prop :=
  ∀ z : ℂ, z.re < 0 → Tendsto (fun n : ℕ => -z / (n : ℂ) *
    ∑ k ∈ Icc 1 n, (G n k : ℂ) * ((k : ℂ) / (n : ℂ)) ^ (-z - 1)) atTop (𝓝 c)

/-- Conjecture 7.12 (homogeneity principle) of arXiv:2609.09366 (B. Cloitre, Regular Arithmetic
Functions, Vol. I): let `G` be a RAF (real triangular kernel, `G(n,n) ≠ 0`) with constant
transform `G* ≡ c ≠ 0`. Let `a₁ = 1` and `∑_{k=1}^n a_k G(n,k) = 0` for `n ≥ 2`. If the
homogeneous partial sums satisfy `A₀(n) ~ C₀ n^{-γ}` with `γ > 0`, `C₀ ≠ 0`, then `α(G) = γ`. -/
def statement : Prop :=
  ∀ G : ℕ → ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → G n n ≠ 0) → IsRAF G →
    (∃ c : ℂ, c ≠ 0 ∧ HasConstantTransform G c) →
    ∀ γ C₀ : ℝ, 0 < γ → C₀ ≠ 0 →
    ∀ a₀ : ℕ → ℝ, a₀ 1 = 1 → (∀ n : ℕ, 2 ≤ n → ∑ k ∈ Icc 1 n, a₀ k * G n k = 0) →
    (partialSum a₀) ~[atTop] (fun n : ℕ => C₀ * (n : ℝ) ^ (-γ)) →
    transparencyThreshold G = (γ : EReal)

end Problems.A2609_09366_03
