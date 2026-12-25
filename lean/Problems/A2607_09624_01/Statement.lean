import Mathlib

namespace Problems.A2607_09624_01

open SimpleGraph

/-- A (simple) graph is planar if it can be drawn in the plane: there are distinct points `p v`
for the vertices, and for every edge `e = uv` a set `A e` which is a simple arc (the range of an
injective path) from `p u` to `p v`, such that an arc contains no vertex points other than its two
ends, and two different arcs meet only in points of common end vertices. -/
def IsPlanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (p : V → ℝ × ℝ) (A : Sym2 V → Set (ℝ × ℝ)),
    Function.Injective p ∧
    (∀ u v, G.Adj u v → ∃ γ : Path (p u) (p v), Function.Injective γ ∧ A s(u, v) = Set.range γ) ∧
    (∀ e ∈ G.edgeSet, ∀ v, p v ∈ A e → v ∈ e) ∧
    (∀ e ∈ G.edgeSet, ∀ e' ∈ G.edgeSet, e ≠ e' →
      ∀ P ∈ A e ∩ A e', ∃ v, v ∈ e ∧ v ∈ e' ∧ P = p v)

/-- The number of induced copies of `H` in `G`: the number of vertex sets `S` such that the
subgraph of `G` induced by `S` is isomorphic to `H`. -/
noncomputable def numInduced {V W : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : ℕ :=
  Nat.card {S : Set V // Nonempty (G.induce S ≃g H)}

/-- `h k n` is the maximum of `x₁ x₂ ⋯ x_k` over positive integers `x_i` with
`x₁ + ⋯ + x_k = n - k - 1`. -/
noncomputable def h (k n : ℕ) : ℕ :=
  sSup {P | ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ (∑ i, x i) + k + 1 = n ∧ P = ∏ i, x i}

/-- "The maximum number of induced copies of `C_{2k+1}` in a planar graph on `n` vertices is
`h_k(n)`", for given `k` and `n`. -/
def MaxInducedOddCycles (k n : ℕ) : Prop :=
  IsGreatest {c | ∃ G : SimpleGraph (Fin n), IsPlanar G ∧ c = numInduced (cycleGraph (2 * k + 1)) G}
    (h k n)

/-- Conjecture 2 of arXiv:2607.09624 (the odd case of Conjecture 3 of arXiv:2108.00526): for
`k ≥ 3`, the maximum number of induced copies of `C_{2k+1}` in a planar graph on `n` vertices is
`h_k(n)`. We take the weakest reading, in which this is only claimed for all `n` that are
sufficiently large in terms of `k`; so its negation also refutes the reading "for all `n`"
(see `not_all_n`). The second sentence of the conjecture only names a graph attaining the value. -/
def statement : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → MaxInducedOddCycles k n

end Problems.A2607_09624_01
