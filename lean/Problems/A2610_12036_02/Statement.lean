import Mathlib

namespace Problems.A2610_12036_02

open Set

/-- The edge set of the copy of the complete graph with vertex set `S`: all unordered pairs of
distinct vertices of `S`. -/
def cliqueEdges {V : Type*} (S : Finset V) : Set (Sym2 V) :=
  {e | ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ S}

/-- An abstract `d`-rigidity matroid on the complete graph with (finite) vertex set `V`, where
`n = |V| ≥ d ≥ 1`: a matroid whose ground set is the edge set of the complete graph, whose rank is
`d * n - (d + 1).choose 2`, and in which (the edge set of) every copy of `K_{d+2}` is a circuit.
(Since `n ≥ d`, the subtraction of natural numbers is an honest one.) -/
structure IsAbstractRigidityMatroid {V : Type*} [Fintype V] (d : ℕ) (M : Matroid (Sym2 V)) :
    Prop where
  pos : 1 ≤ d
  le_card : d ≤ Fintype.card V
  ground_eq : M.E = (⊤ : SimpleGraph V).edgeSet
  eRank_eq : M.eRank = ((d * Fintype.card V - (d + 1).choose 2 : ℕ) : ℕ∞)
  isCircuit_clique : ∀ S : Finset V, S.card = d + 2 → M.IsCircuit (cliqueEdges S)

/-- A matroid on the edges of the complete graph on `V` is symmetric if, for isomorphic graphs
`G` and `G'` on the vertex set `V`, the edge set of `G` is independent if and only if the edge set
of `G'` is. -/
def IsSymmetricMatroid {V : Type*} (M : Matroid (Sym2 V)) : Prop :=
  ∀ G G' : SimpleGraph V, Nonempty (G ≃g G') → (M.Indep G.edgeSet ↔ M.Indep G'.edgeSet)

/-- Isomorphism of matroids: a bijection between the ground sets which preserves independence in
both directions. -/
def MatroidIsomorphic {α β : Type*} (M : Matroid α) (N : Matroid β) : Prop :=
  ∃ φ : M.E ≃ N.E, ∀ I : Set M.E,
    M.Indep ((↑) '' I) ↔ N.Indep ((↑) '' (φ '' I))

/-- An abstract `d`-rigidity matroid family: a sequence `(M n)_{n ≥ N}` of symmetric abstract
`d`-rigidity matroids, `M n` being a matroid on the edges of the complete graph on `n` vertices,
such that for `n > N` the restriction of `M n` to any copy of `K_{n-1}` is isomorphic to
`M (n-1)`. (The values `M n` with `n < N` are irrelevant. The second condition is written with
`n + 1` in place of `n`.) -/
def IsRigidityFamily (d N : ℕ) (M : ∀ n : ℕ, Matroid (Sym2 (Fin n))) : Prop :=
  (∀ n, N ≤ n → IsAbstractRigidityMatroid d (M n) ∧ IsSymmetricMatroid (M n)) ∧
  ∀ n, N ≤ n → ∀ S : Finset (Fin (n + 1)), S.card = n →
    MatroidIsomorphic ((M (n + 1)).restrict (cliqueEdges S)) (M n)

/-- Conjecture 4.1 of S. Dewar and J. Vermant, "Constructing pathological symmetric abstract
rigidity matroids", arXiv:2610.12036: for each `d ≥ 2`, there are infinitely many positive integers
`n` for which there exists a symmetric abstract `d`-dimensional rigidity matroid on `K_n` that is
not contained in any abstract `d`-rigidity matroid family (that is, it is not a member of any such
family). -/
def statement : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    {n : ℕ | 0 < n ∧ ∃ M : Matroid (Sym2 (Fin n)),
      IsAbstractRigidityMatroid d M ∧ IsSymmetricMatroid M ∧
      ¬ ∃ (N : ℕ) (F : ∀ m : ℕ, Matroid (Sym2 (Fin m))),
        IsRigidityFamily d N F ∧ N ≤ n ∧ F n = M}.Infinite

end Problems.A2610_12036_02
