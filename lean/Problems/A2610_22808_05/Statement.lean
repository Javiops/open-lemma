import Mathlib

namespace Problems.A2610_22808_05

/-- `mG`: the disjoint union of `m` copies of `G`. -/
def copies {V : Type*} (m : ℕ) (G : SimpleGraph V) : SimpleGraph (Fin m × V) where
  Adj p q := p.1 = q.1 ∧ G.Adj p.2 q.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.2⟩

open Classical in
/-- An edge labelling of a graph `H` with `q` edges is a bijection `f` from the edges to
`{1, ..., q}`; it is represented by a bijection to `Fin q`, the label of `e` being `f e + 1`.
`vertexSum f v` is the sum of the labels of the edges incident to `v`. -/
noncomputable def vertexSum {V : Type*} [Fintype V] {H : SimpleGraph V}
    (f : H.edgeSet ≃ Fin (Nat.card H.edgeSet)) (v : V) : ℕ :=
  ∑ e : H.edgeSet, if v ∈ (e : Sym2 V) then (f e : ℕ) + 1 else 0

/-- A labelling is local antimagic if adjacent vertices have different sums. -/
def IsLocalAntimagic {V : Type*} [Fintype V] {H : SimpleGraph V}
    (f : H.edgeSet ≃ Fin (Nat.card H.edgeSet)) : Prop :=
  ∀ u v, H.Adj u v → vertexSum f u ≠ vertexSum f v

/-- The local antimagic chromatic number: the least number of distinct vertex sums over all
local antimagic labellings. -/
noncomputable def chiLa {V : Type*} [Fintype V] (H : SimpleGraph V) : ℕ :=
  sInf {c | ∃ f : H.edgeSet ≃ Fin (Nat.card H.edgeSet),
    IsLocalAntimagic f ∧ (Set.range (vertexSum f)).ncard = c}

/-- Conjecture 4.1 of G.C. Lau and W.C. Shiu, arXiv:2610.22808 (its existence assertion):
"For connected graphs `G` of order `n ≥ 3` without pendant vertices, there exist graphs `mG`
such that `χ_la(mG) = mn - k` for each `m ≥ 2` and `0 ≤ k ≤ mn - 2`."
The order `n` and the graph `G` may depend on `m` and `k`; this is the weakest reading of the
quantifiers. The second sentence, "Moreover, characterize all such graphs `G`", is a request and
not an assertion. -/
def statement : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ k : ℕ, ∃ n : ℕ, 3 ≤ n ∧ k ≤ m * n - 2 ∧
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ (∀ v, (G.neighborSet v).ncard ≠ 1) ∧
      chiLa (copies m G) = m * n - k

end Problems.A2610_22808_05
