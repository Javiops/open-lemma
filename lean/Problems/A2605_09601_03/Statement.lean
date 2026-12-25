import Mathlib

namespace Problems.A2605_09601_03

open Relation

variable {α : Type}

/-- `x` is covered by `y` in the partial order `P` (written `x ≺ y` in the paper). -/
def Cov (P : PartialOrder α) (x y : α) : Prop := @CovBy α P.toLT x y

/-- Definition 3.1: `(A, B)` is a flip pair of `P`: `A` and `B` partition the poset and
no `x ∈ A`, `y ∈ B` satisfy `x ≥ y`. -/
def IsFlipPair (P : PartialOrder α) (A B : Set α) : Prop :=
  A ∪ B = Set.univ ∧ A ∩ B = ∅ ∧ ∀ x ∈ A, ∀ y ∈ B, ¬ P.le y x

/-- Definition 3.2: the relation `x ≺_{L'} y`: the covers of `P` inside `A` and inside `B`,
and the covers between `A` and `B` reversed. -/
def FlipCov (P : PartialOrder α) (A B : Set α) (x y : α) : Prop :=
  (x ∈ A ∧ y ∈ A ∧ Cov P x y) ∨ (x ∈ B ∧ y ∈ B ∧ Cov P x y) ∨ (x ∈ B ∧ y ∈ A ∧ Cov P y x)

/-- Inside `A` the flipped relation agrees with the old one, and one cannot leave `A`. -/
lemma flip_of_mem_A {P : PartialOrder α} {A B : Set α} (h : IsFlipPair P A B) {x y : α}
    (hxy : ReflTransGen (FlipCov P A B) x y) (hx : x ∈ A) : y ∈ A ∧ P.le x y := by
  have hd : ∀ t, t ∈ A → t ∈ B → False := fun t h1 h2 => by
    have : t ∈ A ∩ B := ⟨h1, h2⟩
    rw [h.2.1] at this; exact this
  induction hxy with
  | refl => exact ⟨hx, P.le_refl x⟩
  | tail _ hs ih =>
    rcases hs with ⟨_, h2, h3⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
    · exact ⟨h2, P.le_trans _ _ _ ih.2 (@CovBy.le α P.toPreorder _ _ h3)⟩
    · exact (hd _ ih.1 h1).elim
    · exact (hd _ ih.1 h1).elim

/-- Inside `B` the flipped relation agrees with the old one, and one cannot enter `B`. -/
lemma flip_of_mem_B {P : PartialOrder α} {A B : Set α} (h : IsFlipPair P A B) {x y : α}
    (hxy : ReflTransGen (FlipCov P A B) x y) (hy : y ∈ B) : x ∈ B ∧ P.le x y := by
  have hd : ∀ t, t ∈ A → t ∈ B → False := fun t h1 h2 => by
    have : t ∈ A ∩ B := ⟨h1, h2⟩
    rw [h.2.1] at this; exact this
  induction hxy using ReflTransGen.head_induction_on with
  | refl => exact ⟨hy, P.le_refl y⟩
  | head hs _ ih =>
    rcases hs with ⟨_, h1, _⟩ | ⟨h2, _, h3⟩ | ⟨_, h1, _⟩
    · exact (hd _ h1 ih.1).elim
    · exact ⟨h2, P.le_trans _ _ _ (@CovBy.le α P.toPreorder _ _ h3) ih.2⟩
    · exact (hd _ h1 ih.1).elim

/-- Definition 3.2: the flip `μ_(A,B)(P)` of the partial order `P` by the flip pair `(A, B)`:
`x ≤ y` iff there is a chain `x = x₀ ≺_{L'} x₁ ≺_{L'} ⋯ ≺_{L'} xₙ = y`. -/
@[instance_reducible] def flip (P : PartialOrder α) (A B : Set α) (h : IsFlipPair P A B) : PartialOrder α where
  le := ReflTransGen (FlipCov P A B)
  lt x y := ReflTransGen (FlipCov P A B) x y ∧ ¬ ReflTransGen (FlipCov P A B) y x
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl _ := ReflTransGen.refl
  le_trans _ _ _ := ReflTransGen.trans
  le_antisymm x y hxy hyx := by
    have hx : x ∈ A ∪ B := by rw [h.1]; trivial
    rcases hx with hx | hx
    · have h1 := flip_of_mem_A h hxy hx
      exact P.le_antisymm _ _ h1.2 (flip_of_mem_A h hyx h1.1).2
    · have h1 := flip_of_mem_B h hyx hx
      exact P.le_antisymm _ _ (flip_of_mem_B h hxy h1.1).2 h1.2

/-- The partial order `P` is a lattice: every two elements have a join and a meet. -/
def IsLat (P : PartialOrder α) : Prop :=
  ∀ x y : α, (∃ s, @IsLUB α P.toLE {x, y} s) ∧ (∃ i, @IsGLB α P.toLE {x, y} i)

/-- `a` is an atom of `P`: it covers the least element. -/
def IsAtomOf (P : PartialOrder α) (a : α) : Prop := ∃ z, (∀ x, P.le z x) ∧ Cov P z a

/-- `a'` is a coatom of `P`: it is covered by the greatest element. -/
def IsCoatomOf (P : PartialOrder α) (a' : α) : Prop := ∃ t, (∀ x, P.le x t) ∧ Cov P a' t

/-- Definition 3.16: `(a, a')` is an AC-correspondence: `a` is an atom, `a'` is a coatom, and the
poset is the disjoint union of `{x | x ≤ a'}` and `{x | a ≤ x}`. -/
def ACCorr (P : PartialOrder α) (a a' : α) : Prop :=
  IsAtomOf P a ∧ IsCoatomOf P a' ∧
    {x | P.le x a'} ∪ {x | P.le a x} = Set.univ ∧ {x | P.le x a'} ∩ {x | P.le a x} = ∅

/-- Lemma 3.17: an AC-correspondence gives a flip pair. -/
lemma ACCorr.flipPair {P : PartialOrder α} {a a' : α} (h : ACCorr P a a') :
    IsFlipPair P {x | P.le x a'} {x | P.le a x} := by
  refine ⟨h.2.2.1, h.2.2.2, fun x hx y hy hyx => ?_⟩
  have : x ∈ {x | P.le x a'} ∩ {x | P.le a x} := ⟨hx, P.le_trans _ _ _ hy hyx⟩
  rw [h.2.2.2] at this; exact this

/-- Definition 5.1: `P` is a locally mutable lattice: every atom `a` has a coatom `a'` and every
coatom `a'` has an atom `a` such that `(a, a')` is an AC-correspondence, and the flip of every
AC-correspondence is a mutation, that is, gives a lattice again. -/
def LocallyMutable (P : PartialOrder α) : Prop :=
  IsLat P ∧ (∀ a, IsAtomOf P a → ∃ a', ACCorr P a a') ∧
    (∀ a', IsCoatomOf P a' → ∃ a, ACCorr P a a') ∧
    ∀ (a a' : α) (h : ACCorr P a a'), IsLat (flip P _ _ h.flipPair)

/-- Definition 3.11 (1): `Q` is obtained from `P` by a mutation: a flip of a lattice (by some
flip pair) whose result is a lattice. -/
def IsMutation (P Q : PartialOrder α) : Prop :=
  IsLat P ∧ IsLat Q ∧ ∃ (A B : Set α) (h : IsFlipPair P A B), Q = flip P A B h

/-- Definition 5.2: the lattice `P` is mutable: every lattice obtained from `P` by a finite
sequence of mutations is locally mutable. -/
def Mutable (P : PartialOrder α) : Prop :=
  IsLat P ∧ ∀ Q, ReflTransGen IsMutation P Q → LocallyMutable Q

open Classical in
/-- Conjecture 5.10 of K. Nagano, "Flip of lattices", arXiv:2605.09601: if `P` is a (finite)
mutable lattice, then the underlying undirected graph of its Hasse quiver is `N`-regular for some
constant `N`, i.e. all its vertices have the same degree `N`. (`SimpleGraph.hasse` is Mathlib's
undirected Hasse graph: `x` and `y` are adjacent iff one of them covers the other.) -/
def statement : Prop :=
  ∀ (α : Type) [Fintype α] (P : PartialOrder α), Mutable P →
    ∃ N : ℕ, (@SimpleGraph.hasse α P.toPreorder).IsRegularOfDegree N

end Problems.A2605_09601_03
