import Mathlib

namespace Problems.A2610_27229_01

open Filter Topology unitInterval

/-- The set `ω_G(z)`: the accumulation (cluster) points of the sequence `n ↦ G^n(z)`. -/
def omegaSet {X : Type*} [TopologicalSpace X] (G : X → X) (z : X) : Set X :=
  {w | MapClusterPt w atTop (fun n : ℕ => G^[n] z)}

/-- The Cournot map `F(x,y) = (f₂(y), f₁(x))` with reaction functions `f₁, f₂ : I → I`,
where `I = [0,1]`. -/
def cournot (f₁ f₂ : I → I) (z : I × I) : I × I := (f₂ z.2, f₁ z.1)

/-- Conjecture 1.2 of arXiv:2610.27229 (Linero Bas and Muñoz Guillermo, Mathematics 9 (2021) 452,
section 6): for every Cournot map `F` and every `z ∈ I²`, the set `ω_F(z)` is connected if and only
if (C1) its two coordinate projections are connected and
(C2) `ω_{F²}(z) ∩ ω_{F²}(F(z)) ≠ ∅`. -/
def statement : Prop :=
  ∀ f₁ f₂ : I → I, Continuous f₁ → Continuous f₂ → ∀ z : I × I,
    (IsConnected (omegaSet (cournot f₁ f₂) z) ↔
      ((IsConnected (Prod.fst '' omegaSet (cournot f₁ f₂) z) ∧
        IsConnected (Prod.snd '' omegaSet (cournot f₁ f₂) z)) ∧
       (omegaSet ((cournot f₁ f₂)^[2]) z ∩
        omegaSet ((cournot f₁ f₂)^[2]) (cournot f₁ f₂ z)).Nonempty))

end Problems.A2610_27229_01
