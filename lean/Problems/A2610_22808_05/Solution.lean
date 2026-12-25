import Problems.A2610_22808_05.Statement

namespace Problems.A2610_22808_05

/-- Pairs of elements of a finite set `S` of `t` naturals whose shifted sum lies in `S`:
at most `(3t²+1)/4`. -/
lemma pairs_bound (S : Finset ℕ) (A B : ℕ) :
    4 * ((S ×ˢ S).filter (fun p => ∃ c ∈ S, p.1 + p.2 + A = c + B)).card ≤ 3 * S.card ^ 2 + 1 := by
  classical
  obtain ⟨t, ht⟩ : ∃ t, S.card = t := ⟨_, rfl⟩
  let s : Fin t ↪o ℕ := S.orderEmbOfFin ht
  have hsm : ∀ i j : Fin t, i.1 < j.1 → s i < s j := fun i j h => s.strictMono h
  let W : Finset (Fin t × Fin t) :=
    Finset.univ.filter (fun p => ∃ c ∈ S, s p.1 + s p.2 + A = c + B)
  have h1 : ((S ×ˢ S).filter (fun p => ∃ c ∈ S, p.1 + p.2 + A = c + B)).card ≤ W.card := by
    apply Finset.card_le_card_of_surjOn (fun p : Fin t × Fin t => (s p.1, s p.2))
    rintro ⟨a, b⟩ hab
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hab
    obtain ⟨⟨ha, hb⟩, hc⟩ := hab
    have hr : Set.range s = S := S.range_orderEmbOfFin ht
    have ha' : a ∈ Set.range s := by rw [hr]; exact ha
    have hb' : b ∈ Set.range s := by rw [hr]; exact hb
    obtain ⟨i, rfl⟩ := ha'
    obtain ⟨j, rfl⟩ := hb'
    exact ⟨(i, j), by simpa [W] using hc, rfl⟩
  let h := t / 2
  let F : ℕ → Finset (Fin t × Fin t) :=
    fun l => W.filter (fun p => min p.1.1 (t - 1 - p.2.1) = l)
  let R : Finset (Fin t × Fin t) := Finset.univ.filter (fun p => h ≤ p.1.1 ∧ p.2.1 < t - h)
  have hsub : W ⊆ (Finset.range h).biUnion F ∪ R := by
    intro p hp
    by_cases hl : min p.1.1 (t - 1 - p.2.1) < h
    · refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨_, Finset.mem_range.2 hl, ?_⟩)
      simp [F, hp]
    · refine Finset.mem_union_right _ ?_
      have := p.1.2
      have := p.2.2
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  have hF : ∀ l ∈ Finset.range h, (F l).card ≤ t := by
    intro l _
    refine le_of_le_of_eq (b := S.card) ?_ ht
    apply Finset.card_le_card_of_injOn (fun p => s p.1 + s p.2 + A - B)
    · intro p hp
      simp only [F, W, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hp
      obtain ⟨⟨c, hc, e⟩, _⟩ := hp
      have : s p.1 + s p.2 + A - B = c := by omega
      simpa [this] using hc
    · rintro ⟨i, j⟩ hp ⟨i', j'⟩ hq e
      simp only [F, W, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hp hq
      obtain ⟨⟨c, hc, e1⟩, m1⟩ := hp
      obtain ⟨⟨c', hc', e2⟩, m2⟩ := hq
      simp only at e
      have e3 : s i + s j = s i' + s j' := by omega
      have := i.2; have := j.2; have := i'.2; have := j'.2
      rcases lt_trichotomy i.1 i'.1 with a | a | a <;>
      rcases lt_trichotomy j.1 j'.1 with b | b | b
      · have := hsm _ _ a; have := hsm _ _ b; omega
      · have := hsm _ _ a; have hj : j = j' := Fin.ext b
        subst hj; omega
      · omega
      · have := hsm _ _ b; have hj : i = i' := Fin.ext a
        subst hj; omega
      · exact Prod.ext (Fin.ext a) (Fin.ext b)
      · have := hsm _ _ b; have hj : i = i' := Fin.ext a
        subst hj; omega
      · omega
      · have := hsm _ _ a; have hj : j = j' := Fin.ext b
        subst hj; omega
      · have := hsm _ _ a; have := hsm _ _ b; omega
  have hR : R.card ≤ (t - h) * (t - h) := by
    have : R.card ≤ ((Finset.range (t - h)) ×ˢ (Finset.range (t - h))).card := by
      apply Finset.card_le_card_of_injOn (fun p => (p.1.1 - h, p.2.1))
      · intro p hp
        simp only [R, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
        have := p.1.2
        simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]
        omega
      · rintro ⟨i, j⟩ hp ⟨i', j'⟩ hq e
        simp only [R, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
        simp only [Prod.mk.injEq] at e
        exact Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext e.2)
    simpa using this
  have hU : ((Finset.range h).biUnion F).card ≤ h * t := by
    simpa using Finset.card_biUnion_le_card_mul (Finset.range h) F t hF
  have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h3 : W.card ≤ h * t + (t - h) * (t - h) := by omega
  rw [ht]
  have hh : t = 2 * h ∨ t = 2 * h + 1 := by omega
  have h4 : 4 * W.card ≤ 3 * t ^ 2 + 1 := by
    generalize h = k at *
    rcases hh with rfl | rfl
    · have : 2 * k - k = k := by omega
      rw [this] at h3; nlinarith
    · have : 2 * k + 1 - k = k + 1 := by omega
      rw [this] at h3; nlinarith
  omega

section perm

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The permutations that fix every element of `K`. -/
def Fix (K : Finset P) : Finset (Equiv.Perm P) := Finset.univ.filter (fun σ => ∀ p ∈ K, σ p = p)

/-- Averaging over a family of permutations. -/
lemma averaging {ι : Type*} [Fintype ι] (K : Finset P) (τ : ι → Equiv.Perm P)
    (hτ : ∀ i, τ i ∈ Fix K) (Bad : Equiv.Perm P → Prop) [DecidablePred Bad] (b : ℕ)
    (hb : ∀ σ ∈ Fix K, (Finset.univ.filter (fun i => Bad (σ * τ i))).card ≤ b) :
    ((Fix K).filter Bad).card * Fintype.card ι ≤ (Fix K).card * b := by
  have key : ∀ i, ((Fix K).filter (fun σ => Bad (σ * τ i))).card = ((Fix K).filter Bad).card := by
    intro i
    apply Finset.card_bij (fun σ _ => σ * τ i)
    · intro σ hσ
      have := hτ i
      simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and] at hσ this ⊢
      refine ⟨fun p hp => ?_, hσ.2⟩
      rw [Equiv.Perm.mul_apply, this p hp, hσ.1 p hp]
    · intro a _ b _ h; exact mul_right_cancel h
    · intro σ hσ
      have := hτ i
      simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and] at hσ this
      refine ⟨σ * (τ i)⁻¹, ?_, by simp⟩
      simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun p hp => ?_, by simpa using hσ.2⟩
      have h1 : (τ i)⁻¹ p = p := by rw [Equiv.Perm.inv_eq_iff_eq, this p hp]
      rw [Equiv.Perm.mul_apply, h1, hσ.1 p hp]
  calc ((Fix K).filter Bad).card * Fintype.card ι
      = ∑ i : ι, ((Fix K).filter (fun σ => Bad (σ * τ i))).card := by
        simp [key, mul_comm]
    _ = ∑ σ ∈ Fix K, (Finset.univ.filter (fun i => Bad (σ * τ i))).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
    _ ≤ ∑ σ ∈ Fix K, b := Finset.sum_le_sum hb
    _ = _ := by simp

/-- One free position. -/
lemma crude (L : P → ℕ) (hL : Function.Injective L) (K0 K X Y : Finset P) (h0 : K0 ⊆ K)
    (e : P) (he : e ∉ K) (heX : e ∈ X) (hX : X.erase e ⊆ K) (hY : Y ⊆ K) :
    ((Fix K0).filter (fun σ => ∑ p ∈ X, L (σ p) = ∑ p ∈ Y, L (σ p))).card * (Kᶜ).card
      ≤ (Fix K0).card := by
  have := averaging (ι := {x // x ∈ Kᶜ}) K0 (fun i => Equiv.swap e i.1) (by
    intro i
    simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and]
    intro p hp
    apply Equiv.swap_apply_of_ne_of_ne
    · rintro rfl; exact he (h0 hp)
    · rintro rfl; exact (Finset.mem_compl.1 i.2) (h0 hp))
    (fun σ => ∑ p ∈ X, L (σ p) = ∑ p ∈ Y, L (σ p)) 1 (by
    intro σ _
    rw [Finset.card_le_one]
    have hk : ∀ i : {x // x ∈ Kᶜ}, ∀ p ∈ K, Equiv.swap e i.1 p = p := by
      intro i p hp
      apply Equiv.swap_apply_of_ne_of_ne
      · rintro rfl; exact he hp
      · rintro rfl; exact (Finset.mem_compl.1 i.2) hp
    have main : ∀ i : {x // x ∈ Kᶜ},
        ∑ p ∈ X, L ((σ * Equiv.swap e i.1) p) = ∑ p ∈ Y, L ((σ * Equiv.swap e i.1) p) →
        L (σ i.1) + ∑ p ∈ X.erase e, L (σ p) = ∑ p ∈ Y, L (σ p) := by
      intro i hi
      rw [← Finset.add_sum_erase _ _ heX] at hi
      rw [Finset.sum_congr rfl (fun p hp => by
        rw [Equiv.Perm.mul_apply, hk i p (hX hp)] : ∀ p ∈ X.erase e, _ = L (σ p)),
        Finset.sum_congr rfl (fun p hp => by
        rw [Equiv.Perm.mul_apply, hk i p (hY hp)] : ∀ p ∈ Y, _ = L (σ p))] at hi
      simpa using hi
    intro i hi j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have a := main i hi
    have b := main j hj
    exact Subtype.ext (σ.injective (hL (by omega))))
  rw [Fintype.card_coe, mul_one] at this
  exact this

/-- Three free positions, two of them on the same side. -/
lemma triple (L : P → ℕ) (hL : Function.Injective L) (K0 K X Y : Finset P) (h0 : K0 ⊆ K)
    (e1 e2 e3 : P) (h1 : e1 ∉ K) (h2 : e2 ∉ K) (h3 : e3 ∉ K)
    (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h23 : e2 ≠ e3)
    (hX1 : e1 ∈ X) (hX2 : e2 ∈ X) (hY3 : e3 ∈ Y)
    (hX : (X.erase e1).erase e2 ⊆ K) (hY : Y.erase e3 ⊆ K) :
    4 * (((Fix K0).filter (fun σ => ∑ p ∈ X, L (σ p) = ∑ p ∈ Y, L (σ p))).card *
      ((Kᶜ).card.descFactorial 3))
      ≤ (Fix K0).card * (3 * (Kᶜ).card ^ 2 + 1) := by
  classical
  let U := {x // x ∈ Kᶜ}
  let v : Fin 3 ↪ U := ⟨![⟨e1, by simpa⟩, ⟨e2, by simpa⟩, ⟨e3, by simpa⟩], by
    intro i j hij
    have hij' := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp at hij' ⊢ <;> tauto⟩
  have hex : ∀ w : Fin 3 ↪ U, ∃ τ : Equiv.Perm P,
      (∀ p ∈ K, τ p = p) ∧ ∀ i, τ (v i).1 = (w i).1 := by
    intro w
    obtain ⟨g, hg⟩ := (Equiv.Perm.isMultiplyPretransitive U 3).exists_smul_eq v w
    refine ⟨Equiv.Perm.ofSubtype g, fun p hp => ?_, fun i => ?_⟩
    · exact Equiv.Perm.ofSubtype_apply_of_not_mem g (by simpa using hp)
    · rw [Equiv.Perm.ofSubtype_apply_coe, ← hg]; rfl
  choose τ hτ1 hτ2 using hex
  have := averaging K0 τ (by
    intro i
    simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun p hp => hτ1 i p (h0 hp))
    (fun σ => ∑ p ∈ X, L (σ p) = ∑ p ∈ Y, L (σ p)) ((3 * (Kᶜ).card ^ 2 + 1) / 4) (by
    intro σ _
    let S : Finset ℕ := (Kᶜ).image (fun p => L (σ p))
    have hS : S.card = (Kᶜ).card :=
      Finset.card_image_of_injective _ (hL.comp σ.injective)
    have hp := pairs_bound S (∑ p ∈ (X.erase e1).erase e2, L (σ p)) (∑ p ∈ Y.erase e3, L (σ p))
    rw [hS] at hp
    refine le_trans ?_ ((Nat.le_div_iff_mul_le (by norm_num)).2 (by rw [mul_comm]; exact hp))
    have main : ∀ w : Fin 3 ↪ U,
        ∑ p ∈ X, L ((σ * τ w) p) = ∑ p ∈ Y, L ((σ * τ w) p) →
        L (σ (w 0).1) + L (σ (w 1).1) + ∑ p ∈ (X.erase e1).erase e2, L (σ p)
          = L (σ (w 2).1) + ∑ p ∈ Y.erase e3, L (σ p) := by
      intro w hi
      have t1 : τ w e1 = (w 0).1 := hτ2 w 0
      have t2 : τ w e2 = (w 1).1 := hτ2 w 1
      have t3 : τ w e3 = (w 2).1 := hτ2 w 2
      rw [← Finset.add_sum_erase _ _ hX1, ← Finset.add_sum_erase (X.erase e1) _
        (Finset.mem_erase.2 ⟨h12.symm, hX2⟩), ← Finset.add_sum_erase _ _ hY3] at hi
      rw [Finset.sum_congr rfl (fun p hp => by
        rw [Equiv.Perm.mul_apply, hτ1 w p (hX hp)] :
          ∀ p ∈ (X.erase e1).erase e2, _ = L (σ p)),
        Finset.sum_congr rfl (fun p hp => by
        rw [Equiv.Perm.mul_apply, hτ1 w p (hY hp)] : ∀ p ∈ Y.erase e3, _ = L (σ p))] at hi
      simp only [Equiv.Perm.mul_apply, t1, t2, t3] at hi
      omega
    apply Finset.card_le_card_of_injOn (fun w => (L (σ (w 0).1), L (σ (w 1).1)))
    · intro w hw
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq]
      have mem : ∀ i, L (σ (w i).1) ∈ S := fun i =>
        Finset.mem_image.2 ⟨(w i).1, (w i).2, rfl⟩
      exact ⟨⟨mem 0, mem 1⟩, _, mem 2, main w hw⟩
    · intro w hw w' hw' e
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw hw'
      simp only [Prod.mk.injEq] at e
      have a := main w hw
      have b := main w' hw'
      have e2 : L (σ (w 2).1) = L (σ (w' 2).1) := by omega
      ext i
      apply hL.comp σ.injective
      fin_cases i
      · exact e.1
      · exact e.2
      · exact e2)
  have hc : Fintype.card (Fin 3 ↪ U) = (Kᶜ).card.descFactorial 3 := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
  rw [hc] at this
  have hd := Nat.div_mul_le_self (3 * (Kᶜ).card ^ 2 + 1) 4
  calc _ ≤ 4 * ((Fix K0).card * ((3 * (Kᶜ).card ^ 2 + 1) / 4)) := by gcongr
    _ = (Fix K0).card * ((3 * (Kᶜ).card ^ 2 + 1) / 4 * 4) := by ring
    _ ≤ _ := by gcongr

end perm

/-- final arithmetic -/
lemma arith (q : ℕ) (hq : 3 ≤ q) :
    5 * (98 * q * (3 * (97 * q + 3) ^ 2 + 1)) ≤ 16 * ((97 * q + 3).descFactorial 3) := by
  have : (97 * q + 3).descFactorial 3 = (97 * q + 3) * (97 * q + 2) * (97 * q + 1) := by
    simp [Nat.descFactorial_succ]; ring
  rw [this]
  nlinarith [mul_le_mul hq hq (by norm_num) (by omega), Nat.mul_le_mul_left (q^2) hq, Nat.mul_le_mul_left q hq]

section graph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]

/-- Positions `(i,e)` (edge `e` in copy `i`) at the vertex `v` of copy `i`. -/
def inc (i : Fin 100) (v : V) : Finset (Fin 100 × G.edgeSet) :=
  Finset.univ.filter (fun p => p.1 = i ∧ v ∈ p.2.1)

omit [Fintype V] in

lemma mem_inc (i : Fin 100) (v : V) (p : Fin 100 × G.edgeSet) :
    p ∈ inc G i v ↔ p.1 = i ∧ v ∈ p.2.1 := by simp [inc]

/-- The edge `xz` in copy `i`. -/
def ed {G : SimpleGraph V} (i : Fin 100) {x z : V} (h : G.Adj x z) : Fin 100 × G.edgeSet :=
  (i, ⟨s(x, z), h⟩)

/-- The positions at `v` in copies `0` and `1`. -/
def K0 (v : V) : Finset (Fin 100 × G.edgeSet) := inc G 0 v ∪ inc G 1 v

omit [Fintype V] in

lemma mem_K0 (v : V) (p : Fin 100 × G.edgeSet) (h : p ∈ K0 G v) : p.1.1 < 2 ∧ v ∈ p.2.1 := by
  simp only [K0, Finset.mem_union, mem_inc] at h
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> exact ⟨by decide, h'⟩

lemma card_ge : (Finset.univ.filter (fun j : Fin 100 => 2 ≤ j.1)).card = 98 := by decide +kernel

/-- The tie event. -/
def Tie (L : Fin 100 × G.edgeSet → ℕ) (i : Fin 100) (x y : V)
    (σ : Equiv.Perm (Fin 100 × G.edgeSet)) : Prop :=
  ∑ p ∈ inc G i x, L (σ p) = ∑ p ∈ inc G i y, L (σ p)

instance (L : Fin 100 × G.edgeSet → ℕ) (i : Fin 100) (x y : V) : DecidablePred (Tie G L i x y) :=
  fun _ => inferInstanceAs (Decidable (_ = _))

omit [Fintype V] [DecidableEq V] [Fintype G.edgeSet] in

lemma ed_eq (i : Fin 100) {x z x' z' : V} (h : G.Adj x z) (h' : G.Adj x' z') :
    ed i h = ed i h' ↔ (x = x' ∧ z = z') ∨ (x = z' ∧ z = x') := by
  rw [← Sym2.eq_iff]
  exact ⟨fun e => congrArg (fun p => p.2.1) e, fun e => Prod.ext rfl (Subtype.ext e)⟩

omit [Fintype V] in

lemma crudeE (L : Fin 100 × G.edgeSet → ℕ) (hL : Function.Injective L) (v : V)
    (i : Fin 100) (hi : i.1 < 2) (x y z : V) (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hzy : z ≠ y) (hx : x ≠ v) (hz : z ≠ v) :
    ((Fix (K0 G v)).filter (Tie G L i x y)).card * (98 * Fintype.card G.edgeSet + 1)
      ≤ (Fix (K0 G v)).card := by
  let K : Finset (Fin 100 × G.edgeSet) :=
    (Finset.univ.filter (fun p => p.1.1 < 2)).erase (ed i hxz)
  have hK : Kᶜ = insert (ed i hxz)
      ((Finset.univ.filter (fun j : Fin 100 => 2 ≤ j.1)) ×ˢ (Finset.univ : Finset G.edgeSet)) := by
    ext p; simp [K]; tauto
  have hc : (Kᶜ).card = 98 * Fintype.card G.edgeSet + 1 := by
    rw [hK, Finset.card_insert_of_notMem (by simp [ed]; omega), Finset.card_product, card_ge]
    simp
  rw [← hc]
  have hyx := hxy.ne
  apply crude L hL (K0 G v) K (inc G i x) (inc G i y) ?_ (ed i hxz) (by simp [K])
    (by simp [mem_inc, ed]) ?_ ?_
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_K0 G v p hp
    simp only [K, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, h1⟩
    rintro rfl
    simp only [ed, Sym2.mem_iff] at h2
    rcases h2 with h2 | h2
    · exact hx h2.symm
    · exact hz h2.symm
  · intro p hp
    simp only [Finset.mem_erase, mem_inc] at hp
    simp only [K, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hp.1, by rw [hp.2.1]; exact hi⟩
  · intro p hp
    simp only [mem_inc] at hp
    simp only [K, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, by rw [hp.1]; exact hi⟩
    rintro rfl
    simp only [ed, Sym2.mem_iff] at hp
    rcases hp.2 with h2 | h2
    · exact hyx h2.symm
    · exact hzy h2.symm

omit [Fintype V] in

lemma tripleE (L : Fin 100 × G.edgeSet → ℕ) (hL : Function.Injective L) (v : V)
    (i : Fin 100) (hi : 2 ≤ i.1) (x y z z' w : V) (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hxz' : G.Adj x z') (hyw : G.Adj y w)
    (hzy : z ≠ y) (hzy' : z' ≠ y) (hzz : z ≠ z') (hwx : w ≠ x) :
    4 * (((Fix (K0 G v)).filter (Tie G L i x y)).card *
      ((97 * Fintype.card G.edgeSet + 3).descFactorial 3))
      ≤ (Fix (K0 G v)).card * (3 * (97 * Fintype.card G.edgeSet + 3) ^ 2 + 1) := by
  have hyx := hxy.ne
  have n12 : ed i hxz ≠ ed i hxz' := by
    rw [ne_eq, ed_eq]
    rintro (h | h)
    · exact hzz h.2
    · exact hxz'.ne h.1
  have n13 : ed i hxz ≠ ed i hyw := by
    rw [ne_eq, ed_eq]
    rintro (h | h)
    · exact hyx h.1
    · exact hzy h.2
  have n23 : ed i hxz' ≠ ed i hyw := by
    rw [ne_eq, ed_eq]
    rintro (h | h)
    · exact hyx h.1
    · exact hzy' h.2
  let K : Finset (Fin 100 × G.edgeSet) :=
    (((Finset.univ.filter (fun p => p.1.1 < 2 ∨ p.1 = i)).erase (ed i hxz)).erase
      (ed i hxz')).erase (ed i hyw)
  have hK : Kᶜ = insert (ed i hxz) (insert (ed i hxz') (insert (ed i hyw)
      (((Finset.univ.filter (fun j : Fin 100 => 2 ≤ j.1)).erase i) ×ˢ
        (Finset.univ : Finset G.edgeSet)))) := by
    ext p; simp [K, -not_and]; tauto
  have hc : (Kᶜ).card = 97 * Fintype.card G.edgeSet + 3 := by
    have a3 : ed i hyw ∉ (((Finset.univ.filter (fun j : Fin 100 => 2 ≤ j.1)).erase i) ×ˢ
        (Finset.univ : Finset G.edgeSet)) := by simp [ed]
    have a2 : ed i hxz' ∉ (((Finset.univ.filter (fun j : Fin 100 => 2 ≤ j.1)).erase i) ×ˢ
        (Finset.univ : Finset G.edgeSet)) := by simp [ed]
    have a1 : ed i hxz ∉ (((Finset.univ.filter (fun j : Fin 100 => 2 ≤ j.1)).erase i) ×ˢ
        (Finset.univ : Finset G.edgeSet)) := by simp [ed]
    rw [hK, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem a3, Finset.card_product, Finset.card_erase_of_mem, card_ge]
    · simp
    · simpa using hi
    · rw [Finset.mem_insert]; tauto
    · rw [Finset.mem_insert, Finset.mem_insert]; tauto
  rw [← hc]
  apply triple L hL (K0 G v) K (inc G i x) (inc G i y) ?_ (ed i hxz) (ed i hxz') (ed i hyw)
    (by simp [K]) (by simp [K]) (by simp [K]) n12 n13 n23
    (by simp [mem_inc, ed]) (by simp [mem_inc, ed]) (by simp [mem_inc, ed]) ?_ ?_
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_K0 G v p hp
    simp only [K, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    have : p.1 ≠ i := by rintro rfl; omega
    refine ⟨?_, ?_, ?_, Or.inl h1⟩ <;> (rintro rfl; exact this rfl)
  · intro p hp
    simp only [Finset.mem_erase, mem_inc] at hp
    simp only [K, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, hp.1, hp.2.1, Or.inr hp.2.2.1⟩
    rintro rfl
    have := hp.2.2.2
    simp only [ed, Sym2.mem_iff] at this
    rcases this with h2 | h2
    · exact hyx h2
    · exact hwx h2.symm
  · intro p hp
    simp only [Finset.mem_erase, mem_inc] at hp
    simp only [K, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hp.1, ?_, ?_, Or.inr hp.2.1⟩
    · rintro rfl
      have := hp.2.2
      simp only [ed, Sym2.mem_iff] at this
      rcases this with h2 | h2
      · exact hyx h2.symm
      · exact hzy' h2.symm
    · rintro rfl
      have := hp.2.2
      simp only [ed, Sym2.mem_iff] at this
      rcases this with h2 | h2
      · exact hyx h2.symm
      · exact hzy h2.symm

omit [Fintype V] in

/-- Two adjacent vertices of degree two never tie. -/
lemma noTie (L : Fin 100 × G.edgeSet → ℕ) (hL : Function.Injective L)
    (i : Fin 100) (x y z w : V) (hxy : G.Adj x y) (hxz : G.Adj x z) (hyw : G.Adj y w)
    (hzy : z ≠ y) (hwx : w ≠ x)
    (hx : ∀ u, G.Adj x u → u = y ∨ u = z) (hy : ∀ u, G.Adj y u → u = x ∨ u = w)
    (σ : Equiv.Perm (Fin 100 × G.edgeSet)) : ¬ Tie G L i x y σ := by
  have hyx := hxy.ne
  have aux : ∀ (a b c : V) (hab : G.Adj a b) (hac : G.Adj a c), c ≠ b →
      (∀ u, G.Adj a u → u = b ∨ u = c) →
      ∑ p ∈ inc G i a, L (σ p) = L (σ (ed i hab)) + L (σ (ed i hac)) := by
    intro a b c hab hac hcb h
    have hne : ed i hab ≠ ed i hac := by
      rw [ne_eq, ed_eq]
      rintro (h | h)
      · exact hcb h.2.symm
      · exact hac.ne h.1
    rw [← Finset.sum_pair (f := fun p => L (σ p)) hne]
    congr 1
    ext ⟨j, e, he⟩
    simp only [mem_inc, Finset.mem_insert, Finset.mem_singleton, ed, Prod.mk.injEq,
      Subtype.ext_iff]
    constructor
    · rintro ⟨rfl, h2⟩
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 h2
      rcases h u he with rfl | rfl <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  intro h
  unfold Tie at h
  rw [aux x y z hxy hxz hzy hx, aux y x w hxy.symm hyw hwx hy] at h
  have e : ed i hxy = ed i hxy.symm := by simp [ed, Sym2.eq_swap]
  rw [e] at h
  have h2 := σ.injective (hL (Nat.add_left_cancel h))
  rw [ed_eq] at h2
  rcases h2 with h2 | h2
  · exact hyx h2.1
  · exact hzy h2.2

omit [DecidableEq V] [Fintype G.edgeSet] in

open Classical in
lemma exists_other (hd : ∀ v, 2 ≤ G.degree v) (x y : V) : ∃ z, G.Adj x z ∧ z ≠ y := by
  have h : 1 < (G.neighborFinset x).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hd x
  obtain ⟨z, hz, hzy⟩ := Finset.exists_mem_ne h y
  exact ⟨z, by simpa using hz, hzy⟩

/-- Some labelling has no adjacent tie but has a tie between two copies of `v`. -/
lemma good_perm (L : Fin 100 × G.edgeSet → ℕ) (hL : Function.Injective L) (v : V)
    (hd : ∀ v, ∀ y, ∃ z, G.Adj v z ∧ z ≠ y) (hq : 3 ≤ Fintype.card G.edgeSet) :
    ∃ σ ∈ Fix (K0 G v), ∀ i x y, G.Adj x y → ¬ Tie G L i x y σ := by
  classical
  by_contra hcon
  push Not at hcon
  let B : Fin 100 × G.edgeSet → Equiv.Perm (Fin 100 × G.edgeSet) → Prop :=
    fun p σ => ∃ x y, p.2.1 = s(x, y) ∧ Tie G L p.1 x y σ
  have hB : ∀ i x y (h : G.Adj x y), (Fix (K0 G v)).filter (B (ed i h)) =
      (Fix (K0 G v)).filter (Tie G L i x y) := by
    intro i x y h
    apply Finset.filter_congr
    intro σ _
    constructor
    · rintro ⟨a, b, e, t⟩
      simp only [ed, Sym2.eq_iff] at e
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact t
      · exact Eq.symm t
    · intro t; exact ⟨x, y, rfl, t⟩
  have hsymm : ∀ i x y, (Fix (K0 G v)).filter (Tie G L i x y) =
      (Fix (K0 G v)).filter (Tie G L i y x) := by
    intro i x y
    apply Finset.filter_congr
    intro σ _
    exact ⟨Eq.symm, Eq.symm⟩
  set N := (Fix (K0 G v)).card with hN
  set q := Fintype.card G.edgeSet with hqdef
  have hNpos : 0 < N := Finset.card_pos.2 ⟨1, by simp [Fix]⟩
  have b1 : ∀ p : Fin 100 × G.edgeSet, p.1.1 < 2 →
      490 * q * ((Fix (K0 G v)).filter (B p)).card ≤ 5 * N := by
    rintro ⟨i, e, he⟩ hi
    induction e using Sym2.ind with
    | _ x y =>
    have hxy : G.Adj x y := he
    have key : ((Fix (K0 G v)).filter (Tie G L i x y)).card * (98 * q + 1) ≤ N := by
      by_cases hxv : x = v
      · obtain ⟨z, hz, hzx⟩ := hd y x
        rw [hsymm]
        exact crudeE G L hL v i hi y x z hxy.symm hz hzx (hxv ▸ hxy.ne.symm) (hxv ▸ hzx)
      by_cases hyv : y = v
      · obtain ⟨z, hz, hzy⟩ := hd x y
        exact crudeE G L hL v i hi x y z hxy hz hzy hxv (hyv ▸ hzy)
      by_cases h1 : ∃ z, G.Adj x z ∧ z ≠ y ∧ z ≠ v
      · obtain ⟨z, a, b, c⟩ := h1
        exact crudeE G L hL v i hi x y z hxy a b hxv c
      by_cases h2 : ∃ z, G.Adj y z ∧ z ≠ x ∧ z ≠ v
      · obtain ⟨z, a, b, c⟩ := h2
        rw [hsymm]
        exact crudeE G L hL v i hi y x z hxy.symm a b hyv c
      push Not at h1 h2
      obtain ⟨z, hz, hzy⟩ := hd x y
      obtain ⟨w, hw, hwx⟩ := hd y x
      have ez := h1 z hz hzy
      have ew := h2 w hw hwx
      subst ez; 
      have := noTie G L hL i x y z w hxy hz hw hzy hwx
        (fun u hu => by by_cases h : u = y; exact Or.inl h; exact Or.inr (h1 u hu h))
        (fun u hu => by by_cases h : u = x; exact Or.inl h; exact Or.inr ((h2 u hu h).trans ew.symm))
      rw [Finset.filter_false_of_mem (fun σ _ => this σ)]
      simp
    have e0 : (Fix (K0 G v)).filter (B (i, ⟨s(x, y), he⟩)) =
        (Fix (K0 G v)).filter (Tie G L i x y) := hB i x y hxy
    rw [e0]
    nlinarith
  have b2 : ∀ p : Fin 100 × G.edgeSet, ¬ p.1.1 < 2 →
      490 * q * ((Fix (K0 G v)).filter (B p)).card ≤ 4 * N := by
    rintro ⟨i, e, he⟩ hi
    induction e using Sym2.ind with
    | _ x y =>
    have hxy : G.Adj x y := he
    have hi' : 2 ≤ i.1 := not_lt.1 hi
    have key : 4 * (((Fix (K0 G v)).filter (Tie G L i x y)).card *
        ((97 * q + 3).descFactorial 3)) ≤ N * (3 * (97 * q + 3) ^ 2 + 1) := by
      obtain ⟨z, hz, hzy⟩ := hd x y
      obtain ⟨w, hw, hwx⟩ := hd y x
      by_cases h1 : ∃ z', G.Adj x z' ∧ z' ≠ y ∧ z' ≠ z
      · obtain ⟨z', a, b, c⟩ := h1
        exact tripleE G L hL v i hi' x y z z' w hxy hz a hw hzy b c.symm hwx
      by_cases h2 : ∃ z', G.Adj y z' ∧ z' ≠ x ∧ z' ≠ w
      · obtain ⟨z', a, b, c⟩ := h2
        rw [hsymm]
        exact tripleE G L hL v i hi' y x w z' z hxy.symm hw a hz hwx b c.symm hzy
      push Not at h1 h2
      have := noTie G L hL i x y z w hxy hz hw hzy hwx
        (fun u hu => by by_cases h : u = y; exact Or.inl h; exact Or.inr (h1 u hu h))
        (fun u hu => by by_cases h : u = x; exact Or.inl h; exact Or.inr (h2 u hu h))
      rw [Finset.filter_false_of_mem (fun σ _ => this σ)]
      simp
    have e0 : (Fix (K0 G v)).filter (B (i, ⟨s(x, y), he⟩)) =
        (Fix (K0 G v)).filter (Tie G L i x y) := hB i x y hxy
    rw [e0]
    have ar := arith q hq
    have hD : 0 < (97 * q + 3).descFactorial 3 := Nat.descFactorial_pos.2 (by omega)
    generalize (97 * q + 3).descFactorial 3 = D at *
    generalize ((Fix (K0 G v)).filter (Tie G L i x y)).card = b at *
    generalize 3 * (97 * q + 3) ^ 2 + 1 = T at *
    have h1 := Nat.mul_le_mul_left (5 * (98 * q)) key
    have h2 := Nat.mul_le_mul_left N ar
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 4 * D by omega)
    calc 4 * D * (490 * q * b) = 5 * (98 * q) * (4 * (b * D)) := by ring
      _ ≤ 5 * (98 * q) * (N * T) := h1
      _ = N * (5 * (98 * q * T)) := by ring
      _ ≤ N * (16 * D) := h2
      _ = 4 * D * (4 * N) := by ring
  have cover : Fix (K0 G v) ⊆ Finset.univ.biUnion (fun p => (Fix (K0 G v)).filter (B p)) := by
    intro σ hσ
    obtain ⟨i, x, y, h, t⟩ := hcon σ hσ
    exact Finset.mem_biUnion.2 ⟨ed i h, Finset.mem_univ _,
      Finset.mem_filter.2 ⟨hσ, x, y, rfl, t⟩⟩
  have h1 : N ≤ ∑ p, ((Fix (K0 G v)).filter (B p)).card :=
    (Finset.card_le_card cover).trans Finset.card_biUnion_le
  have h2 : ∑ p : Fin 100 × G.edgeSet, 490 * q * ((Fix (K0 G v)).filter (B p)).card ≤
      ∑ p : Fin 100 × G.edgeSet, (if p.1.1 < 2 then 5 * N else 4 * N) := by
    apply Finset.sum_le_sum
    intro p _
    split_ifs with h
    · exact b1 p h
    · exact b2 p h
  have h3 : ∑ p : Fin 100 × G.edgeSet, (if p.1.1 < 2 then 5 * N else 4 * N) = q * (402 * N) := by
    have c1 : (Finset.univ.filter (fun j : Fin 100 => j.1 < 2)).card = 2 := by decide +kernel
    have c2 : (Finset.univ.filter (fun j : Fin 100 => ¬ j.1 < 2)).card = 98 := by decide +kernel
    have inner : ∑ j : Fin 100, (if j.1 < 2 then 5 * N else 4 * N) = 402 * N := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, c1, c2]
      simp only [smul_eq_mul]; ring
    rw [Fintype.sum_prod_type_right]
    refine (Finset.sum_congr rfl (fun _ _ => inner)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, ← hqdef, smul_eq_mul]
  rw [← Finset.mul_sum, h3] at h2
  have h4 := Nat.mul_le_mul_left (490 * q) h1
  have : 0 < q * N := Nat.mul_pos (by omega) hNpos
  nlinarith

omit [Fintype V] in

/-- A first bijective labelling with equal sums at the copies `0`, `1` of `v`. -/
lemma first_labelling (v : V) (hv : 2 ≤ (Finset.univ.filter (fun e : G.edgeSet => v ∈ e.1)).card) :
    ∃ g : (Fin 100 × G.edgeSet) ≃ Fin (Fintype.card (Fin 100 × G.edgeSet)),
      ∑ p ∈ inc G 0 v, ((g p).1 + 1) = ∑ p ∈ inc G 1 v, ((g p).1 + 1) := by
  classical
  set Ev := Finset.univ.filter (fun e : G.edgeSet => v ∈ e.1) with hEv
  obtain ⟨d, hdd⟩ : ∃ d, Ev.card = d + 2 := ⟨Ev.card - 2, by omega⟩
  let φ := Ev.equivFinOfCardEq hdd
  let idx : G.edgeSet → ℕ := fun e => if h : e ∈ Ev then (φ ⟨e, h⟩).1 else 0
  have idx_eq : ∀ e (h : e ∈ Ev), idx e = (φ ⟨e, h⟩).1 := fun e h => by simp [idx, h]
  have idx_lt : ∀ e ∈ Ev, idx e < d + 2 := fun e h => by rw [idx_eq e h]; exact (φ ⟨e, h⟩).2
  have idx_inj : ∀ e ∈ Ev, ∀ e' ∈ Ev, idx e = idx e' → e = e' := by
    intro e h e' h' he
    rw [idx_eq e h, idx_eq e' h'] at he
    simpa using φ.injective (Fin.ext he)
  have idx_sum : ∀ f : ℕ → ℕ, ∑ e ∈ Ev, f (idx e) = ∑ k ∈ Finset.range (d + 2), f k := by
    intro f
    apply Finset.sum_nbij idx
    · intro e he; exact Finset.mem_range.2 (idx_lt e he)
    · intro e he e' he' h; exact idx_inj e he e' he' h
    · intro k hk
      have hk' : k < d + 2 := by simpa using hk
      refine ⟨(φ.symm ⟨k, hk'⟩).1, (φ.symm ⟨k, hk'⟩).2, ?_⟩
      rw [idx_eq _ (φ.symm ⟨k, hk'⟩).2]; simp
    · intros; rfl
  let f0 : ℕ → ℕ := fun k => if k = d + 1 then 3 * d + 3 else 2 * k
  let f1 : ℕ → ℕ := fun k => if k = d + 1 then 2 * d + 2 else 2 * k + 1
  let g : Fin 100 × G.edgeSet → ℕ := fun p => if p.1 = 0 then f0 (idx p.2) else f1 (idx p.2)
  have hle : d + 2 ≤ Fintype.card G.edgeSet := by
    rw [← hdd]; exact Finset.card_le_univ _
  have hcard : Fintype.card (Fin 100 × G.edgeSet) = 100 * Fintype.card G.edgeSet := by simp
  have hmem : ∀ p ∈ K0 G v, (p.1 = 0 ∨ p.1 = 1) ∧ p.2 ∈ Ev := by
    intro p hp
    simp only [K0, Finset.mem_union, mem_inc] at hp
    simp only [hEv, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  obtain ⟨g', hg'⟩ := Finset.exists_equiv_extend_of_card_eq
    (t := Finset.range (Fintype.card (Fin 100 × G.edgeSet))) (by simp)
    (s := K0 G v) (f := g) (by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hk
      obtain ⟨h1, h2⟩ := hmem p hp
      have := idx_lt _ h2
      rw [Finset.mem_range, hcard]
      simp only [g, f0, f1]
      split_ifs <;> omega) (by
      rintro ⟨i, e⟩ hp ⟨j, e'⟩ hp' h
      obtain ⟨h1, h2⟩ := hmem _ hp
      obtain ⟨h1', h2'⟩ := hmem _ hp'
      have l1 := idx_lt _ h2
      have l2 := idx_lt _ h2'
      simp only [g, f0, f1] at h h1 h1' h2 h2' l1 l2
      rcases h1 with rfl | rfl <;> rcases h1' with rfl | rfl <;>
        simp only [ite_true, one_ne_zero, ite_false] at h
      · rw [idx_inj e h2 e' h2' (by split_ifs at h <;> omega)]
      · exfalso; split_ifs at h <;> omega
      · exfalso; split_ifs at h <;> omega
      · rw [idx_inj e h2 e' h2' (by split_ifs at h <;> omega)])
  refine ⟨g'.trans ⟨fun x => ⟨x.1, Finset.mem_range.1 x.2⟩, fun x => ⟨x.1, Finset.mem_range.2 x.2⟩,
    fun _ => rfl, fun _ => rfl⟩, ?_⟩
  have hs : ∀ i : Fin 100, (i = 0 ∨ i = 1) → ∑ p ∈ inc G i v, ((g' p).1 + 1) =
      ∑ e ∈ Ev, (g (i, e) + 1) := by
    intro i hi
    symm
    apply Finset.sum_nbij (fun e => (i, e))
    · intro e he
      rw [mem_inc]; simpa [hEv] using he
    · intro e _ e' _ h; simpa using h
    · rintro ⟨j, e⟩ h
      have h' := (mem_inc G i v _).1 h
      obtain ⟨rfl, h2⟩ := h'
      exact ⟨e, by simpa [hEv] using h2, rfl⟩
    · intro e he
      have : (i, e) ∈ K0 G v := by
        have he' : v ∈ e.1 := by simpa [hEv] using he
        simp only [K0, Finset.mem_union, mem_inc]
        tauto
      rw [hg' _ this]
  simp only [Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [hs 0 (Or.inl rfl), hs 1 (Or.inr rfl)]
  have e0 : ∀ e, g (0, e) = f0 (idx e) := fun e => by simp [g]
  have e1 : ∀ e, g (1, e) = f1 (idx e) := fun e => by simp [g]
  simp only [e0, e1]
  rw [idx_sum (fun k => f0 k + 1), idx_sum (fun k => f1 k + 1), Finset.sum_range_succ (fun k => f0 k + 1),
    Finset.sum_range_succ (fun k => f1 k + 1)]
  have r0 : ∑ k ∈ Finset.range (d + 1), (f0 k + 1) = ∑ k ∈ Finset.range (d + 1), (2 * k + 1) :=
    Finset.sum_congr rfl (fun k hk => by
      have := Finset.mem_range.1 hk
      simp only [f0]; rw [ite_eq_right (by omega)])
  have r1 : ∑ k ∈ Finset.range (d + 1), (f1 k + 1) =
      ∑ k ∈ Finset.range (d + 1), (2 * k + 1) + (d + 1) := by
    rw [Finset.sum_congr rfl (fun k hk => by
      have := Finset.mem_range.1 hk
      simp only [f1]; rw [ite_eq_right (by omega)] : ∀ k ∈ Finset.range (d + 1), _ = (2 * k + 1) + 1),
      Finset.sum_add_distrib]
    simp
  rw [r0, r1]
  simp only [f0, f1, ite_true]
  omega

end graph

/-! ### The statement -/

/-- The stronger reading in which the order `n` is prescribed as well. -/
def StatementEveryOrder : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ m : ℕ, 2 ≤ m → ∀ k : ℕ, k ≤ m * n - 2 →
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ (∀ v, (G.neighborSet v).ncard ≠ 1) ∧
      chiLa (copies m G) = m * n - k

lemma statement_of_everyOrder (h : StatementEveryOrder) : statement := by
  intro m hm k
  have : 2 * (k + 3) ≤ m * (k + 3) := Nat.mul_le_mul_right _ hm
  exact ⟨k + 3, by omega, by omega, h (k + 3) (by omega) m hm k (by omega)⟩

/-- The edges of `100 G` are the pairs (copy, edge of `G`). -/
lemma edge_equiv {V : Type*} (G : SimpleGraph V) :
    ∃ Φ : (Fin 100 × G.edgeSet) ≃ (copies 100 G).edgeSet,
      ∀ p i v, (i, v) ∈ (Φ p : Sym2 (Fin 100 × V)) ↔ p.1 = i ∧ v ∈ p.2.1 := by
  let F : (Fin 100 × G.edgeSet) → (copies 100 G).edgeSet := fun p =>
    ⟨Sym2.map (fun v => (p.1, v)) p.2.1, by
      obtain ⟨i, e, he⟩ := p
      induction e using Sym2.ind with
      | _ x y => exact ⟨rfl, he⟩⟩
  have hmem : ∀ p i v, (i, v) ∈ (F p : Sym2 (Fin 100 × V)) ↔ p.1 = i ∧ v ∈ p.2.1 := by
    intro p i v
    simp only [F, Sym2.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨a, ha, h, rfl⟩; exact ⟨h, ha⟩
    · rintro ⟨h, hv⟩; exact ⟨v, hv, h, rfl⟩
  have hb : Function.Bijective F := by
    constructor
    · intro p q h
      have h1 : p.1 = q.1 := by
        obtain ⟨x, hx⟩ : ∃ x, x ∈ p.2.1 := ⟨_, Sym2.out_fst_mem _⟩
        have := (hmem p p.1 x).2 ⟨rfl, hx⟩
        rw [h, hmem] at this
        exact this.1.symm
      refine Prod.ext h1 (Subtype.ext (Sym2.ext (fun x => ?_)))
      have a := hmem p p.1 x
      rw [h, hmem] at a
      simp only [h1, true_and] at a
      exact a.symm
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        obtain ⟨i, x⟩ := x
        obtain ⟨j, y⟩ := y
        have h : i = j ∧ G.Adj x y := he
        obtain ⟨rfl, h⟩ := h
        exact ⟨(i, ⟨s(x, y), h⟩), rfl⟩
  exact ⟨Equiv.ofBijective F hb, hmem⟩

lemma ncard_range_lt {W : Type*} [Fintype W] (h : W → ℕ) {a b : W} (hab : a ≠ b)
    (e : h a = h b) : (Set.range h).ncard < Fintype.card W := by
  classical
  have himg : Set.range h = (Finset.univ.image h : Finset ℕ) := by simp
  rw [himg, Set.ncard_coe_finset]
  refine lt_of_le_of_ne Finset.card_image_le (fun hc => hab ?_)
  exact Finset.card_image_iff.1 hc (Finset.mem_coe.2 (Finset.mem_univ a))
    (Finset.mem_coe.2 (Finset.mem_univ b)) e

set_option maxRecDepth 10000 in
/-- For every finite graph with all degrees at least two, `100 G` has a local antimagic labelling
with a repeated vertex sum, so `χ_la(100 G) < 100 n`. -/
theorem chiLa_lt {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
    (hd : ∀ v, 2 ≤ (G.neighborSet v).ncard) : chiLa (copies 100 G) < 100 * n := by
  classical
  have hdeg : ∀ v, 2 ≤ G.degree v := by
    intro v
    have := hd v
    rwa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree] at this
  have hoth : ∀ v y, ∃ z, G.Adj v z ∧ z ≠ y := fun v y => by
    have h : 1 < (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hdeg v
    obtain ⟨z, hz, hzy⟩ := Finset.exists_mem_ne h y
    exact ⟨z, by simpa using hz, hzy⟩
  have hq : 3 ≤ Fintype.card G.edgeSet := by
    have h1 := G.sum_degrees_eq_twice_card_edges
    have h2 : ∑ v : Fin n, 2 ≤ ∑ v, G.degree v := Finset.sum_le_sum (fun v _ => hdeg v)
    rw [G.edgeFinset_card] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
    omega
  let v : Fin n := ⟨0, by omega⟩
  have hv : 2 ≤ (Finset.univ.filter (fun e : G.edgeSet => v ∈ e.1)).card := by
    obtain ⟨z, hz, _⟩ := hoth v v
    obtain ⟨w, hw, hwz⟩ := hoth v z
    refine Finset.one_lt_card.2 ⟨⟨s(v, z), hz⟩, by simp, ⟨s(v, w), hw⟩, by simp, ?_⟩
    intro h
    have h' := Sym2.eq_iff.1 (congrArg Subtype.val h)
    rcases h' with h' | h'
    · exact hwz h'.2.symm
    · exact hw.ne h'.1
  obtain ⟨g, hg⟩ := first_labelling G v hv
  obtain ⟨σ, hσ, hgood⟩ := good_perm G (fun p => (g p).1 + 1)
    (fun a b h => g.injective (Fin.ext (Nat.succ.inj h))) v hoth hq
  obtain ⟨Φ, hΦ⟩ := edge_equiv G
  have hcard : Fintype.card (Fin 100 × G.edgeSet) = Nat.card (copies 100 G).edgeSet := by
    rw [← Nat.card_eq_fintype_card]; exact Nat.card_congr Φ
  let f : (copies 100 G).edgeSet ≃ Fin (Nat.card (copies 100 G).edgeSet) :=
    Φ.symm.trans ((σ.trans g).trans (finCongr hcard))
  have hsum : ∀ i u, vertexSum f (i, u) = ∑ p ∈ inc G i u, ((g (σ p)).1 + 1) := by
    intro i u
    unfold vertexSum
    rw [← Equiv.sum_comp Φ, inc, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    have hf : (f (Φ p)).1 = (g (σ p)).1 := by
      change (g (σ (Φ.symm (Φ p)))).1 = _
      rw [Φ.symm_apply_apply]
    simp only [hΦ, hf]
  have hla : IsLocalAntimagic f := by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨h1, h2⟩
    obtain rfl : i = j := h1
    rw [hsum, hsum]
    exact hgood i x y h2
  have htie : vertexSum f (0, v) = vertexSum f (1, v) := by
    rw [hsum, hsum]
    have hfix : ∀ p ∈ K0 G v, σ p = p := by simpa [Fix] using hσ
    rw [Finset.sum_congr rfl (fun p hp => by
        rw [hfix p (Finset.mem_union_left _ hp)] : ∀ p ∈ inc G 0 v, _ = (g p).1 + 1),
      Finset.sum_congr rfl (fun p hp => by
        rw [hfix p (Finset.mem_union_right _ hp)] : ∀ p ∈ inc G 1 v, _ = (g p).1 + 1)]
    exact hg
  have hle : chiLa (copies 100 G) ≤ (Set.range (vertexSum f)).ncard := Nat.sInf_le ⟨f, hla, rfl⟩
  refine lt_of_le_of_lt hle ?_
  have h3 := ncard_range_lt (vertexSum f) (a := (0, v)) (b := (1, v))
    (fun h => absurd (congrArg (fun p => p.1.1) h) Nat.zero_ne_one) htie
  rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h3

/-- The conjecture fails for `m = 100`, `k = 0`. -/
theorem solution : ¬ statement := by
  intro h
  obtain ⟨n, hn, -, G, hc, hp, hchi⟩ := h 100 (by norm_num) 0
  have hd : ∀ v, 2 ≤ (G.neighborSet v).ncard := by
    intro v
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
    obtain ⟨w, hw⟩ := hc.preconnected.exists_adj_of_nontrivial v
    have h0 : 0 < (G.neighborSet v).ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨w, hw⟩
    have := hp v
    omega
  have := chiLa_lt hn G hd
  omega

/-- The stronger reading fails too. -/
theorem not_everyOrder : ¬ StatementEveryOrder := fun h => solution (statement_of_everyOrder h)

end Problems.A2610_22808_05
