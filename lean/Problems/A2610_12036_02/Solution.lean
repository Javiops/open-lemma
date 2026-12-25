import Problems.A2610_12036_02.Statement

namespace Problems.A2610_12036_02

open Set

/-! ### Abstract rigidity matroids: spanning sets and 0-extensions -/

section Abstract

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

/-- The star with centre `x` and leaves `T`. -/
def star (x : V) (T : Finset V) : Finset (Sym2 V) := T.image (fun y => s(x, y))

lemma mem_star {x : V} {T : Finset V} {e : Sym2 V} : e ∈ star x T ↔ ∃ y ∈ T, s(x, y) = e := by
  simp [star]

lemma card_star (x : V) (T : Finset V) : (star x T).card = T.card := by
  apply Finset.card_image_of_injective
  intro a b h
  exact Sym2.congr_right.1 h

lemma mk_mem_star {x u : V} {T : Finset V} : s(x, u) ∈ star x T ↔ u ∈ T := by
  rw [mem_star]
  constructor
  · rintro ⟨y, hy, h⟩
    rwa [← Sym2.congr_right.1 h]
  · exact fun h => ⟨u, h, rfl⟩

lemma mem_clique {S : Finset V} {a b : V} :
    s(a, b) ∈ cliqueEdges S ↔ a ≠ b ∧ a ∈ S ∧ b ∈ S := by
  simp [cliqueEdges]

lemma clique_mono {S T : Finset V} (h : S ⊆ T) : cliqueEdges S ⊆ cliqueEdges T :=
  fun _ he => ⟨he.1, fun v hv => h (he.2 v hv)⟩

/-- finset version of the edge set of a clique -/
def cliqueFin (S : Finset V) : Finset (Sym2 V) := S.offDiag.image (fun p => s(p.1, p.2))

lemma coe_cliqueFin (S : Finset V) : (cliqueFin S : Set (Sym2 V)) = cliqueEdges S := by
  ext e
  induction e with | _ a b =>
  rw [mem_clique]
  simp only [cliqueFin, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_offDiag,
    Prod.exists, Sym2.eq_iff]
  constructor
  · rintro ⟨x, y, ⟨h1, h2, h3⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact ⟨h3, h1, h2⟩
    · exact ⟨h3.symm, h2, h1⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨a, b, ⟨h2, h3, h1⟩, Or.inl ⟨rfl, rfl⟩⟩

lemma mem_cliqueFin {S : Finset V} {e : Sym2 V} : e ∈ cliqueFin S ↔ e ∈ cliqueEdges S := by
  rw [← coe_cliqueFin]; simp

lemma card_cliqueFin (S : Finset V) : (cliqueFin S).card = S.card.choose 2 :=
  Sym2.card_image_offDiag S

lemma edgeSet_top_eq [Fintype V] :
    (⊤ : SimpleGraph V).edgeSet = cliqueEdges (Finset.univ : Finset V) := by
  ext e
  induction e with | _ a b =>
  rw [mem_clique]; simp

/-- the closure step -/
lemma closure_step (d : ℕ) {M : Matroid (Sym2 V)}
    (hC : ∀ S : Finset V, S.card = d + 2 → M.IsCircuit (cliqueEdges S))
    {X T : Finset V} {x : V} (hx : x ∉ X) (hT : T ⊆ X) (hTd : T.card = d)
    {J : Set (Sym2 V)} (hJE : J ⊆ M.E) (hstar : (star x T : Set (Sym2 V)) ⊆ M.E)
    (hJ : cliqueEdges X ⊆ M.closure J) :
    cliqueEdges (insert x X) ⊆ M.closure (J ∪ star x T) := by
  have h1 : M.closure J ⊆ M.closure (J ∪ star x T) :=
    M.closure_subset_closure subset_union_left
  have h2 : (star x T : Set (Sym2 V)) ⊆ M.closure (J ∪ star x T) :=
    subset_union_right.trans (M.subset_closure _ (union_subset hJE hstar))
  have key : ∀ u ∈ X, s(x, u) ∈ M.closure (J ∪ star x T) := by
    intro u hu
    by_cases huT : u ∈ T
    · exact h2 (mk_mem_star.2 huT)
    have hxu : x ≠ u := by rintro rfl; exact hx hu
    have hxT : x ∉ T := fun h => hx (hT h)
    have hcard : (insert x (insert u T)).card = d + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hxu, hxT]), Finset.card_insert_of_notMem huT, hTd]
    have hc := hC _ hcard
    have := hc.mem_closure_sdiff_singleton_of_mem (e := s(x, u)) (by simp [mem_clique, hxu])
    refine M.closure_subset_closure_of_subset_closure ?_ this
    rintro f ⟨hf, hfe⟩
    have aux : ∀ z ∈ insert x (insert u T), z ≠ x → s(x, z) ≠ s(x, u) →
        s(x, z) ∈ M.closure (J ∪ star x T) := by
      intro z hz hzx hzu
      apply h2
      have : z ∈ T := by
        simp only [Finset.mem_insert] at hz
        rcases hz with h | h | h
        · exact absurd h hzx
        · subst h; exact absurd rfl hzu
        · exact h
      exact mk_mem_star.2 this
    induction f with | _ a b =>
    rw [mem_clique] at hf
    obtain ⟨hab, ha, hb⟩ := hf
    by_cases hax : a = x
    · subst hax; exact aux b hb hab.symm hfe
    by_cases hbx : b = x
    · subst hbx; rw [Sym2.eq_swap]; exact aux a ha hab (fun h => hfe (Sym2.eq_swap.trans h))
    apply h1; apply hJ
    rw [mem_clique]
    have hh : ∀ z ∈ insert x (insert u T), z ≠ x → z ∈ X := by
      intro z hz hzx
      simp only [Finset.mem_insert] at hz
      rcases hz with h | h | h
      · exact absurd h hzx
      · exact h ▸ hu
      · exact hT h
    exact ⟨hab, hh a ha hax, hh b hb hbx⟩
  intro f hf
  induction f with | _ a b =>
  rw [mem_clique] at hf
  obtain ⟨hab, ha, hb⟩ := hf
  rw [Finset.mem_insert] at ha hb
  rcases ha with rfl | ha
  · rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact key b hb
  · rcases hb with rfl | hb
    · rw [Sym2.eq_swap]; exact key a ha
    · exact h1 (hJ (mem_clique.2 ⟨hab, ha, hb⟩))

lemma star_subset_clique {x : V} {T X : Finset V} (hx : x ∉ T) (hxX : x ∈ X) (hT : T ⊆ X) :
    (star x T : Set (Sym2 V)) ⊆ cliqueEdges X := by
  intro e he
  obtain ⟨y, hy, rfl⟩ := mem_star.1 he
  exact mem_clique.2 ⟨by rintro rfl; exact hx hy, hxX, hT hy⟩

lemma choose_aux (d : ℕ) : d.choose 2 + (d + 1).choose 2 = d * d := by
  have h := Nat.choose_succ_succ d 1
  have h2 := Nat.triangle_succ d
  rw [Nat.choose_two_right, Nat.choose_two_right]
  have h3 : d + 1 - 1 = d := rfl
  rw [h3] at *
  have h4 : (d+1) * d / 2 = d * (d-1) / 2 + d := h2
  have h5 : 2 ∣ d * (d - 1) := (Nat.even_mul_pred_self d).two_dvd
  obtain ⟨k, hk⟩ := h5
  rw [h4, hk]
  have : 2 * k / 2 = k := by omega
  rw [this]
  have : d * (d-1) + d = d * d := by
    cases d with
    | zero => rfl
    | succ n => simp; ring
  omega

lemma spanning_bound (d : ℕ) {M : Matroid (Sym2 V)}
    (hC : ∀ S : Finset V, S.card = d + 2 → M.IsCircuit (cliqueEdges S))
    (hE : ∀ S : Finset V, cliqueEdges S ⊆ M.E) :
    ∀ k, d ≤ k → ∀ X : Finset V, X.card = k → ∃ J : Finset (Sym2 V),
      (J : Set (Sym2 V)) ⊆ cliqueEdges X ∧ cliqueEdges X ⊆ M.closure J ∧
      J.card + (d + 1).choose 2 ≤ d * X.card := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro X hX
    refine ⟨cliqueFin X, (coe_cliqueFin X).subset, ?_, ?_⟩
    · rw [coe_cliqueFin]; exact M.subset_closure _ (hE X)
    · rw [card_cliqueFin, hX, choose_aux]
  | succ k hk ih =>
    intro X hX
    obtain ⟨x, hx⟩ : X.Nonempty := by rw [← Finset.card_pos]; omega
    have hc : (X.erase x).card = k := by rw [Finset.card_erase_of_mem hx, hX]; rfl
    obtain ⟨J, hJ1, hJ2, hJ3⟩ := ih _ hc
    obtain ⟨T, hT, hTd⟩ := Finset.exists_subset_card_eq (hk.trans hc.ge)
    have hxT : x ∉ T := fun h => by simpa using hT h
    have hs : (star x T : Set (Sym2 V)) ⊆ cliqueEdges X :=
      star_subset_clique hxT hx (hT.trans (Finset.erase_subset _ _))
    refine ⟨J ∪ star x T, ?_, ?_, ?_⟩
    · rw [Finset.coe_union]
      exact union_subset (hJ1.trans (clique_mono (Finset.erase_subset _ _))) hs
    · have := closure_step d hC (Finset.notMem_erase x X) hT hTd (hJ1.trans (hE _))
        (hs.trans (hE _)) hJ2
      rwa [Finset.insert_erase hx, ← Finset.coe_union] at this
    · have := Finset.card_union_le J (star x T)
      rw [card_star, hTd] at this
      rw [hX]; rw [hc] at hJ3
      nlinarith

lemma choose_le {d n : ℕ} (h : d ≤ n) : (d + 1).choose 2 ≤ d * n := by
  have := choose_aux d
  nlinarith

variable [Fintype V]

lemma IsAbstractRigidityMatroid.clique_subset {d : ℕ} {M : Matroid (Sym2 V)}
    (hM : IsAbstractRigidityMatroid d M) (S : Finset V) : cliqueEdges S ⊆ M.E := by
  rw [hM.ground_eq, edgeSet_top_eq]; exact clique_mono (Finset.subset_univ _)

/-- 0-extensions preserve independence in every abstract `d`-rigidity matroid. -/
lemma IsAbstractRigidityMatroid.zero_ext {d : ℕ} {M : Matroid (Sym2 V)}
    (hM : IsAbstractRigidityMatroid d M) (hn : d + 1 ≤ Fintype.card V) {x : V}
    {I : Set (Sym2 V)} (hI : M.Indep I) (hIx : I ⊆ cliqueEdges (Finset.univ.erase x))
    {T : Finset V} (hxT : x ∉ T) (hT : T.card ≤ d) : M.Indep (I ∪ star x T) := by
  classical
  have hc : (Finset.univ.erase x : Finset V).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl
  obtain ⟨T', hTT', hT'X, hT'd⟩ := Finset.exists_subsuperset_card_eq
    (s := T) (t := Finset.univ.erase x) (n := d)
    (fun y hy => by simp; rintro rfl; exact hxT hy) hT (by omega)
  have hxT' : x ∉ T' := fun h => by simpa using hT'X h
  obtain ⟨J, hJ1, hJ2, hJ3⟩ := spanning_bound d hM.isCircuit_clique hM.clique_subset
    (Fintype.card V - 1) (by omega) _ hc
  obtain ⟨B, hB, hIB⟩ := hI.subset_isBasis_of_subset hIx (hM.clique_subset _)
  have hs : (star x T' : Set (Sym2 V)) ⊆ M.E :=
    (star_subset_clique hxT' (Finset.mem_univ x) (Finset.subset_univ _)).trans (hM.clique_subset _)
  have hcl := closure_step d hM.isCircuit_clique (Finset.notMem_erase x Finset.univ) hT'X hT'd
    hB.indep.subset_ground hs hB.subset_closure
  rw [Finset.insert_erase (Finset.mem_univ x), ← edgeSet_top_eq, ← hM.ground_eq] at hcl
  have hsp : M.Spanning (B ∪ star x T') :=
    (Matroid.spanning_iff_ground_subset_closure (union_subset hB.indep.subset_ground hs)).2 hcl
  obtain ⟨B', hB', hBB'⟩ := hsp.exists_isBase_subset
  have hfin : (B ∪ (star x T' : Set (Sym2 V))).Finite := Set.toFinite _
  have h1 : B.encard ≤ J.card := by
    rw [hB.encard_eq_eRk]
    calc M.eRk (cliqueEdges (Finset.univ.erase x)) ≤ M.eRk (M.closure J) := M.eRk_mono hJ2
      _ = M.eRk J := M.eRk_closure_eq _
      _ ≤ _ := M.eRk_le_encard _
      _ = J.card := Set.encard_coe_eq_coe_finsetCard J
  have h2 : (B ∪ (star x T' : Set (Sym2 V))).encard ≤ B'.encard := by
    rw [hB'.encard_eq_eRank, hM.eRank_eq]
    refine (Set.encard_union_le _ _).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard, card_star, hT'd]
    refine (add_le_add_left h1 _).trans ?_
    norm_cast
    rw [hc] at hJ3
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 := ⟨Fintype.card V - 1, by omega⟩
    rw [hm] at hJ3 ⊢
    simp only [Nat.add_sub_cancel] at hJ3
    have : d * (m + 1) = d * m + d := by ring
    omega
  have h3 : B' = B ∪ star x T' := Set.Finite.eq_of_subset_of_encard_le (Set.toFinite _) hBB' h2
  refine (h3 ▸ hB'.indep).subset ?_
  refine union_subset_union hIB ?_
  intro e he
  obtain ⟨y, hy, rfl⟩ := mem_star.1 he
  exact mem_star.2 ⟨y, hTT' hy, rfl⟩

end Abstract

/-! ### Symmetry, small circuits, and the obstruction to extending by one vertex -/

section Symm

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma IsSymmetricMatroid.map_iff {M : Matroid (Sym2 V)} (hM : IsSymmetricMatroid M)
    (σ : Equiv.Perm V) {F : Set (Sym2 V)} (hF : F ⊆ cliqueEdges Finset.univ) :
    M.Indep (Sym2.map σ '' F) ↔ M.Indep F := by
  have hF' : ∀ e ∈ F, ¬ e.IsDiag := fun e he => (hF he).1
  have h1 : (SimpleGraph.fromEdgeSet F).edgeSet = F := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_sdiff]
    exact ⟨fun h => h.1, fun h => ⟨h, fun h' => hF' e h (by simpa using h')⟩⟩
  have h2 : (SimpleGraph.fromEdgeSet (Sym2.map σ '' F)).edgeSet = Sym2.map σ '' F := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_sdiff]
    refine ⟨fun h => h.1, fun h => ⟨h, fun h' => ?_⟩⟩
    obtain ⟨g, hg, rfl⟩ := h
    apply hF' g hg
    induction g with | _ a b =>
    simpa using h'
  have h3 : Nonempty (SimpleGraph.fromEdgeSet F ≃g
      SimpleGraph.fromEdgeSet (Sym2.map σ '' F)) := by
    refine ⟨⟨σ, ?_⟩⟩
    intro a b
    simp only [SimpleGraph.fromEdgeSet_adj]
    have : s(σ a, σ b) ∈ Sym2.map σ '' F ↔ s(a, b) ∈ F := by
      rw [← Sym2.map_mk]
      exact (Sym2.map.injective σ.injective).mem_set_image
    rw [this]; simp
  have := hM _ _ h3
  rw [h1, h2] at this
  exact this.symm

/-- neighbours of `x` with respect to the edge set `F` -/
def nb (F : Finset (Sym2 V)) (x : V) : Finset V := Finset.univ.filter (fun y => s(x, y) ∈ F)

lemma mem_nb {F : Finset (Sym2 V)} {x y : V} : y ∈ nb F x ↔ s(x, y) ∈ F := by simp [nb]

lemma handshake (F : Finset (Sym2 V)) (hF : (F : Set (Sym2 V)) ⊆ cliqueEdges Finset.univ) :
    ∑ x, (nb F x).card = 2 * F.card := by
  classical
  have h := SimpleGraph.sum_degrees_eq_twice_card_edges
    (SimpleGraph.fromEdgeSet (F : Set (Sym2 V)))
  replace h := h.trans (c := 2 * F.card) (by
    congr 2
    ext e
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff]
    exact ⟨fun h => h.1, fun h => ⟨h, fun h' => (hF h).1 (by simpa using h')⟩⟩)
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp only [mem_nb, SimpleGraph.mem_neighborFinset, SimpleGraph.fromEdgeSet_adj]
  exact ⟨fun h => ⟨h, (mem_clique.1 (hF h)).1⟩, fun h => h.1⟩

/-- In a circuit every vertex which is touched has degree at least `d + 1`. -/
lemma IsAbstractRigidityMatroid.circuit_degree {d : ℕ} {M : Matroid (Sym2 V)}
    (hM : IsAbstractRigidityMatroid d M) (hn : d + 1 ≤ Fintype.card V)
    {C : Finset (Sym2 V)} (hC : M.IsCircuit C) {x : V} (hx : (nb C x).Nonempty) :
    d + 1 ≤ (nb C x).card := by
  by_contra hlt
  have hCE : (C : Set (Sym2 V)) ⊆ cliqueEdges Finset.univ := by
    rw [← edgeSet_top_eq, ← hM.ground_eq]; exact hC.subset_ground
  obtain ⟨y, hy⟩ := hx
  have hss : {e ∈ (C : Set (Sym2 V)) | x ∉ e} ⊂ (C : Set (Sym2 V)) :=
    ⟨fun e he => he.1, fun h => (h (mem_nb.1 hy : s(x, y) ∈ (C : Set _))).2 (by simp)⟩
  have hI := hC.ssubset_indep hss
  have h := hM.zero_ext hn hI (x := x) (T := nb C x) (by
      rintro ⟨a, b⟩ he
      obtain ⟨he1, he2⟩ := he
      obtain ⟨hab, -, -⟩ := mem_clique.1 (hCE he1)
      refine mem_clique.2 ⟨hab, ?_, ?_⟩
      · simp; rintro rfl; exact he2 (by simp)
      · simp; rintro rfl; exact he2 (by simp))
    (fun h => (mem_clique.1 (hCE (mem_nb.1 h))).1 rfl) (by omega)
  apply hC.not_indep
  refine h.subset fun e he => ?_
  by_cases hxe : x ∈ e
  · right
    obtain ⟨z, rfl⟩ := hxe
    exact mk_mem_star.2 (mem_nb.2 he)
  · exact Or.inl ⟨he, hxe⟩

/-- A circuit with as many edges as `K_{d+2}` is a copy of `K_{d+2}`. -/
lemma IsAbstractRigidityMatroid.small_circuit {d : ℕ} {M : Matroid (Sym2 V)}
    (hM : IsAbstractRigidityMatroid d M) (hn : d + 1 ≤ Fintype.card V)
    {C : Finset (Sym2 V)} (hC : M.IsCircuit C) (hcard : C.card = (d + 2).choose 2) :
    ∃ T : Finset V, T.card = d + 2 ∧ (C : Set (Sym2 V)) = cliqueEdges T := by
  have hCE : (C : Set (Sym2 V)) ⊆ cliqueEdges Finset.univ := by
    rw [← edgeSet_top_eq, ← hM.ground_eq]; exact hC.subset_ground
  let T : Finset V := Finset.univ.filter (fun x => (nb C x).Nonempty)
  have hCT : C ⊆ cliqueFin T := by
    rintro ⟨a, b⟩ he
    have he' : s(a, b) ∈ C := he
    refine mem_cliqueFin.2 (mem_clique.2 ⟨(mem_clique.1 (hCE he')).1, ?_, ?_⟩)
    · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨b, mem_nb.2 he'⟩
    · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨a, mem_nb.2 (by rw [Sym2.eq_swap]; exact he')⟩
  have hsum : T.card * (d + 1) ≤ 2 * C.card := by
    rw [← handshake C hCE, ← smul_eq_mul]
    calc T.card • (d + 1) ≤ ∑ x ∈ T, (nb C x).card :=
          Finset.card_nsmul_le_sum _ _ _ fun x hx => hM.circuit_degree hn hC (by
            simpa [T] using hx)
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h2 : 2 * (d + 2).choose 2 = (d + 2) * (d + 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (d + 2)).two_dvd
  rw [hcard, h2] at hsum
  have hT1 : T.card ≤ d + 2 := Nat.le_of_mul_le_mul_right hsum (Nat.succ_pos d)
  have hle := Finset.card_le_card hCT
  rw [card_cliqueFin, hcard] at hle
  have hT2 : d + 2 ≤ T.card := by
    by_contra hlt
    have h3 : T.card ≤ d + 1 := by omega
    have h4 := Nat.choose_le_choose 2 h3
    have h5 : (d + 2).choose 2 = (d + 1).choose 1 + (d + 1).choose 2 := Nat.choose_succ_succ _ _
    rw [Nat.choose_one_right] at h5
    omega
  have hT : T.card = d + 2 := le_antisymm hT1 hT2
  refine ⟨T, hT, ?_⟩
  rw [← coe_cliqueFin, Finset.coe_inj]
  exact Finset.eq_of_subset_of_card_le hCT (by rw [card_cliqueFin, hT, hcard])

/-- **The obstruction.** Let `D` be a circuit of a symmetric abstract `d`-rigidity matroid, `v'` a
vertex which `D` does not touch, `v` and `w` non-adjacent vertices of `D`, `w` of degree at most
`d + 1`. Delete `w` from `D` and add `v'` as a twin of `v`: the result is dependent. -/
lemma twin_dependent {d : ℕ} {M : Matroid (Sym2 V)}
    (hM : IsAbstractRigidityMatroid d M) (hsym : IsSymmetricMatroid M)
    (hn : d + 1 ≤ Fintype.card V) {D : Finset (Sym2 V)} (hD : M.IsCircuit D) {v v' w : V}
    (hv' : ∀ e ∈ D, v' ∉ e) (hvw : v ≠ w) (hadj : s(v, w) ∉ D)
    (hv : (nb D v).Nonempty) (hw : (nb D w).Nonempty) (hwd : (nb D w).card ≤ d + 1) :
    ¬ M.Indep ({e ∈ (D : Set (Sym2 V)) | w ∉ e} ∪ star v' (nb D v)) := by
  intro hI
  have hDE : (D : Set (Sym2 V)) ⊆ cliqueEdges Finset.univ := by
    rw [← edgeSet_top_eq, ← hM.ground_eq]; exact hD.subset_ground
  obtain ⟨u, hu⟩ := hv
  obtain ⟨z, hz⟩ := hw
  rw [mem_nb] at hu hz
  have hvv' : v ≠ v' := by rintro rfl; exact hv' _ hu (by simp)
  have hwv' : w ≠ v' := by rintro rfl; exact hv' _ hz (by simp)
  have hzv : z ≠ v := by rintro rfl; rw [Sym2.eq_swap] at hz; exact hadj hz
  have hzv' : z ≠ v' := by rintro rfl; exact hv' _ hz (by simp)
  have hloop : ∀ a, s(a, a) ∉ D := fun a h => (mem_clique.1 (hDE h)).1 rfl
  -- the big independent set
  have hJ := hM.zero_ext hn hI (x := w) (T := (nb D w).erase z) (by
      rintro ⟨a, b⟩ he
      have : s(a, b) ∈ cliqueEdges (Finset.univ : Finset V) ∧ w ∉ s(a, b) := by
        rcases he with he | he
        · exact ⟨hDE he.1, he.2⟩
        · obtain ⟨y, hy, hye⟩ := mem_star.1 he
          have hye : s(v', y) = s(a, b) := hye
          rw [← hye]
          rw [mem_nb] at hy
          refine ⟨mem_clique.2 ⟨?_, by simp, by simp⟩, ?_⟩
          · rintro rfl; exact hv' _ hy (by simp)
          · simp only [Sym2.mem_iff, not_or]
            refine ⟨hwv', ?_⟩
            rintro rfl; exact hadj hy
      obtain ⟨h1, h2⟩ := this
      simp only [Sym2.mem_iff, not_or] at h2
      exact mem_clique.2 ⟨(mem_clique.1 h1).1, by simpa using fun h => h2.1 h.symm,
        by simpa using fun h => h2.2 h.symm⟩)
    (fun h => hloop w (mem_nb.1 (Finset.mem_of_mem_erase h)))
    (by rw [Finset.card_erase_of_mem (mem_nb.2 hz)]; omega)
  set I' := ({e ∈ (D : Set (Sym2 V)) | w ∉ e} ∪ star v' (nb D v)) ∪
    (star w ((nb D w).erase z) : Set (Sym2 V)) with hI'
  have hDI : (D : Set (Sym2 V)) ⊆ insert s(w, z) I' := by
    intro e he
    by_cases hwe : w ∈ e
    · obtain ⟨y, rfl⟩ := hwe
      by_cases hyz : y = z
      · subst hyz; exact Or.inl rfl
      · right; right
        exact mk_mem_star.2 (Finset.mem_erase.2 ⟨hyz, mem_nb.2 he⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨he, hwe⟩))
  -- the image of `D`
  let σ : Equiv.Perm V := Equiv.swap v v'
  have hσD : ¬ M.Indep (Sym2.map σ '' (D : Set (Sym2 V))) := by
    rw [hsym.map_iff σ hDE]; exact hD.not_indep
  have hσI : Sym2.map σ '' (D : Set (Sym2 V)) ⊆ insert s(w, z) I' := by
    rintro _ ⟨e, he, rfl⟩
    by_cases hve : v ∈ e
    · obtain ⟨y, rfl⟩ := hve
      have hyv : y ≠ v := by rintro rfl; exact hloop _ he
      have hyv' : y ≠ v' := by rintro rfl; exact hv' _ he (by simp)
      right; left; right
      rw [Sym2.map_mk]
      simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hyv hyv']
      exact mk_mem_star.2 (mem_nb.2 he)
    · have : Sym2.map σ e = e := by
        have h2 := hv' e he
        induction e with | _ a b =>
        simp only [Sym2.mem_iff, not_or] at hve h2
        rw [Sym2.map_mk]
        simp only [σ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hve.1) (Ne.symm h2.1),
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hve.2) (Ne.symm h2.2)]
      rw [this]; exact hDI he
  have hσE : Sym2.map σ '' (D : Set (Sym2 V)) ⊆ M.E := by
    refine hσI.trans (insert_subset ?_ hJ.subset_ground)
    exact hD.subset_ground hz
  obtain ⟨C, hCσ, hC⟩ := (Matroid.Dep.exists_isCircuit_subset ⟨hσD, hσE⟩)
  have e1 := hC.eq_fundCircuit_of_subset hJ (hCσ.trans hσI)
  have e2 := hD.eq_fundCircuit_of_subset hJ hDI
  have : s(v, u) ∈ Sym2.map σ '' (D : Set (Sym2 V)) := hCσ (by rw [e1, ← e2]; exact hu)
  obtain ⟨g, hg, hgu⟩ := this
  apply hv' g hg
  have : v ∈ Sym2.map σ g := by rw [hgu]; simp
  rw [Sym2.mem_map] at this
  obtain ⟨a, ha, hav⟩ := this
  have : a = v' := by
    apply σ.injective
    rw [hav]; simp [σ]
  exact this ▸ ha

end Symm

/-! ### The generic rigidity matroid, in terms of equilibrium stresses -/

section Generic

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Fintype V] {κ : Type} [DecidableEq κ] [Fintype κ]

/-- `c` is an equilibrium stress of the points `p` (homogeneous coordinates, indexed by `κ`),
supported on `F` (and on loops). -/
def IsStress (p : V → κ → ℚ) (F : Set (Sym2 V)) (c : Sym2 V → ℚ) : Prop :=
  (∀ e, c e ≠ 0 → e ∈ F ∨ e.IsDiag) ∧ ∀ x k, ∑ y, c s(x, y) * p y k = 0

/-- `F` is stress-free (independent) at `p`. -/
def PI (p : V → κ → ℚ) (F : Set (Sym2 V)) : Prop := ∀ c, IsStress p F c → c = 0

lemma PI.mono {p : V → κ → ℚ} {F G : Set (Sym2 V)} (h : PI p G) (hFG : F ⊆ G) : PI p F :=
  fun c hc => h c ⟨fun e he => (hc.1 e he).imp_left (fun h => hFG h), hc.2⟩

/-- The row vector of an edge (or loop). -/
def vec (p : V → κ → ℚ) (e : Sym2 V) : V × κ → ℚ :=
  fun xk => ∑ y, if s(xk.1, y) = e then p y xk.2 else 0

lemma sum_vec (p : V → κ → ℚ) (c : Sym2 V → ℚ) (x : V) (k : κ) :
    ∑ e, c e * vec p e (x, k) = ∑ y, c s(x, y) * p y k := by
  simp only [vec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp

lemma PI_iff_linearIndepOn (p : V → κ → ℚ) (F : Set (Sym2 V)) :
    PI p F ↔ LinearIndepOn ℚ (vec p) (F ∪ {e | e.IsDiag}) := by
  rw [linearIndepOn_iff]
  have key : ∀ l : Sym2 V →₀ ℚ, Finsupp.linearCombination ℚ (vec p) l = 0 ↔
      ∀ x k, ∑ y, l s(x, y) * p y k = 0 := by
    intro l
    rw [funext_iff, Prod.forall]
    refine forall_congr' fun x => forall_congr' fun k => ?_
    rw [← sum_vec p l x k, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  constructor
  · intro h l hl h0
    have := h l ⟨fun e he => (Finsupp.mem_supported ℚ l).1 hl (by simpa using he), (key l).1 h0⟩
    ext e; simp [this]
  · intro h c hc
    have := h (Finsupp.equivFunOnFinite.symm c)
      ((Finsupp.mem_supported ℚ _).2 fun e he => hc.1 e (by simpa using he))
      ((key _).2 (by simpa using hc.2))
    ext e
    have := DFunLike.congr_fun this e
    simpa using this

/-- augmentation -/
lemma PI.aug {p : V → κ → ℚ} {I J : Set (Sym2 V)} (hI : PI p I) (hJ : PI p J)
    (hId : ∀ e ∈ I, ¬ e.IsDiag) (hJd : ∀ e ∈ J, ¬ e.IsDiag) (hlt : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧ PI p (insert e I) := by
  classical
  by_contra hcon
  push Not at hcon
  rw [PI_iff_linearIndepOn] at hI hJ
  have h1 : (vec p '' (J ∪ {e | e.IsDiag})) ⊆
      (Submodule.span ℚ (vec p '' (I ∪ {e | e.IsDiag})) : Set _) := by
    rintro _ ⟨e, he, rfl⟩
    by_cases heI : e ∈ I ∪ {e | e.IsDiag}
    · exact Submodule.subset_span ⟨e, heI, rfl⟩
    · have heJ : e ∈ J := he.resolve_right fun h => heI (Or.inr h)
      have h2 := hcon e heJ fun h => heI (Or.inl h)
      rw [PI_iff_linearIndepOn, Set.insert_union, linearIndepOn_insert heI] at h2
      push Not at h2
      exact h2 hI
  have h2 : ∀ s : Set (Sym2 V), LinearIndepOn ℚ (vec p) s →
      Module.finrank ℚ (Submodule.span ℚ (vec p '' s)) = s.ncard := by
    intro s hs
    have := finrank_span_eq_card (R := ℚ) (b := fun e : s => vec p e) hs
    rw [Set.image_eq_range, this, ← Nat.card_eq_fintype_card]
    rfl
  have h3 := Submodule.finrank_mono (Submodule.span_le.2 h1)
  rw [h2 _ hI, h2 _ hJ] at h3
  rw [Set.ncard_union_eq (Set.disjoint_left.2 fun e he => hId e he), Set.ncard_union_eq (Set.disjoint_left.2 fun e he => hJd e he)]
    at h3
  omega

/-- Generic independence: independent for some position of the points. -/
def GI (κ : Type) [Fintype κ] (F : Set (Sym2 V)) : Prop := ∃ p : V → κ → ℚ, PI p F

lemma GI.mono {F G : Set (Sym2 V)} (h : GI κ G) (hFG : F ⊆ G) : GI κ F := by
  obtain ⟨p, hp⟩ := h; exact ⟨p, hp.mono hFG⟩

open Matrix in
/-- There is one position of the points at which everything generically independent is
independent. -/
lemma exists_generic : ∃ p : V → κ → ℚ, ∀ F : Set (Sym2 V), GI κ F → PI p F := by
  classical
  -- a Gram matrix over any commutative ring
  let A : ∀ (R : Type) [CommRing R], (V × κ → R) → Set (Sym2 V) →
      Matrix (Sym2 V) (V × κ) R := fun R _ X F e xk =>
    if e ∈ F ∪ {e | e.IsDiag} then ∑ y, if s(xk.1, y) = e then X (y, xk.2) else 0 else 0
  let G : ∀ (R : Type) [CommRing R], (V × κ → R) → Set (Sym2 V) →
      Matrix (Sym2 V) (Sym2 V) R := fun R _ X F =>
    A R X F * (A R X F)ᵀ + Matrix.diagonal fun e => if e ∈ F ∪ {e | e.IsDiag} then 0 else 1
  have hA : ∀ (p : V → κ → ℚ) F e xk, A ℚ (fun yk => p yk.1 yk.2) F e xk =
      if e ∈ F ∪ {e | e.IsDiag} then vec p e xk else 0 := fun p F e xk => rfl
  have h1 : ∀ (p : V → κ → ℚ) F, PI p F ↔ (G ℚ (fun yk => p yk.1 yk.2) F).det ≠ 0 := by
    intro p F
    have hvA : ∀ c : Sym2 V → ℚ, (∀ e, c e ≠ 0 → e ∈ F ∨ e.IsDiag) → ∀ x k,
        (c ᵥ* A ℚ (fun yk => p yk.1 yk.2) F) (x, k) = ∑ y, c s(x, y) * p y k := by
      intro c hc x k
      rw [← sum_vec]
      simp only [Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hA]
      by_cases he : c e = 0
      · simp [he]
      · rw [ite_eq_left (show e ∈ F ∪ {e | e.IsDiag} from hc e he)]
    rw [Ne, ← Matrix.exists_vecMul_eq_zero_iff, not_exists]
    constructor
    · rintro h c ⟨hc0, hc⟩
      apply hc0
      set B := A ℚ (fun yk => p yk.1 yk.2) F with hB
      have e1 : (c ᵥ* B) ⬝ᵥ (c ᵥ* B) +
          ∑ e, (if e ∈ F ∪ {e | e.IsDiag} then 0 else 1) * (c e * c e) = 0 := by
        have : (c ᵥ* G ℚ (fun yk => p yk.1 yk.2) F) ⬝ᵥ c = (c ᵥ* B) ⬝ᵥ (c ᵥ* B) +
            ∑ e, (if e ∈ F ∪ {e | e.IsDiag} then 0 else 1) * (c e * c e) := by
          simp only [G, ← hB, Matrix.vecMul_add, add_dotProduct]
          congr 1
          · rw [← Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
          · simp only [Matrix.vecMul_diagonal, dotProduct]
            refine Finset.sum_congr rfl fun e _ => ?_
            ring
        rw [← this, hc]; simp
      have n1 : 0 ≤ (c ᵥ* B) ⬝ᵥ (c ᵥ* B) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have n2 : ∀ e ∈ Finset.univ, 0 ≤
          (if e ∈ F ∪ {e | e.IsDiag} then (0 : ℚ) else 1) * (c e * c e) := by
        intro e _
        split_ifs
        · simp
        · simpa using mul_self_nonneg (c e)
      have n3 := Finset.sum_nonneg n2
      have z1 : (c ᵥ* B) ⬝ᵥ (c ᵥ* B) = 0 := by linarith
      have z2 : ∑ e, (if e ∈ F ∪ {e | e.IsDiag} then (0 : ℚ) else 1) * (c e * c e) = 0 := by
        linarith
      rw [dotProduct_self_eq_zero] at z1
      rw [Finset.sum_eq_zero_iff_of_nonneg n2] at z2
      have hs : ∀ e, c e ≠ 0 → e ∈ F ∨ e.IsDiag := by
        intro e he
        by_contra hcon
        have := z2 e (Finset.mem_univ e)
        rw [ite_eq_right (show ¬ e ∈ F ∪ {e | e.IsDiag} from hcon)] at this
        apply he; simpa using this
      apply h c ⟨hs, fun x k => ?_⟩
      rw [← hvA c hs, z1]; rfl
    · intro h c hc
      by_contra hc0
      apply h c ⟨hc0, ?_⟩
      have z1 : c ᵥ* A ℚ (fun yk => p yk.1 yk.2) F = 0 := by
        ext ⟨x, k⟩; rw [hvA c hc.1, hc.2]; rfl
      simp only [G, Matrix.vecMul_add]
      rw [← Matrix.vecMul_vecMul, z1]
      ext e
      simp only [Matrix.zero_vecMul, Pi.add_apply, Pi.zero_apply, Matrix.vecMul_diagonal, zero_add]
      by_cases he : c e = 0
      · simp [he]
      · rw [ite_eq_left (show e ∈ F ∪ {e | e.IsDiag} from hc.1 e he)]; simp
  -- the polynomial
  let P : Set (Sym2 V) → MvPolynomial (V × κ) ℚ := fun F =>
    (G (MvPolynomial (V × κ) ℚ) MvPolynomial.X F).det
  have hP : ∀ (p : V → κ → ℚ) F, MvPolynomial.eval (fun yk => p yk.1 yk.2) (P F) =
      (G ℚ (fun yk => p yk.1 yk.2) F).det := by
    intro p F
    have hAA : (A (MvPolynomial (V × κ) ℚ) MvPolynomial.X F).map
        (MvPolynomial.eval (fun yk : V × κ => p yk.1 yk.2)) = A ℚ (fun yk => p yk.1 yk.2) F := by
      ext e xk
      rw [Matrix.map_apply]
      change (MvPolynomial.eval _) (if _ then _ else _) = if _ then _ else _
      split_ifs
      · rw [map_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> simp
      · exact map_zero _
    simp only [P, RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    simp only [G]
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.transpose_map, hAA]
    congr 1
    ext e f
    simp only [Matrix.map_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  let S : Finset (Set (Sym2 V)) := Finset.univ.filter fun F => GI κ F
  have hS : ∏ F ∈ S, P F ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun F hF h0 => ?_
    obtain ⟨p, hp⟩ := (Finset.mem_filter.1 hF).2
    apply (h1 p F).1 hp
    rw [← hP, h0, map_zero]
  obtain ⟨q, hq⟩ : ∃ q : V × κ → ℚ, MvPolynomial.eval q (∏ F ∈ S, P F) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hS (MvPolynomial.funext fun q => by rw [hcon q, map_zero])
  refine ⟨fun y k => q (y, k), fun F hF => ?_⟩
  rw [h1]
  refine (hP (fun y k => q (y, k)) F) ▸ ?_
  rw [map_prod, Finset.prod_ne_zero_iff] at hq
  exact hq F (Finset.mem_filter.2 ⟨Finset.mem_univ _, hF⟩)

/-! ### Operations which preserve generic independence -/

/-- transport along a bijection of the vertex sets -/
lemma GI.map {V' : Type} [DecidableEq V'] [Fintype V'] {F : Set (Sym2 V)} (h : GI κ F)
    (φ : V ≃ V') : GI κ (Sym2.map φ '' F) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨fun x => p (φ.symm x), fun c hc => ?_⟩
  have := hp (fun e => c (Sym2.map φ e)) ⟨?_, ?_⟩
  · ext e
    have h1 := congrFun this (Sym2.map φ.symm e)
    simp only [Sym2.map_map] at h1
    have h2 : (φ ∘ φ.symm : V' → V') = id := by ext; simp
    rw [h2, Sym2.map_id] at h1
    exact h1
  · intro e he
    rcases hc.1 _ he with ⟨g, hg, hge⟩ | h
    · left
      rwa [← Sym2.map.injective φ.injective hge]
    · right
      induction e with | _ a b =>
      simpa using h
  · intro x k
    have := hc.2 (φ x) k
    rw [← Equiv.sum_comp φ] at this
    simpa using this

/-- Any at most `|κ|` vertices carry a generically independent complete graph. -/
lemma GI_clique {T : Finset V} (hT : T.card ≤ Fintype.card κ) (hκ : 0 < Fintype.card κ) :
    GI κ (cliqueEdges T) := by
  classical
  obtain ⟨g⟩ : Nonempty (T ↪ κ) := Function.Embedding.nonempty_of_card_le (by simpa using hT)
  obtain ⟨k0⟩ : Nonempty κ := Fintype.card_pos_iff.1 hκ
  refine ⟨fun i k => if h : i ∈ T then (if g ⟨i, h⟩ = k then 1 else 0) else 1, fun c hc => ?_⟩
  have hzero : ∀ x y, (x ∈ T → y ∉ T) → x ≠ y → c s(x, y) = 0 := by
    intro x y hxy hne
    by_contra h
    rcases hc.1 _ h with h | h
    · exact hxy (mem_clique.1 h).2.1 (mem_clique.1 h).2.2
    · exact hne (by simpa using h)
  ext e
  induction e with | _ x y =>
  change c s(x, y) = 0
  by_cases hx : x ∈ T
  · by_cases hy : y ∈ T
    · have := hc.2 x (g ⟨y, hy⟩)
      rw [Finset.sum_eq_single y] at this
      · simpa [hy] using this
      · intro z _ hzy
        by_cases hz : z ∈ T
        · have : g ⟨z, hz⟩ ≠ g ⟨y, hy⟩ := fun h => hzy (by simpa using g.injective h)
          simp [hz, this]
        · rw [hzero x z (fun _ => hz) (by rintro rfl; exact hz hx)]; simp
      · simp
    · exact hzero x y (fun _ => hy) (by rintro rfl; exact hy hx)
  · by_cases hxy : x = y
    · subst hxy
      have := hc.2 x k0
      rw [Finset.sum_eq_single x] at this
      · simpa [hx] using this
      · intro z _ hz
        rw [hzero x z (fun h => absurd h hx) hz.symm]; simp
      · simp
    · exact hzero x y (fun h => absurd h hx) hxy

/-- the rank-one stress `(x, y) ↦ l x * l y` -/
def sq (l : V → ℚ) : Sym2 V → ℚ := Sym2.lift ⟨fun x y => l x * l y, fun _ _ => mul_comm _ _⟩

lemma sq_mk (l : V → ℚ) (x y : V) : sq l s(x, y) = l x * l y := rfl

lemma sq_stress {p : V → κ → ℚ} {T : Finset V} {l : V → ℚ} (hl : ∀ x, x ∉ T → l x = 0)
    (h : ∀ k, ∑ y, l y * p y k = 0) : IsStress p (cliqueEdges T) (sq l) := by
  constructor
  · intro e he
    induction e with | _ x y =>
    rw [sq_mk] at he
    by_cases hxy : x = y
    · right; simp [hxy]
    · left
      refine mem_clique.2 ⟨hxy, ?_, ?_⟩
      · by_contra hx; exact he (by simp [hl x hx])
      · by_contra hx; exact he (by simp [hl y hx])
  · intro x k
    simp only [sq_mk, mul_assoc]
    rw [← Finset.mul_sum, h k, mul_zero]

/-- independence of the clique on `T` forces linear independence of the points in `T` -/
lemma PI.linInd {p : V → κ → ℚ} {T : Finset V} (h : PI p (cliqueEdges T)) {l : V → ℚ}
    (hl : ∀ x, x ∉ T → l x = 0) (h0 : ∀ k, ∑ y, l y * p y k = 0) : l = 0 := by
  have := h _ (sq_stress hl h0)
  ext x
  have := congrFun this s(x, x)
  rw [sq_mk] at this
  simpa using this

/-- cliques with `|κ| + 1` vertices are dependent -/
lemma not_GI_clique {T : Finset V} (hT : Fintype.card κ < T.card) : ¬ GI κ (cliqueEdges T) := by
  rintro ⟨p, hp⟩
  have hli : ¬ LinearIndependent ℚ (fun i : T => p i) := by
    intro h
    have := h.fintype_card_le_finrank
    simp at this
    omega
  rw [Fintype.not_linearIndependent_iff] at hli
  obtain ⟨g, hg, i, hi⟩ := hli
  have := hp.linInd (l := fun x => if h : x ∈ T then g ⟨x, h⟩ else 0)
    (fun x hx => by simp [hx]) (fun k => by
      have h1 := congrFun hg k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
      refine Eq.trans ?_ h1
      rw [← Finset.sum_subset (Finset.subset_univ T) (fun x _ hx => by simp [hx]),
        ← Finset.sum_attach T]
      exact Finset.sum_congr rfl fun x _ => by simp)
  have := congrFun this i
  simp at this
  exact hi this

/-- 0-extension -/
lemma GI.zero_ext {F : Set (Sym2 V)} (h : GI κ F) {x : V}
    (hFx : ∀ e ∈ F, x ∉ e) {T : Finset V} (hxT : x ∉ T) (hT : T.card + 1 ≤ Fintype.card κ) :
    GI κ (F ∪ star x T) := by
  classical
  obtain ⟨p, hp⟩ := exists_generic (V := V) (κ := κ)
  refine ⟨p, fun c hc => ?_⟩
  have hK := hp _ (GI_clique (κ := κ) (T := insert x T)
    (by rwa [Finset.card_insert_of_notMem hxT]) (by omega))
  have h1 : (fun y => c s(x, y)) = 0 := by
    refine hK.linInd (fun y hy => ?_) (hc.2 x)
    simp only [Finset.mem_insert, not_or] at hy
    by_contra hne
    rcases hc.1 _ hne with (h | h) | h
    · exact hFx _ h (by simp)
    · exact hy.2 (mk_mem_star.1 h)
    · exact hy.1 (by simpa using Eq.symm (by simpa using h))
  refine hp F h c ⟨fun e he => ?_, hc.2⟩
  rcases hc.1 e he with (h | h) | h
  · exact Or.inl h
  · obtain ⟨y, -, rfl⟩ := mem_star.1 h
    exact absurd (congrFun h1 y) he
  · exact Or.inr h

/-- 1-extension (in the plane) -/
lemma GI.one_ext {F : Set (Sym2 V)} {x a b z : V}
    (hκ : Fintype.card κ = 3) (hFx : ∀ e ∈ F, x ∉ e) (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxz : x ≠ z) (habF : s(a, b) ∉ F)
    (h : GI κ (insert s(a, b) F)) : GI κ (F ∪ star x {a, b, z}) := by
  classical
  obtain ⟨p, hp⟩ := exists_generic (V := V) (κ := κ)
  have hK := hp _ (GI_clique (κ := κ) (T := {a, b, z})
    (by rw [Finset.card_eq_three.2 ⟨a, b, z, hab, haz, hbz, rfl⟩, hκ]) (by omega))
  let q : V → κ → ℚ := fun y k => if y = x then p a k + p b k else p y k
  refine ⟨q, fun c hc => ?_⟩
  have hqx : ∀ k, q x k = p a k + p b k := fun k => by simp [q]
  have hq : ∀ y, y ≠ x → ∀ k, q y k = p y k := fun y hy k => by simp [q, hy]
  have hcx : ∀ y, y ≠ x → y ≠ a → y ≠ b → y ≠ z → c s(x, y) = 0 := by
    intro y h1 h2 h3 h4
    by_contra hne
    rcases hc.1 _ hne with (h | h) | h
    · exact hFx _ h (by simp)
    · have := mk_mem_star.1 h
      simp [h2, h3, h4] at this
    · exact h1 (by simpa using Eq.symm (by simpa using h))
  -- split off the term of `x`
  have split : ∀ (f : V → ℚ) (k : κ), ∑ y, f y * q y k =
      f x * (p a k + p b k) + ∑ y ∈ Finset.univ.erase x, f y * p y k := by
    intro f k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hqx]
    congr 1
    exact Finset.sum_congr rfl fun y hy => by rw [hq y (Finset.ne_of_mem_erase hy)]
  have hpt : ∀ (t : ℚ) (w : V) (hw : w ≠ x) (k : κ),
      ∑ y ∈ Finset.univ.erase x, (if y = w then t else 0) * p y k = t * p w k := by
    intro t w hw k
    rw [Finset.sum_eq_single w]
    · simp
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_erase.2 ⟨hw, Finset.mem_univ _⟩) h
  have hrow := hK.linInd (l := fun y => (if y = x then 0 else c s(x, y)) +
      (if y = a then c s(x, x) else 0) + (if y = b then c s(x, x) else 0)) (by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      by_cases hyx : y = x
      · simp [hyx, hxa, hxb]
      · simp [hyx, hy, hcx y hyx hy.1 hy.2.1 hy.2.2]) (by
      intro k
      have h1 := hc.2 x k
      rw [split] at h1
      refine Eq.trans ?_ h1
      simp only [add_mul, Finset.sum_add_distrib]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
        ← Finset.add_sum_erase _ (fun y => (if y = a then c s(x, x) else 0) * p y k)
          (Finset.mem_univ x),
        ← Finset.add_sum_erase _ (fun y => (if y = b then c s(x, x) else 0) * p y k)
          (Finset.mem_univ x), hpt _ a hxa.symm, hpt _ b hxb.symm]
      have : ∑ y ∈ Finset.univ.erase x, (if y = x then 0 else c s(x, y)) * p y k =
          ∑ y ∈ Finset.univ.erase x, c s(x, y) * p y k :=
        Finset.sum_congr rfl fun y hy => by simp [Finset.ne_of_mem_erase hy]
      rw [this]
      simp [hxa, hxb]
      ring)
  have ha := congrFun hrow a
  have hb := congrFun hrow b
  have hz := congrFun hrow z
  simp [hxa.symm, hab] at ha
  simp [hxb.symm, hab.symm] at hb
  simp [hxz.symm, haz.symm, hbz.symm] at hz
  set s := c s(x, a) with hs
  have hsx : c s(x, x) = - s := by linarith
  have hsb : c s(x, b) = s := by linarith
  let c' : Sym2 V → ℚ := fun e => if x ∈ e then 0 else
    c e + if e = s(a, b) ∨ e = s(a, a) ∨ e = s(b, b) then s else 0
  have hc' : c' = 0 := by
    refine hp _ h c' ⟨?_, ?_⟩
    · intro e he
      simp only [c'] at he
      split_ifs at he with h1 h2
      · exact absurd rfl he
      · rcases h2 with h2 | h2 | h2
        · exact Or.inl (Or.inl h2)
        · right; simp [h2]
        · right; simp [h2]
      · rw [add_zero] at he
        rcases hc.1 e he with (h | h) | h
        · exact Or.inl (Or.inr h)
        · obtain ⟨y, -, rfl⟩ := mem_star.1 h
          exact absurd (by simp) h1
        · exact Or.inr h
    · intro i k
      by_cases hi : i = x
      · subst hi; simp [c']
      · have h1 := hc.2 i k
        rw [split] at h1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
        have h2 : c' s(i, x) = 0 := by simp [c']
        rw [h2, zero_mul, zero_add]
        have h3 : ∀ y ∈ Finset.univ.erase x, c' s(i, y) * p y k = c s(i, y) * p y k +
            ((if y = a then (if i = a ∨ i = b then s else 0) else 0) * p y k +
             (if y = b then (if i = a ∨ i = b then s else 0) else 0) * p y k) := by
          intro y hy
          have hyx := Finset.ne_of_mem_erase hy
          have : x ∉ s(i, y) := by simp [Ne.symm hi, Ne.symm hyx]
          simp only [c', this, ite_false]
          by_cases hya : y = a
          · subst hya
            by_cases hia : i = y
            · subst hia; simp [hab]; ring
            · by_cases hib : i = b
              · subst hib; simp [hab, hab.symm]; ring
              · simp [hia, hib, hab]
          · by_cases hyb : y = b
            · subst hyb
              by_cases hia : i = a
              · subst hia; simp [hab.symm]; ring
              · by_cases hib : i = y
                · subst hib; simp [hab, hab.symm]; ring
                · simp [hia, hib, hab.symm]
            · simp [hya, hyb]
        refine Eq.trans ?_ h1
        rw [Finset.sum_congr rfl h3, Finset.sum_add_distrib, Finset.sum_add_distrib,
          hpt _ a hxa.symm, hpt _ b hxb.symm]
        have h4 : c s(i, x) = if i = a ∨ i = b then s else 0 := by
          rw [Sym2.eq_swap]
          by_cases hia : i = a
          · simp [hia, hs]
          · by_cases hib : i = b
            · simp [hib, hsb]
            · by_cases hiz : i = z
              · simp [hiz, haz.symm, hbz.symm, hz]
              · simp [hia, hib, hcx i hi hia hib hiz]
        rw [h4]; ring
  have hs0 : s = 0 := by
    have h1 := congrFun hc' s(a, b)
    have h2 : x ∉ s(a, b) := by simp [hxa, hxb]
    have h3 : c s(a, b) = 0 := by
      by_contra hne
      rcases hc.1 _ hne with (h | h) | h
      · exact habF h
      · obtain ⟨y, -, h⟩ := mem_star.1 h
        exact h2 (h ▸ by simp)
      · exact hab (by simpa using h)
    simp only [c', h2, ite_false, h3, true_or, ite_true, zero_add] at h1
    exact h1
  ext e
  by_cases hxe : x ∈ e
  · obtain ⟨y, rfl⟩ := hxe
    change c s(x, y) = 0
    by_cases h1 : y = x
    · rw [h1, hsx, hs0, neg_zero]
    by_cases h2 : y = a
    · rw [h2, ← hs, hs0]
    by_cases h3 : y = b
    · rw [h3, hsb, hs0]
    by_cases h4 : y = z
    · rw [h4, hz]
    · exact hcx y h1 h2 h3 h4
  · have := congrFun hc' e
    simpa [c', hxe, hs0] using this

end Generic

/-! ### Laman's theorem (sufficiency of the count) -/

section Laman

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Fintype V] {κ : Type} [DecidableEq κ] [Fintype κ]

/-- number of edges of `H` induced by `Y` -/
def ind (H : Finset (Sym2 V)) (Y : Finset V) : ℕ := (H ∩ cliqueFin Y).card

/-- the count `|E(Y)| ≤ 2|Y| - 3` -/
def Sparse (H : Finset (Sym2 V)) : Prop := ∀ Y : Finset V, 2 ≤ Y.card → ind H Y + 3 ≤ 2 * Y.card

lemma ind_mono {H H' : Finset (Sym2 V)} (h : H ⊆ H') (Y : Finset V) : ind H Y ≤ ind H' Y :=
  Finset.card_le_card (Finset.inter_subset_inter_right h)

lemma ind_super (H : Finset (Sym2 V)) (Y Z : Finset V) :
    ind H Y + ind H Z ≤ ind H (Y ∪ Z) + ind H (Y ∩ Z) := by
  unfold ind
  rw [← Finset.card_union_add_card_inter]
  apply add_le_add
  · apply Finset.card_le_card
    intro e he
    simp only [Finset.mem_union, Finset.mem_inter, mem_cliqueFin] at he ⊢
    rcases he with he | he
    · exact ⟨he.1, clique_mono Finset.subset_union_left he.2⟩
    · exact ⟨he.1, clique_mono Finset.subset_union_right he.2⟩
  · apply Finset.card_le_card
    rintro ⟨a, b⟩ he
    change s(a, b) ∈ _ at he
    change s(a, b) ∈ _
    simp only [Finset.mem_inter, mem_cliqueFin, mem_clique] at he ⊢
    tauto

lemma ind_le_choose (H : Finset (Sym2 V)) (Y : Finset V) : ind H Y ≤ Y.card.choose 2 := by
  rw [← card_cliqueFin]; exact Finset.card_le_card Finset.inter_subset_right

/-- the edges avoiding `x` -/
def del (H : Finset (Sym2 V)) (x : V) : Finset (Sym2 V) := H.filter (fun e => x ∉ e)

lemma eq_del_union_star (H : Finset (Sym2 V)) (x : V) :
    (H : Set (Sym2 V)) = (del H x : Set (Sym2 V)) ∪ star x (nb H x) := by
  ext e
  constructor
  · intro he
    by_cases hx : x ∈ e
    · obtain ⟨y, rfl⟩ := hx
      exact Or.inr (mk_mem_star.2 (mem_nb.2 he))
    · exact Or.inl (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨he, hx⟩))
  · rintro (h | h)
    · exact (Finset.mem_filter.1 h).1
    · obtain ⟨y, hy, rfl⟩ := mem_star.1 h
      exact mem_nb.1 hy

lemma tight_of {H : Finset (Sym2 V)} (hH : Sparse H) {x a b : V} (hab : a ≠ b) (hxa : x ≠ a)
    (hxb : x ≠ b) (hx : ∀ e ∈ H, x ∉ e) (h : ¬ (s(a, b) ∉ H ∧ Sparse (insert s(a, b) H))) :
    ∃ Y : Finset V, a ∈ Y ∧ b ∈ Y ∧ x ∉ Y ∧ 2 * Y.card ≤ ind H Y + 3 := by
  by_cases h1 : s(a, b) ∈ H
  · refine ⟨{a, b}, by simp, by simp, by simp [hxa, hxb], ?_⟩
    have : 1 ≤ ind H {a, b} :=
      Finset.card_pos.2 ⟨s(a, b), Finset.mem_inter.2 ⟨h1, mem_cliqueFin.2
        (mem_clique.2 ⟨hab, by simp, by simp⟩)⟩⟩
    rw [Finset.card_pair hab]; omega
  · have h2 : ¬ Sparse (insert s(a, b) H) := fun h' => h ⟨h1, h'⟩
    unfold Sparse at h2
    push Not at h2
    obtain ⟨Y, hY, hlt⟩ := h2
    have h3 := hH Y hY
    have hmem : a ∈ Y ∧ b ∈ Y := by
      by_contra hcon
      have : ind (insert s(a, b) H) Y = ind H Y := by
        unfold ind
        congr 1
        rw [Finset.insert_inter_of_notMem]
        rw [mem_cliqueFin, mem_clique]; tauto
      omega
    have h4 : ind (insert s(a, b) H) Y ≤ ind H Y + 1 := by
      unfold ind
      refine (Finset.card_le_card (t := insert s(a, b) (H ∩ cliqueFin Y)) ?_).trans
        (Finset.card_insert_le _ _)
      intro e he
      simp only [Finset.mem_inter, Finset.mem_insert] at he ⊢
      tauto
    refine ⟨Y.erase x, by simp [hxa.symm, hmem], by simp [hxb.symm, hmem], by simp, ?_⟩
    have h5 : ind H Y ≤ ind H (Y.erase x) := by
      apply Finset.card_le_card
      rintro ⟨u, v⟩ he
      change s(u, v) ∈ _ at he
      change s(u, v) ∈ _
      simp only [Finset.mem_inter, mem_cliqueFin, mem_clique, Finset.mem_erase] at he ⊢
      have := hx _ he.1
      simp only [Sym2.mem_iff, not_or] at this
      exact ⟨he.1, he.2.1, ⟨Ne.symm this.1, he.2.2.1⟩, ⟨Ne.symm this.2, he.2.2.2⟩⟩
    have h6 : (Y.erase x).card ≤ Y.card := Finset.card_le_card (Finset.erase_subset _ _)
    omega

/-- Sufficiency in Laman's theorem. -/
theorem laman (hκ : Fintype.card κ = 3) : ∀ k, ∀ X : Finset V, X.card = k →
    ∀ H : Finset (Sym2 V), H ⊆ cliqueFin X → Sparse H → GI κ (H : Set (Sym2 V)) := by
  intro k
  induction k with
  | zero =>
    intro X hX H hH _
    refine (GI_clique (κ := κ) (T := X) (by omega) (by omega)).mono ?_
    rw [← coe_cliqueFin]; exact_mod_cast hH
  | succ k ih =>
    intro X hX H hH hs
    by_cases hk : X.card ≤ 3
    · refine (GI_clique (κ := κ) (T := X) (by omega) (by omega)).mono ?_
      rw [← coe_cliqueFin]; exact_mod_cast hH
    push Not at hk
    -- a vertex of degree at most three
    obtain ⟨x, hxX, hx3⟩ : ∃ x ∈ X, (nb H x).card ≤ 3 := by
      by_contra hcon
      push Not at hcon
      have h1 : X.card * 4 ≤ ∑ x ∈ X, (nb H x).card := by
        rw [← smul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ fun x hx => hcon x hx
      have h2 : ∑ x ∈ X, (nb H x).card ≤ ∑ x, (nb H x).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [handshake H (by
        intro e he
        exact clique_mono (Finset.subset_univ _) (mem_cliqueFin.1 (hH he)))] at h2
      have h3 := hs X (by omega)
      have h4 : ind H X = H.card := by
        unfold ind; rw [Finset.inter_eq_left.2 hH]
      omega
    have hloop : x ∉ nb H x := fun h =>
      (mem_clique.1 (mem_cliqueFin.1 (hH (mem_nb.1 h)))).1 rfl
    have hcard : (X.erase x).card = k := by rw [Finset.card_erase_of_mem hxX, hX]; rfl
    have hdx : ∀ e ∈ del H x, x ∉ e := fun e he => (Finset.mem_filter.1 he).2
    have hdH : del H x ⊆ H := Finset.filter_subset _ _
    have hdX : del H x ⊆ cliqueFin (X.erase x) := by
      rintro ⟨a, b⟩ he
      have h1 := hdx _ he
      have h2 := mem_clique.1 (mem_cliqueFin.1 (hH (hdH he)))
      change x ∉ s(a, b) at h1
      simp only [Sym2.mem_iff, not_or] at h1
      exact mem_cliqueFin.2 (mem_clique.2 ⟨h2.1, Finset.mem_erase.2 ⟨Ne.symm h1.1, h2.2.1⟩,
        Finset.mem_erase.2 ⟨Ne.symm h1.2, h2.2.2⟩⟩)
    have hds : Sparse (del H x) := fun Y hY => le_trans (by have := ind_mono hdH Y; omega) (hs Y hY)
    rw [eq_del_union_star H x]
    by_cases h2 : (nb H x).card ≤ 2
    · exact (ih _ hcard _ hdX hds).zero_ext hdx hloop (by omega)
    have h3 : (nb H x).card = 3 := by omega
    obtain ⟨a, b, z, hab, haz, hbz, hnb⟩ := Finset.card_eq_three.1 h3
    have hxa : x ≠ a := by rintro rfl; exact hloop (by simp [hnb])
    have hxb : x ≠ b := by rintro rfl; exact hloop (by simp [hnb])
    have hxz : x ≠ z := by rintro rfl; exact hloop (by simp [hnb])
    have haX : a ∈ X := (mem_clique.1 (mem_cliqueFin.1 (hH (mem_nb.1 (by rw [hnb]; simp :
      a ∈ nb H x))))).2.2
    have hbX : b ∈ X := (mem_clique.1 (mem_cliqueFin.1 (hH (mem_nb.1 (by rw [hnb]; simp :
      b ∈ nb H x))))).2.2
    have hzX : z ∈ X := (mem_clique.1 (mem_cliqueFin.1 (hH (mem_nb.1 (by rw [hnb]; simp :
      z ∈ nb H x))))).2.2
    -- if a pair can be joined we are done
    have good : ∀ a b z : V, a ≠ b → a ≠ z → b ≠ z → x ≠ a → x ≠ b → x ≠ z → a ∈ X → b ∈ X →
        nb H x = {a, b, z} → (s(a, b) ∉ del H x ∧ Sparse (insert s(a, b) (del H x))) →
        GI κ ((del H x : Set (Sym2 V)) ∪ star x (nb H x)) := by
      intro a b z hab haz hbz hxa hxb hxz haX hbX hnb h
      rw [hnb]
      refine GI.one_ext hκ hdx hab haz hbz hxa hxb hxz (by simpa using h.1) ?_
      rw [← Finset.coe_insert]
      refine ih _ hcard _ ?_ h.2
      intro e he
      rcases Finset.mem_insert.1 he with rfl | he
      · exact mem_cliqueFin.2 (mem_clique.2 ⟨hab, Finset.mem_erase.2 ⟨hxa.symm, haX⟩,
          Finset.mem_erase.2 ⟨hxb.symm, hbX⟩⟩)
      · exact hdX he
    by_contra hcon
    obtain ⟨Y1, ha1, hb1, hx1, ht1⟩ := tight_of hds hab hxa hxb hdx
      (fun h => hcon (good a b z hab haz hbz hxa hxb hxz haX hbX hnb h))
    obtain ⟨Y2, ha2, hz2, hx2, ht2⟩ := tight_of hds haz hxa hxz hdx
      (fun h => hcon (good a z b haz hab hbz.symm hxa hxz hxb haX hzX
        (by rw [hnb]; ext; simp; tauto) h))
    obtain ⟨Y3, hb3, hz3, hx3', ht3⟩ := tight_of hds hbz hxb hxz hdx
      (fun h => hcon (good b z a hbz hab.symm haz.symm hxb hxz hxa hbX hzX
        (by rw [hnb]; ext; simp; tauto) h))
    -- a set containing all three neighbours is not tight
    have tri : ∀ Y : Finset V, a ∈ Y → b ∈ Y → z ∈ Y → x ∉ Y →
        ind (del H x) Y + 4 ≤ 2 * Y.card := by
      intro Y ha hb hz hx
      have h1 := hs (insert x Y) (by
        rw [Finset.card_insert_of_notMem hx]
        have := Finset.card_pos.2 ⟨a, ha⟩
        omega)
      rw [Finset.card_insert_of_notMem hx] at h1
      have h2 : ind (del H x) Y + 3 ≤ ind H (insert x Y) := by
        have hdis : Disjoint (del H x ∩ cliqueFin Y) (star x (nb H x)) := by
          rw [Finset.disjoint_left]
          intro e he he'
          obtain ⟨y, -, rfl⟩ := mem_star.1 he'
          exact hdx _ (Finset.mem_inter.1 he).1 (by simp)
        unfold ind
        rw [← h3, ← card_star x (nb H x), ← Finset.card_union_of_disjoint hdis]
        apply Finset.card_le_card
        intro e he
        rcases Finset.mem_union.1 he with he | he
        · rw [Finset.mem_inter] at he ⊢
          exact ⟨hdH he.1, mem_cliqueFin.2 (clique_mono (Finset.subset_insert _ _)
            (mem_cliqueFin.1 he.2))⟩
        · obtain ⟨y, hy, rfl⟩ := mem_star.1 he
          refine Finset.mem_inter.2 ⟨mem_nb.1 hy, mem_cliqueFin.2 (mem_clique.2 ⟨?_, by simp, ?_⟩)⟩
          · rintro rfl; exact hloop hy
          · rw [hnb] at hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl <;> simp [*]
      omega
    -- two of the tight sets meet in one vertex only
    have meet : ∀ Y Z : Finset V, 2 * Y.card ≤ ind (del H x) Y + 3 →
        2 * Z.card ≤ ind (del H x) Z + 3 → x ∉ Y → x ∉ Z → a ∈ Y ∪ Z → b ∈ Y ∪ Z → z ∈ Y ∪ Z →
        (Y ∩ Z).card ≤ 1 := by
      intro Y Z hY hZ hxY hxZ ha hb hz
      by_contra hcard
      have h1 := hds (Y ∩ Z) (by omega)
      have h2 := ind_super (del H x) Y Z
      have h3 := tri (Y ∪ Z) ha hb hz (by simp [hxY, hxZ])
      have h4 := Finset.card_union_add_card_inter Y Z
      omega
    have m12 := meet Y1 Y2 ht1 ht2 hx1 hx2 (by simp [ha1]) (by simp [hb1]) (by simp [hz2])
    have m13 := meet Y1 Y3 ht1 ht3 hx1 hx3' (by simp [ha1]) (by simp [hb1]) (by simp [hz3])
    have m23 := meet Y2 Y3 ht2 ht3 hx2 hx3' (by simp [ha2]) (by simp [hb3]) (by simp [hz2])
    have disj : ∀ Y Z : Finset V, (Y ∩ Z).card ≤ 1 →
        Disjoint (del H x ∩ cliqueFin Y) (del H x ∩ cliqueFin Z) := by
      intro Y Z h
      rw [Finset.disjoint_left]
      rintro ⟨u, v⟩ h1 h2
      have h1 := mem_clique.1 (mem_cliqueFin.1 (Finset.mem_inter.1 h1).2)
      have h2 := mem_clique.1 (mem_cliqueFin.1 (Finset.mem_inter.1 h2).2)
      exact h1.1 (Finset.card_le_one.1 h u (Finset.mem_inter.2 ⟨h1.2.1, h2.2.1⟩) v
        (Finset.mem_inter.2 ⟨h1.2.2, h2.2.2⟩))
    have hU := tri (Y1 ∪ Y2 ∪ Y3) (by simp [ha1]) (by simp [hb1]) (by simp [hz2])
      (by simp [hx1, hx2, hx3'])
    have hsum : ind (del H x) Y1 + ind (del H x) Y2 + ind (del H x) Y3 ≤
        ind (del H x) (Y1 ∪ Y2 ∪ Y3) := by
      unfold ind
      rw [← Finset.card_union_of_disjoint (disj _ _ m12), ← Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.2 ⟨disj _ _ m13, disj _ _ m23⟩)]
      apply Finset.card_le_card
      intro e he
      simp only [Finset.mem_union, Finset.mem_inter, mem_cliqueFin] at he ⊢
      rcases he with (he | he) | he
      · exact ⟨he.1, clique_mono (fun v hv => by simp [hv]) he.2⟩
      · exact ⟨he.1, clique_mono (fun v hv => by simp [hv]) he.2⟩
      · exact ⟨he.1, clique_mono (fun v hv => by simp [hv]) he.2⟩
    have c1 := Finset.card_union_add_card_inter Y1 Y2
    have c2 := Finset.card_union_add_card_inter (Y1 ∪ Y2) Y3
    have c3 : 1 ≤ (Y1 ∩ Y2).card := Finset.card_pos.2 ⟨a, by simp [ha1, ha2]⟩
    have c4 : 2 ≤ ((Y1 ∪ Y2) ∩ Y3).card := by
      rw [← Finset.card_pair hbz]
      apply Finset.card_le_card
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> simp [*]
    omega

end Laman

/-! ### Turning a basis and all its copies into circuits -/

section Construction

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Fintype V] {κ : Type} [DecidableEq κ] [Fintype κ]

/-- `K_{d+2}` minus an edge is independent -/
lemma GI_clique_del {T : Finset V} (hT : T.card = Fintype.card κ + 1) (hκ : 0 < Fintype.card κ)
    {e : Sym2 V} (he : e ∈ cliqueEdges T) : GI κ (cliqueEdges T \ {e}) := by
  induction e with | _ a b =>
  obtain ⟨hab, ha, hb⟩ := mem_clique.1 he
  have h1 : GI κ (cliqueEdges (T.erase a)) :=
    GI_clique (by rw [Finset.card_erase_of_mem ha, hT]; simp) hκ
  have h2 := h1.zero_ext (x := a) (T := (T.erase a).erase b) (fun e he hae => by
      simpa using he.2 a hae) (by simp) (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hb⟩),
        Finset.card_erase_of_mem ha, hT]
      omega)
  refine h2.mono ?_
  rintro ⟨u, v⟩ ⟨he1, he2⟩
  change s(u, v) ∈ _ at he1
  change s(u, v) ∈ _
  replace he2 : s(u, v) ≠ s(a, b) := he2
  obtain ⟨huv, hu, hv⟩ := mem_clique.1 he1
  by_cases hua : u = a
  · subst hua
    right
    refine mk_mem_star.2 (Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨huv.symm, hv⟩⟩)
    rintro rfl; exact he2 rfl
  by_cases hva : v = a
  · subst hva
    right
    rw [Sym2.eq_swap] at he2 ⊢
    refine mk_mem_star.2 (Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨huv, hu⟩⟩)
    rintro rfl; exact he2 rfl
  · exact Or.inl (mem_clique.2 ⟨huv, Finset.mem_erase.2 ⟨hua, hu⟩, Finset.mem_erase.2 ⟨hva, hv⟩⟩)

/-- The generic `d`-rigidity matroid, `d + 1 = |κ|`. -/
noncomputable def genMatroid (V : Type) [DecidableEq V] [Fintype V] (κ : Type) [DecidableEq κ]
    [Fintype κ] (hκ : 0 < Fintype.card κ) : Matroid (Sym2 V) :=
  (IndepMatroid.ofFinite (E := cliqueEdges (Finset.univ : Finset V)) (Set.toFinite _)
    (fun F => F ⊆ cliqueEdges Finset.univ ∧ GI κ F)
    ⟨Set.empty_subset _, (GI_clique (κ := κ) (T := ∅) (by simp) hκ).mono (Set.empty_subset _)⟩
    (fun I J hJ hIJ => ⟨hIJ.trans hJ.1, hJ.2.mono hIJ⟩)
    (by
      rintro I J ⟨hI1, hI2⟩ ⟨hJ1, hJ2⟩ hlt
      obtain ⟨p, hp⟩ := exists_generic (V := V) (κ := κ)
      obtain ⟨e, heJ, heI, he⟩ := (hp I hI2).aug (hp J hJ2) (fun e he => (hI1 he).1)
        (fun e he => (hJ1 he).1) hlt
      exact ⟨e, heJ, heI, Set.insert_subset (hJ1 heJ) hI1, p, he⟩)
    (fun I hI => hI.1)).matroid

lemma genMatroid_indep (hκ : 0 < Fintype.card κ) {F : Set (Sym2 V)} :
    (genMatroid V κ hκ).Indep F ↔ F ⊆ cliqueEdges Finset.univ ∧ GI κ F := Iff.rfl

lemma GI_card {d : ℕ} (hκ : Fintype.card κ = d + 1) (hd : d ≤ Fintype.card V) {F : Set (Sym2 V)}
    (hF : F ⊆ cliqueEdges Finset.univ) (h : GI κ F) :
    F.ncard + (d + 1).choose 2 ≤ d * Fintype.card V := by
  have hκ' : 0 < Fintype.card κ := by omega
  obtain ⟨J, -, hJ2, hJ3⟩ := spanning_bound d (M := genMatroid V κ hκ')
    (fun S hS => by
      rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
      refine ⟨⟨fun h => not_GI_clique (κ := κ) (by omega) h.2,
        clique_mono (Finset.subset_univ _)⟩, fun e he => ⟨?_, GI_clique_del (by omega) hκ' he⟩⟩
      exact Set.sdiff_subset.trans (clique_mono (Finset.subset_univ _)))
    (fun S => clique_mono (Finset.subset_univ _)) (Fintype.card V) hd Finset.univ rfl
  have hI : (genMatroid V κ hκ').Indep F := ⟨hF, h⟩
  have h1 : F.encard ≤ J.card := by
    rw [← hI.eRk_eq_encard]
    calc (genMatroid V κ hκ').eRk F ≤ (genMatroid V κ hκ').eRk
          ((genMatroid V κ hκ').closure J) := Matroid.eRk_mono _ (hF.trans hJ2)
      _ = _ := Matroid.eRk_closure_eq _ _
      _ ≤ _ := Matroid.eRk_le_encard _ _
      _ = J.card := Set.encard_coe_eq_coe_finsetCard J
  rw [← (Set.toFinite F).cast_ncard_eq] at h1
  have h2 : F.ncard ≤ J.card := by exact_mod_cast h1
  rw [Finset.card_univ] at hJ3
  omega

/-- What is required of the graph `E`: it has as many edges as the rank of the generic matroid,
exchanging one edge for a non-edge always gives an independent graph which is not a copy
of `E`. -/
structure Acceptable (κ : Type) [Fintype κ] (d : ℕ) (E : Finset (Sym2 V)) : Prop where
  sub : (E : Set (Sym2 V)) ⊆ cliqueEdges Finset.univ
  card : E.card + (d + 1).choose 2 = d * Fintype.card V
  big : (d + 2).choose 2 ≤ E.card
  ne : ∃ g ∈ cliqueEdges (Finset.univ : Finset V), g ∉ E
  exch : ∀ f ∈ E, ∀ g ∈ cliqueEdges (Finset.univ : Finset V), g ∉ E →
    GI κ (insert g ((E : Set (Sym2 V)) \ {f}))
  iso : ∀ f ∈ E, ∀ g ∈ cliqueEdges (Finset.univ : Finset V), g ∉ E → ∀ σ : Equiv.Perm V,
    insert g ((E : Set (Sym2 V)) \ {f}) ≠ Sym2.map σ '' (E : Set (Sym2 V))

/-- independence in the modified matroid -/
def MIndep (κ : Type) [Fintype κ] (E : Finset (Sym2 V)) (F : Set (Sym2 V)) : Prop :=
  F ⊆ cliqueEdges Finset.univ ∧ GI κ F ∧
    ¬ ∃ σ : Equiv.Perm V, F = Sym2.map σ '' (E : Set (Sym2 V))

lemma map_clique_univ (σ : Equiv.Perm V) {F : Set (Sym2 V)}
    (hF : F ⊆ cliqueEdges Finset.univ) : Sym2.map σ '' F ⊆ cliqueEdges Finset.univ := by
  rintro _ ⟨e, he, rfl⟩
  have := hF he
  induction e with | _ a b =>
  rw [mem_clique] at this
  rw [Sym2.map_mk, mem_clique]
  exact ⟨fun h => this.1 (σ.injective h), by simp, by simp⟩

lemma map_symm_map (σ : Equiv.Perm V) (F : Set (Sym2 V)) :
    Sym2.map σ.symm '' (Sym2.map σ '' F) = F := by
  rw [Set.image_image]
  have : ∀ e : Sym2 V, Sym2.map σ.symm (Sym2.map σ e) = e := by
    intro e; rw [Sym2.map_map]; simp
  simp [this]

lemma map_map' (σ τ : Equiv.Perm V) (F : Set (Sym2 V)) :
    Sym2.map τ '' (Sym2.map σ '' F) = Sym2.map (σ.trans τ) '' F := by
  rw [Set.image_image]
  congr 1
  ext e; rw [Sym2.map_map]; rfl

lemma ncard_map (σ : Equiv.Perm V) (E : Finset (Sym2 V)) :
    (Sym2.map σ '' (E : Set (Sym2 V))).ncard = E.card := by
  rw [Set.ncard_image_of_injective _ (Sym2.map.injective σ.injective), Set.ncard_coe_finset]

lemma Acceptable.nonempty {d : ℕ} {E : Finset (Sym2 V)} (h : Acceptable κ d E) : E.Nonempty := by
  rw [← Finset.card_pos]
  exact lt_of_lt_of_le (Nat.choose_pos (by omega)) h.big

/-- exchanging an edge of a copy of `E` gives an independent set of the modified matroid -/
lemma Acceptable.exch_copy {d : ℕ} {E : Finset (Sym2 V)} (h : Acceptable κ d E)
    (σ : Equiv.Perm V) {f g : Sym2 V} (hf : f ∈ Sym2.map σ '' (E : Set (Sym2 V)))
    (hg : g ∈ cliqueEdges (Finset.univ : Finset V)) (hgE : g ∉ Sym2.map σ '' (E : Set (Sym2 V))) :
    MIndep κ E (insert g ((Sym2.map σ '' (E : Set (Sym2 V))) \ {f})) := by
  obtain ⟨f', hf', rfl⟩ := hf
  have hinj := Sym2.map.injective σ.injective
  have hgg : Sym2.map σ (Sym2.map σ.symm g) = g := by rw [Sym2.map_map]; simp
  have hg' : Sym2.map σ.symm g ∈ cliqueEdges (Finset.univ : Finset V) :=
    map_clique_univ σ.symm (F := {g}) (by simpa using hg) ⟨g, rfl, rfl⟩
  have hgE' : Sym2.map σ.symm g ∉ E := fun hh => hgE ⟨_, hh, hgg⟩
  have key : insert g ((Sym2.map σ '' (E : Set (Sym2 V))) \ {Sym2.map σ f'}) =
      Sym2.map σ '' (insert (Sym2.map σ.symm g) ((E : Set (Sym2 V)) \ {f'})) := by
    rw [Set.image_insert_eq, hgg, Set.image_sdiff hinj, Set.image_singleton]
  refine ⟨?_, ?_, ?_⟩
  · refine Set.insert_subset hg (Set.sdiff_subset.trans (map_clique_univ σ h.sub))
  · rw [key]; exact (h.exch f' hf' _ hg' hgE').map σ
  · rintro ⟨τ, hτ⟩
    rw [key] at hτ
    apply h.iso f' hf' _ hg' hgE' (τ.trans σ.symm)
    rw [← map_map', ← hτ, map_symm_map]

/-- The modified matroid. -/
noncomputable def modMatroid {d : ℕ} {E : Finset (Sym2 V)} (h : Acceptable κ d E)
    (hκ : Fintype.card κ = d + 1) (hd : d ≤ Fintype.card V) : Matroid (Sym2 V) :=
  (IndepMatroid.ofFinite (E := cliqueEdges (Finset.univ : Finset V)) (Set.toFinite _)
    (MIndep κ E)
    (by
      obtain ⟨f, hf⟩ := h.nonempty
      obtain ⟨g, hg, hgE⟩ := h.ne
      refine ⟨Set.empty_subset _, (h.exch f hf g hg hgE).mono (Set.empty_subset _), ?_⟩
      rintro ⟨σ, hσ⟩
      have : Sym2.map σ f ∈ (∅ : Set (Sym2 V)) := by rw [hσ]; exact ⟨f, hf, rfl⟩
      exact this)
    (by
      rintro I J ⟨hJ1, hJ2, hJ3⟩ hIJ
      refine ⟨hIJ.trans hJ1, hJ2.mono hIJ, ?_⟩
      rintro ⟨σ, rfl⟩
      have h1 := GI_card hκ hd hJ1 hJ2
      have h2 := h.card
      apply hJ3
      refine ⟨σ, (Set.eq_of_subset_of_ncard_le hIJ ?_ (Set.toFinite _)).symm⟩
      rw [ncard_map]; omega)
    (by
      rintro I J ⟨hI1, hI2, hI3⟩ ⟨hJ1, hJ2, hJ3⟩ hlt
      obtain ⟨p, hp⟩ := exists_generic (V := V) (κ := κ)
      obtain ⟨e, heJ, heI, he⟩ := (hp I hI2).aug (hp J hJ2) (fun e he => (hI1 he).1)
        (fun e he => (hJ1 he).1) hlt
      by_cases hcopy : ∃ σ : Equiv.Perm V, insert e I = Sym2.map σ '' (E : Set (Sym2 V))
      · obtain ⟨σ, hσ⟩ := hcopy
        -- there is another edge of `J` which can be added
        obtain ⟨g, hgJ, hg⟩ : ∃ g ∈ J, g ∉ insert e I := by
          by_contra hcon
          push Not at hcon
          have h3 : J = insert e I := Set.eq_of_subset_of_ncard_le hcon (by
            rw [Set.ncard_insert_of_notMem heI (Set.toFinite _)]; omega) (Set.toFinite _)
          exact hJ3 ⟨σ, h3.trans hσ⟩
        refine ⟨g, hgJ, fun h => hg (Or.inr h), ?_⟩
        have h4 := h.exch_copy σ (f := e) (g := g) (by rw [← hσ]; exact Or.inl rfl) (hJ1 hgJ)
          (by rw [← hσ]; exact hg)
        rw [← hσ] at h4
        have h5 : insert e I \ {e} = I := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨h1 | h1, h2⟩
            · exact absurd h1 h2
            · exact h1
          · exact fun h => ⟨Or.inr h, by rintro rfl; exact heI h⟩
        rwa [h5] at h4
      · exact ⟨e, heJ, heI, Set.insert_subset (hJ1 heJ) hI1, ⟨p, he⟩, hcopy⟩)
    (fun I hI => hI.1)).matroid

variable {d : ℕ} {E : Finset (Sym2 V)} (h : Acceptable κ d E)
    (hκ : Fintype.card κ = d + 1) (hd : d ≤ Fintype.card V)

lemma modMatroid_indep {F : Set (Sym2 V)} : (modMatroid h hκ hd).Indep F ↔ MIndep κ E F := Iff.rfl

lemma modMatroid_ground : (modMatroid h hκ hd).E = cliqueEdges Finset.univ := rfl

lemma modMatroid_abstract (hd1 : 1 ≤ d) : IsAbstractRigidityMatroid d (modMatroid h hκ hd) := by
  have hcirc : ∀ S : Finset V, S.card = d + 2 →
      (modMatroid h hκ hd).IsCircuit (cliqueEdges S) := by
    intro S hS
    rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
    refine ⟨⟨fun h' => not_GI_clique (κ := κ) (by omega) h'.2.1,
        clique_mono (Finset.subset_univ _)⟩, fun e he => ⟨?_, GI_clique_del (by omega) (by omega) he,
          ?_⟩⟩
    · exact Set.sdiff_subset.trans (clique_mono (Finset.subset_univ _))
    · rintro ⟨σ, hσ⟩
      have h1 := congrArg Set.ncard hσ
      rw [ncard_map] at h1
      have h2 := Set.ncard_sdiff_singleton_lt_of_mem he (Set.toFinite _)
      have h3 : (cliqueEdges S).ncard = (d + 2).choose 2 := by
        rw [← coe_cliqueFin, Set.ncard_coe_finset, card_cliqueFin, hS]
      have := h.big
      omega
  refine ⟨hd1, hd, by rw [modMatroid_ground, edgeSet_top_eq], ?_, hcirc⟩
  have hr : d * Fintype.card V - (d + 1).choose 2 = E.card := by have := h.card; omega
  rw [hr]
  apply le_antisymm
  · obtain ⟨J, -, hJ2, hJ3⟩ := spanning_bound d hcirc
      (fun S => clique_mono (Finset.subset_univ _)) (Fintype.card V) hd Finset.univ rfl
    rw [Finset.card_univ] at hJ3
    have h4 := h.card
    have h5 : J.card ≤ E.card := by omega
    calc (modMatroid h hκ hd).eRank = (modMatroid h hκ hd).eRk (cliqueEdges Finset.univ) :=
          Matroid.eRank_def _
      _ ≤ (modMatroid h hκ hd).eRk ((modMatroid h hκ hd).closure J) := Matroid.eRk_mono _ hJ2
      _ = _ := Matroid.eRk_closure_eq _ _
      _ ≤ _ := Matroid.eRk_le_encard _ _
      _ = J.card := Set.encard_coe_eq_coe_finsetCard J
      _ ≤ E.card := by exact_mod_cast h5
  · obtain ⟨f, hf⟩ := h.nonempty
    obtain ⟨g, hg, hgE⟩ := h.ne
    have hsymm : Sym2.map (Equiv.refl V) '' (E : Set (Sym2 V)) = E := by simp
    have h6 := h.exch_copy (Equiv.refl V) (f := f) (g := g) (by rw [hsymm]; exact hf) hg
      (by rw [hsymm]; exact hgE)
    rw [hsymm] at h6
    have h7 := Matroid.Indep.encard_le_eRank ((modMatroid_indep h hκ hd).2 h6)
    refine le_trans (le_of_eq ?_) h7
    rw [Set.encard_insert_of_notMem (show g ∉ (E : Set (Sym2 V)) \ {f} from fun hh => hgE hh.1), Set.encard_sdiff_singleton_add_one hf,
      Set.encard_coe_eq_coe_finsetCard]

lemma modMatroid_symm : IsSymmetricMatroid (modMatroid h hκ hd) := by
  have one : ∀ G G' : SimpleGraph V, G ≃g G' → (modMatroid h hκ hd).Indep G.edgeSet →
      (modMatroid h hκ hd).Indep G'.edgeSet := by
    intro G G' φ hG
    rw [modMatroid_indep] at hG ⊢
    have hG' : G'.edgeSet = Sym2.map φ.toEquiv '' G.edgeSet := by
      ext e
      induction e with | _ a b =>
      constructor
      · intro hab
        refine ⟨s(φ.symm a, φ.symm b), ?_, by simp⟩
        exact φ.symm.map_adj_iff.2 hab
      · rintro ⟨e', he', h⟩
        rw [← h]
        induction e' with | _ u v =>
        exact φ.map_adj_iff.2 he'
    refine ⟨?_, ?_, ?_⟩
    · rw [hG']; exact map_clique_univ φ.toEquiv hG.1
    · rw [hG']; exact hG.2.1.map _
    · rintro ⟨σ, hσ⟩
      apply hG.2.2
      refine ⟨σ.trans φ.toEquiv.symm, ?_⟩
      rw [← map_map', ← hσ, hG', map_symm_map]
  intro G G' ⟨φ⟩
  exact ⟨one G G' φ, one G' G φ.symm⟩

/-- `E` is a circuit of the modified matroid. -/
lemma modMatroid_circuit : (modMatroid h hκ hd).IsCircuit E := by
  have hsymm : Sym2.map (Equiv.refl V) '' (E : Set (Sym2 V)) = E := by simp
  rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
  refine ⟨⟨fun h' => h'.2.2 ⟨Equiv.refl V, hsymm.symm⟩, h.sub⟩, fun f hf => ?_⟩
  obtain ⟨g, hg, hgE⟩ := h.ne
  have h6 := h.exch_copy (Equiv.refl V) (f := f) (g := g) (by rw [hsymm]; exact hf) hg
      (by rw [hsymm]; exact hgE)
  rw [hsymm] at h6
  exact ((modMatroid_indep h hκ hd).2 h6).subset (Set.subset_insert _ _)

end Construction

/-! ### Coning -/

section Cone

set_option linter.unusedSectionVars false

variable {C U : Type} [DecidableEq C] [Fintype C] [DecidableEq U] [Fintype U]
  {κ : Type} [DecidableEq κ] [Fintype κ]

/-- The iterated cone over the graph `H` with set of cone vertices `C`: all the edges on `C ⊕ U`
except those edges on `U` which are not in `H`. -/
def cone (C : Type) [DecidableEq C] [Fintype C] (H : Finset (Sym2 U)) : Finset (Sym2 (C ⊕ U)) :=
  (cliqueFin Finset.univ).filter fun e => ∀ u w : U, e = s(Sum.inr u, Sum.inr w) → s(u, w) ∈ H

lemma mem_cone_inr {H : Finset (Sym2 U)} (hH : (H : Set (Sym2 U)) ⊆ cliqueEdges Finset.univ)
    {u w : U} : s((Sum.inr u : C ⊕ U), Sum.inr w) ∈ cone C H ↔ s(u, w) ∈ H := by
  simp only [cone, Finset.mem_filter, mem_cliqueFin, mem_clique]
  constructor
  · exact fun h => h.2 u w rfl
  · intro h
    refine ⟨⟨fun h' => (mem_clique.1 (hH h)).1 (Sum.inr_injective h'), by simp, by simp⟩, ?_⟩
    intro u' w' h'
    rcases Sym2.eq_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← Sum.inr_injective h1, ← Sum.inr_injective h2]; exact h
    · rw [← Sum.inr_injective h1, ← Sum.inr_injective h2, Sym2.eq_swap]; exact h

lemma mem_cone_inl {H : Finset (Sym2 U)} {i : C} {y : C ⊕ U} :
    s(Sum.inl i, y) ∈ cone C H ↔ Sum.inl i ≠ y := by
  simp only [cone, Finset.mem_filter, mem_cliqueFin, mem_clique]
  constructor
  · exact fun h => h.1.1
  · intro h
    refine ⟨⟨h, by simp, by simp⟩, fun u w h' => ?_⟩
    rcases Sym2.eq_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1

lemma cone_mono {H H' : Finset (Sym2 U)} (h : H ⊆ H') : cone C H ⊆ cone C H' := by
  intro e he
  rw [cone, Finset.mem_filter] at he ⊢
  exact ⟨he.1, fun u w h' => h (he.2 u w h')⟩

/-- the position of the cone: the cone vertices are the first basis vectors -/
def conePt (Q : U → κ → ℚ) (T : U → C → ℚ) : C ⊕ U → C ⊕ κ → ℚ
  | Sum.inl i, Sum.inl j => if i = j then 1 else 0
  | Sum.inl _, Sum.inr _ => 0
  | Sum.inr u, Sum.inl j => T u j
  | Sum.inr u, Sum.inr k => Q u k

/-- the restriction of a stress to the base graph -/
def base (c : Sym2 (C ⊕ U) → ℚ) : Sym2 U → ℚ := fun e => c (Sym2.map Sum.inr e)

lemma base_stress {Q : U → κ → ℚ} {T : U → C → ℚ} {H : Finset (Sym2 U)}
    {c : Sym2 (C ⊕ U) → ℚ} (hc : IsStress (conePt Q T) (cone C H) c) :
    IsStress Q H (base c) := by
  constructor
  · intro e he
    induction e with | _ u w =>
    rcases hc.1 _ he with h | h
    · left
      exact (Finset.mem_filter.1 (Finset.mem_coe.1 h)).2 u w rfl
    · right
      simpa using h
  · intro u k
    have := hc.2 (Sum.inr u) (Sum.inr k)
    simp only [Fintype.sum_sum_type, conePt, mul_zero, Finset.sum_const_zero, zero_add] at this
    exact this

/-- the coefficients at a cone vertex are determined by the others -/
lemma cone_coeff {Q : U → κ → ℚ} {T : U → C → ℚ} {F : Set (Sym2 (C ⊕ U))}
    {c : Sym2 (C ⊕ U) → ℚ} (hc : IsStress (conePt Q T) F c) (x : C ⊕ U) (j : C) :
    c s(x, Sum.inl j) + ∑ w, c s(x, Sum.inr w) * T w j = 0 := by
  have := hc.2 x (Sum.inl j)
  simpa [Fintype.sum_sum_type, conePt] using this

lemma base_zero {Q : U → κ → ℚ} {T : U → C → ℚ} {F : Set (Sym2 (C ⊕ U))}
    {c : Sym2 (C ⊕ U) → ℚ} (hc : IsStress (conePt Q T) F c) (h0 : base c = 0) : c = 0 := by
  have h1 : ∀ u w, c s(Sum.inr u, Sum.inr w) = 0 := fun u w => congrFun h0 s(u, w)
  have h2 : ∀ u j, c s(Sum.inr u, Sum.inl j) = 0 := by
    intro u j
    have := cone_coeff hc (Sum.inr u) j
    simpa [h1] using this
  have h3 : ∀ i j, c s(Sum.inl i, Sum.inl j) = 0 := by
    intro i j
    have := cone_coeff hc (Sum.inl i) j
    have h4 : ∀ w, c s(Sum.inl i, Sum.inr w) = 0 := fun w => by rw [Sym2.eq_swap]; exact h2 w i
    simpa [h4] using this
  ext e
  induction e with | _ x y =>
  rcases x with i | u <;> rcases y with j | w
  · exact h3 i j
  · rw [Sym2.eq_swap]; exact h2 w i
  · exact h2 u j
  · exact h1 u w

/-- cones of independent graphs are independent -/
lemma GI_cone {H : Finset (Sym2 U)} (h : GI κ (H : Set (Sym2 U))) :
    GI (C ⊕ κ) (cone C H : Set (Sym2 (C ⊕ U))) := by
  obtain ⟨Q, hQ⟩ := h
  exact ⟨conePt Q 0, fun c hc => base_zero hc (hQ _ (base_stress hc))⟩

/-- If deleting any edge of `H` gives an independent graph, then so does deleting any edge of the
cone over `H`. -/
lemma GI_cone_del {H : Finset (Sym2 U)} (hH : (H : Set (Sym2 U)) ⊆ cliqueEdges Finset.univ)
    (h : ∀ g ∈ H, GI κ (H.erase g : Set (Sym2 U))) (ht : ∀ u : U, (nb H u).Nonempty)
    (hHn : H.Nonempty)
    {e : Sym2 (C ⊕ U)} (he : e ∈ cone C H) :
    GI (C ⊕ κ) ((cone C H : Set (Sym2 (C ⊕ U))) \ {e}) := by
  classical
  obtain ⟨Q, hQ⟩ := exists_generic (V := U) (κ := κ)
  by_cases hdep : PI Q (H : Set (Sym2 U))
  · exact (GI_cone ⟨Q, hdep⟩).mono Set.sdiff_subset
  -- the stress of `H`
  unfold PI at hdep
  push Not at hdep
  obtain ⟨c0, hc0, hne⟩ := hdep
  have hfull : ∀ b, IsStress Q H b → ∀ g ∈ H, b g = 0 → b = 0 := by
    intro b hb g hg h0
    refine hQ _ (h g hg) b ⟨fun e he => ?_, hb.2⟩
    rcases hb.1 e he with h1 | h1
    · left
      exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨by rintro rfl; exact he h0, h1⟩)
    · exact Or.inr h1
  have hnz : ∀ g ∈ H, c0 g ≠ 0 := fun g hg h0 => hne (hfull c0 hc0 g hg h0)
  have mult : ∀ b, IsStress Q H b → ∀ g ∈ H, ∃ t : ℚ, ∀ e, b e = t * c0 e := by
    intro b hb g hg
    refine ⟨b g / c0 g, fun e => ?_⟩
    have := hfull (fun e => b e - b g / c0 g * c0 e) ⟨fun e he => ?_, fun x k => ?_⟩ g hg (by
      field_simp [hnz g hg]; ring)
    · have := congrFun this e
      simp only [Pi.zero_apply] at this
      linarith
    · by_contra hcon
      have h1 : b e = 0 := by by_contra h1; exact hcon (hb.1 e h1)
      have h2 : c0 e = 0 := by by_contra h2; exact hcon (hc0.1 e h2)
      exact he (by simp [h1, h2])
    · have h1 := hb.2 x k
      have h2 := hc0.2 x k
      calc ∑ y, (b s(x, y) - b g / c0 g * c0 s(x, y)) * Q y k
          = ∑ y, b s(x, y) * Q y k - b g / c0 g * ∑ y, c0 s(x, y) * Q y k := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun y _ => by ring
        _ = 0 := by rw [h1, h2]; ring
  -- it is enough to choose `T` such that the coefficient at `e` sees the multiple
  have fin : ∀ T : U → C → ℚ, (∀ c, IsStress (conePt Q T) (cone C H) c → c e = 0 →
      ∀ t : ℚ, (∀ e, base c e = t * c0 e) → t = 0) →
      GI (C ⊕ κ) ((cone C H : Set (Sym2 (C ⊕ U))) \ {e}) := by
    intro T hT
    refine ⟨conePt Q T, fun c hc => ?_⟩
    have hc' : IsStress (conePt Q T) (cone C H) c := ⟨fun e he => (hc.1 e he).imp_left
      (fun h => h.1), hc.2⟩
    have hce : c e = 0 := by
      by_contra h1
      rcases hc.1 e h1 with h2 | h2
      · exact h2.2 rfl
      · exact (mem_cliqueFin.1 (Finset.mem_filter.1 he).1).1 h2
    refine base_zero hc ?_
    obtain ⟨g, hg⟩ := hHn
    obtain ⟨t, ht⟩ := mult _ (base_stress hc') g hg
    have := hT c hc' hce t ht
    ext e; rw [ht e, this, zero_mul]; rfl
  have caseA : ∀ (i : C) (u : U), GI (C ⊕ κ) ((cone C H : Set (Sym2 (C ⊕ U))) \
      {s(Sum.inr u, Sum.inl i)}) ∨ e ≠ s(Sum.inr u, Sum.inl i) := by
    intro i u
    by_cases heq : e = s(Sum.inr u, Sum.inl i)
    · left
      rw [← heq]
      obtain ⟨w0, hw0⟩ := ht u
      refine fin (fun w _ => if w = w0 then 1 else 0) fun c hc hce t htc => ?_
      have h1 := cone_coeff hc (Sum.inr u) i
      rw [heq] at hce
      have h2 : ∀ w, c s(Sum.inr u, Sum.inr w) = t * c0 s(u, w) := fun w => htc s(u, w)
      simp only [hce, h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, zero_add] at h1
      exact (mul_eq_zero.1 h1).resolve_right (hnz _ (mem_nb.1 hw0))
    · exact Or.inr heq
  induction e with | _ x y =>
  rcases x with i | u <;> rcases y with j | w
  · have hij : i ≠ j := by
      have := mem_cone_inl.1 he
      exact fun h => this (by rw [h])
    obtain ⟨g, hg⟩ := hHn
    induction g with | _ w0 z0 =>
    refine fin (fun w j' => if j' = j then (if w = w0 then 1 else 0) else
      (if w = z0 then 1 else 0)) fun c hc hce t htc => ?_
    have h1 := cone_coeff hc (Sum.inl i) j
    simp only [hce, ite_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        zero_add] at h1
    have h2 := cone_coeff hc (Sum.inr w0) i
    rw [Sym2.eq_swap] at h1
    have h3 : ∀ w, c s(Sum.inr w0, Sum.inr w) = t * c0 s(w0, w) := fun w => htc s(w0, w)
    simp only [h1, h3, hij, ite_false, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, zero_add] at h2
    exact (mul_eq_zero.1 h2).resolve_right (hnz _ hg)
  · rcases caseA i w with h1 | h1
    · rw [Sym2.eq_swap]; exact h1
    · exact absurd Sym2.eq_swap h1
  · exact (caseA j u).resolve_right (fun h => h rfl)
  · have hg : s(u, w) ∈ H := (mem_cone_inr hH).1 he
    refine fin 0 fun c hc hce t htc => ?_
    have h1 : c s(Sum.inr u, Sum.inr w) = t * c0 s(u, w) := htc s(u, w)
    rw [hce] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right (hnz _ hg)

end Cone

/-! ### The planar graph: abstract consequences of the strong count -/

section Planar

set_option linter.unusedSectionVars false

variable {U : Type} [DecidableEq U] [Fintype U]

/-- no proper vertex set with at least four vertices is tight -/
def Strong (G : Finset (Sym2 U)) : Prop :=
  ∀ Y : Finset U, 4 ≤ Y.card → Y ≠ Finset.univ → ind G Y + 4 ≤ 2 * Y.card

lemma ind_small (G : Finset (Sym2 U)) {Y : Finset U} (h2 : 2 ≤ Y.card) (h3 : Y.card ≤ 3) :
    ind G Y + 3 ≤ 2 * Y.card := by
  have := ind_le_choose G Y
  have h : Y.card = 2 ∨ Y.card = 3 := by omega
  rcases h with h | h <;> rw [h] at this ⊢ <;> simp [Nat.choose] at this <;> omega

lemma sparse_of_strong {G : Finset (Sym2 U)} (hG : Strong G)
    (hc : G.card + 3 = 2 * Fintype.card U) : Sparse G := by
  intro Y hY
  by_cases h3 : Y.card ≤ 3
  · exact ind_small G hY h3
  by_cases hu : Y = Finset.univ
  · subst hu
    have : ind G Finset.univ ≤ G.card := Finset.card_le_card Finset.inter_subset_left
    rw [Finset.card_univ]; omega
  · have := hG Y (by omega) hu; omega

lemma exch_sparse {G : Finset (Sym2 U)} (hG : Strong G)
    (hc : G.card + 3 = 2 * Fintype.card U) {g e : Sym2 U} (hg : g ∉ G) (he : e ∈ insert g G) :
    Sparse ((insert g G).erase e) := by
  intro Y hY
  by_cases h3 : Y.card ≤ 3
  · exact ind_small _ hY h3
  by_cases hu : Y = Finset.univ
  · subst hu
    have h1 : ind ((insert g G).erase e) Finset.univ ≤ ((insert g G).erase e).card :=
      Finset.card_le_card Finset.inter_subset_left
    rw [Finset.card_erase_of_mem he, Finset.card_insert_of_notMem hg] at h1
    rw [Finset.card_univ]; omega
  · have h1 := hG Y (by omega) hu
    have h2 : ind ((insert g G).erase e) Y ≤ ind G Y + 1 := by
      unfold ind
      refine (Finset.card_le_card (t := insert g (G ∩ cliqueFin Y)) ?_).trans
        (Finset.card_insert_le _ _)
      intro f hf
      simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_insert] at hf ⊢
      tauto
    omega

/-- delete `w` and make it a twin of `v` -/
def twin (G : Finset (Sym2 U)) (v w : U) : Finset (Sym2 U) := del G w ∪ star w (nb G v)

lemma twin_sparse {G : Finset (Sym2 U)} (hG : Strong G)
    (hc : G.card + 3 = 2 * Fintype.card U) {v w : U} (hvw : v ≠ w) (hadj : s(v, w) ∉ G)
    (hloop : s(v, v) ∉ G) (hdeg : (nb G v).card ≤ 3) : Sparse (twin G v w) := by
  have hs := sparse_of_strong hG hc
  intro Y hY
  by_cases h3 : Y.card ≤ 3
  · exact ind_small _ hY h3
  have hwn : w ∉ nb G v := fun h => hadj (mem_nb.1 h)
  have hvn : v ∉ nb G v := fun h => hloop (mem_nb.1 h)
  by_cases hw : w ∈ Y
  · have h1 : ind (twin G v w) Y ≤ ind G (Y.erase w) + (nb G v ∩ Y).card := by
      unfold ind
      rw [← card_star w (nb G v ∩ Y)]
      refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
      rintro ⟨a, b⟩ he
      change s(a, b) ∈ _ at he
      change s(a, b) ∈ _
      rw [Finset.mem_inter, mem_cliqueFin, mem_clique] at he
      obtain ⟨he, hab, ha, hb⟩ := he
      rcases Finset.mem_union.1 he with he | he
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
        simp only [Sym2.mem_iff, not_or] at h2
        refine Finset.mem_union_left _ (Finset.mem_inter.2 ⟨h1, mem_cliqueFin.2
          (mem_clique.2 ⟨hab, Finset.mem_erase.2 ⟨Ne.symm h2.1, ha⟩,
            Finset.mem_erase.2 ⟨Ne.symm h2.2, hb⟩⟩)⟩)
      · obtain ⟨y, hy, hye⟩ := mem_star.1 he
        refine Finset.mem_union_right _ ?_
        rw [← hye]
        refine mk_mem_star.2 (Finset.mem_inter.2 ⟨hy, ?_⟩)
        rcases Sym2.eq_iff.1 hye with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h2]; exact hb
        · rw [h2]; exact ha
    have hYw : (Y.erase w).card + 1 = Y.card := Finset.card_erase_add_one hw
    by_cases hv : v ∈ Y
    · have h2 : (nb G v ∩ Y).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans hdeg
      by_cases h4 : Y.card = 4
      · have h5 : ind G (Y.erase w) ≤ 3 := by
          refine (ind_le_choose _ _).trans ?_
          rw [show (Y.erase w).card = 3 by omega]; decide
        have h6 : (nb G v ∩ Y).card ≤ 2 := by
          have : nb G v ∩ Y ⊆ (Y.erase w).erase v := by
            intro y hy
            rw [Finset.mem_inter] at hy
            refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hy.2⟩⟩
            · rintro rfl; exact hvn hy.1
            · rintro rfl; exact hwn hy.1
          have h7 := Finset.card_le_card this
          have h8 := Finset.card_erase_add_one (Finset.mem_erase.2 ⟨hvw, hv⟩)
          omega
        omega
      · have h5 := hG (Y.erase w) (by omega) (fun h => by
          have := Finset.mem_univ w; rw [← h] at this; simp at this)
        omega
    · -- compare with the set where `w` is replaced by `v`
      have hv' : v ∉ Y.erase w := fun h => hv (Finset.mem_of_mem_erase h)
      have h2 : ind G (Y.erase w) + (nb G v ∩ Y).card ≤ ind G (insert v (Y.erase w)) := by
        unfold ind
        rw [← card_star v (nb G v ∩ Y), ← Finset.card_union_of_disjoint]
        · apply Finset.card_le_card
          intro e he
          rcases Finset.mem_union.1 he with he | he
          · rw [Finset.mem_inter] at he ⊢
            exact ⟨he.1, mem_cliqueFin.2 (clique_mono (Finset.subset_insert _ _)
              (mem_cliqueFin.1 he.2))⟩
          · obtain ⟨y, hy, rfl⟩ := mem_star.1 he
            rw [Finset.mem_inter] at hy
            refine Finset.mem_inter.2 ⟨mem_nb.1 hy.1, mem_cliqueFin.2 (mem_clique.2 ⟨?_, by simp,
              Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨?_, hy.2⟩)⟩)⟩
            · rintro rfl; exact hvn hy.1
            · rintro rfl; exact hwn hy.1
        · rw [Finset.disjoint_left]
          intro e he he'
          obtain ⟨y, -, rfl⟩ := mem_star.1 he'
          exact hv' (mem_clique.1 (mem_cliqueFin.1 (Finset.mem_inter.1 he).2)).2.1
      have h5 := hs (insert v (Y.erase w)) (by rw [Finset.card_insert_of_notMem hv']; omega)
      rw [Finset.card_insert_of_notMem hv'] at h5
      omega
  · have h1 : ind (twin G v w) Y ≤ ind G Y := by
      apply Finset.card_le_card
      intro e he
      rw [Finset.mem_inter] at he ⊢
      refine ⟨?_, he.2⟩
      rcases Finset.mem_union.1 he.1 with h | h
      · exact (Finset.mem_filter.1 h).1
      · obtain ⟨y, -, rfl⟩ := mem_star.1 h
        exact absurd (mem_clique.1 (mem_cliqueFin.1 he.2)).2.1 hw
    have := hs Y hY
    omega

/-! degree sequences -/

/-- no two degrees differ by exactly one -/
def Gap (E : Finset (Sym2 U)) : Prop := ∀ x y, (nb E x).card ≠ (nb E y).card + 1

lemma nb_map {E E' : Finset (Sym2 U)} {σ : Equiv.Perm U}
    (h : (E' : Set (Sym2 U)) = Sym2.map σ '' (E : Set (Sym2 U))) (x : U) :
    (nb E' (σ x)).card = (nb E x).card := by
  rw [← Finset.card_map σ.toEmbedding (s := nb E x)]
  congr 1
  ext y
  rw [mem_nb, ← Finset.mem_coe, h, Finset.mem_map]
  constructor
  · rintro ⟨e, he, hey⟩
    refine ⟨σ.symm y, ?_, by simp⟩
    rw [mem_nb]
    have : e = s(x, σ.symm y) := by
      apply Sym2.map.injective σ.injective
      rw [hey]; simp
    rw [← this]; exact he
  · rintro ⟨z, hz, rfl⟩
    exact ⟨s(x, z), mem_nb.1 hz, rfl⟩

/-- a graph with a vertex whose degree is not a degree of `E` is not a copy of `E` -/
lemma not_copy {E E' : Finset (Sym2 U)} {x : U} (h : ∀ y, (nb E y).card ≠ (nb E' x).card) :
    ¬ ∃ σ : Equiv.Perm U, (E' : Set (Sym2 U)) = Sym2.map σ '' (E : Set (Sym2 U)) := by
  rintro ⟨σ, hσ⟩
  apply h (σ.symm x)
  rw [← nb_map hσ]; simp

lemma Gap.not_copy {E : Finset (Sym2 U)} (hE : Gap E) {f g : Sym2 U} (hf : f ∈ E)
    (hfd : ¬ f.IsDiag) (hg : g ∉ E) : ¬ ∃ σ : Equiv.Perm U,
      ((insert g (E.erase f) : Finset (Sym2 U)) : Set (Sym2 U)) =
        Sym2.map σ '' (E : Set (Sym2 U)) := by
  obtain ⟨a, haf, hag⟩ : ∃ a, a ∈ f ∧ a ∉ g := by
    by_contra hcon
    push Not at hcon
    induction f with | _ a b =>
    have hab : a ≠ b := by simpa using hfd
    have := (Sym2.mem_and_mem_iff hab).1 ⟨hcon a (by simp), hcon b (by simp)⟩
    exact hg (this ▸ hf)
  obtain ⟨b, rfl⟩ := haf
  apply Problems.A2610_12036_02.not_copy (x := a)
  have : nb (insert g (E.erase s(a, b))) a = (nb E a).erase b := by
    ext y
    simp only [mem_nb, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact absurd (h ▸ by simp) hag
      · exact ⟨fun h => h1 (by rw [h]), h2⟩
    · rintro ⟨h1, h2⟩
      exact Or.inr ⟨fun h => h1 (Sym2.congr_right.1 h), h2⟩
  intro y hy
  rw [this] at hy
  have h1 := Finset.card_erase_add_one (mem_nb.2 hf)
  exact hE a y (by omega)

lemma Gap.twin_not_copy {E : Finset (Sym2 U)} (hE : Gap E) {v w z : U} (hzv : s(v, z) ∈ E)
    (hzw : s(z, w) ∉ E) (hzw' : z ≠ w) : ¬ ∃ σ : Equiv.Perm U,
      (twin E v w : Set (Sym2 U)) = Sym2.map σ '' (E : Set (Sym2 U)) := by
  apply Problems.A2610_12036_02.not_copy (x := z)
  have : nb (twin E v w) z = insert w (nb E z) := by
    ext y
    simp only [mem_nb, twin, del, Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inr h.1
      · obtain ⟨u, hu, h⟩ := mem_star.1 h
        rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd h1.symm hzw'
        · exact Or.inl h1.symm
    · rintro (rfl | h)
      · right
        rw [Sym2.eq_swap]
        exact mk_mem_star.2 (mem_nb.2 hzv)
      · left
        refine ⟨h, ?_⟩
        simp only [Sym2.mem_iff, not_or]
        exact ⟨hzw'.symm, by rintro rfl; exact hzw h⟩
  intro y hy
  rw [this, Finset.card_insert_of_notMem (fun h => hzw (mem_nb.1 h))] at hy
  exact hE y z hy

end Planar

/-! ### The planar graph: a path on `2s` vertices and two hubs -/

section Zigzag

variable {s : ℕ}

/-- Adjacency: the path `0, 1, …, 2s-1`; the hub `false` is joined to the even vertices and to
`2s-1`; the hub `true` is joined to the odd vertices and to `0`. -/
def zadj (s : ℕ) : Fin (2 * s) ⊕ Bool → Fin (2 * s) ⊕ Bool → Prop
  | Sum.inl i, Sum.inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | Sum.inl i, Sum.inr false => i.val % 2 = 0 ∨ i.val + 1 = 2 * s
  | Sum.inl i, Sum.inr true => i.val % 2 = 1 ∨ i.val = 0
  | Sum.inr false, Sum.inl i => i.val % 2 = 0 ∨ i.val + 1 = 2 * s
  | Sum.inr true, Sum.inl i => i.val % 2 = 1 ∨ i.val = 0
  | Sum.inr _, Sum.inr _ => False

lemma zadj_symm {x y : Fin (2 * s) ⊕ Bool} (h : zadj s x y) : zadj s y x := by
  rcases x with i | (_ | _) <;> rcases y with j | (_ | _) <;> simp_all [zadj]
  tauto

lemma zadj_irrefl (x : Fin (2 * s) ⊕ Bool) : ¬ zadj s x x := by
  rcases x with i | b
  · simp [zadj]
  · simp [zadj]

open Classical in
/-- the zigzag graph -/
noncomputable def zig (s : ℕ) : Finset (Sym2 (Fin (2 * s) ⊕ Bool)) :=
  (cliqueFin Finset.univ).filter fun e => ∀ x y, e = s(x, y) → zadj s x y

lemma mem_zig {x y : Fin (2 * s) ⊕ Bool} : s(x, y) ∈ zig s ↔ zadj s x y := by
  simp only [zig, Finset.mem_filter, mem_cliqueFin, mem_clique]
  constructor
  · exact fun h => h.2 x y rfl
  · intro h
    refine ⟨⟨by rintro rfl; exact zadj_irrefl _ h, by simp, by simp⟩, fun u w h' => ?_⟩
    rcases Sym2.eq_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact h
    · rw [← h1, ← h2]; exact zadj_symm h

lemma zig_sub : (zig s : Set (Sym2 (Fin (2 * s) ⊕ Bool))) ⊆ cliqueEdges Finset.univ := by
  intro e he
  simp only [zig, Finset.coe_filter, Set.mem_ofPred_eq] at he
  exact mem_cliqueFin.1 he.1

open Classical in
/-- neighbours of a hub on the path -/
noncomputable def hubNb (s : ℕ) (b : Bool) : Finset (Fin (2 * s)) :=
  Finset.univ.filter fun i => zadj s (Sum.inl i) (Sum.inr b)

lemma mem_hubNb {b : Bool} {i : Fin (2 * s)} : i ∈ hubNb s b ↔ zadj s (Sum.inl i) (Sum.inr b) := by
  simp [hubNb]

lemma hubNb_card (hs : 1 ≤ s) (b : Bool) : (hubNb s b).card = s + 1 := by
  cases b
  · have : hubNb s false = insert (⟨2 * s - 1, by omega⟩ : Fin (2 * s))
        (Finset.univ.image fun k : Fin s => (⟨2 * k.val, by omega⟩ : Fin (2 * s))) := by
      ext i
      simp only [mem_hubNb, zadj, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
        Fin.ext_iff]
      constructor
      · rintro (h | h)
        · exact Or.inr ⟨⟨i.val / 2, by omega⟩, by simp; omega⟩
        · left; omega
      · rintro (h | ⟨k, hk⟩)
        · right; omega
        · left; omega
    rw [this, Finset.card_insert_of_notMem, Finset.card_image_of_injective, Finset.card_univ,
      Fintype.card_fin]
    · intro a b h
      simp only [Fin.mk.injEq] at h
      ext; omega
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff, not_exists]
      intro k; omega
  · have : hubNb s true = insert (⟨0, by omega⟩ : Fin (2 * s))
        (Finset.univ.image fun k : Fin s => (⟨2 * k.val + 1, by omega⟩ : Fin (2 * s))) := by
      ext i
      simp only [mem_hubNb, zadj, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
        Fin.ext_iff]
      constructor
      · rintro (h | h)
        · exact Or.inr ⟨⟨i.val / 2, by omega⟩, by simp; omega⟩
        · left; omega
      · rintro (h | ⟨k, hk⟩)
        · right; omega
        · left; omega
    rw [this, Finset.card_insert_of_notMem, Finset.card_image_of_injective, Finset.card_univ,
      Fintype.card_fin]
    · intro a b h
      simp only [Fin.mk.injEq] at h
      ext; omega
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff, not_exists]
      intro k; omega

lemma nb_hub (hs : 1 ≤ s) (b : Bool) : (nb (zig s) (Sum.inr b)).card = s + 1 := by
  rw [← hubNb_card hs b, ← Finset.card_map (Function.Embedding.inl (β := Bool)) (s := hubNb s b)]
  refine congrArg Finset.card (Finset.ext fun x => ?_)
  rw [mem_nb, mem_zig, Finset.mem_map]
  constructor
  · intro h
    rcases x with i | b'
    · exact ⟨i, mem_hubNb.2 (zadj_symm h), rfl⟩
    · simp [zadj] at h
  · rintro ⟨i, hi, rfl⟩
    exact zadj_symm (mem_hubNb.1 hi)

lemma nb_path (hs : 2 ≤ s) (i : Fin (2 * s)) : (nb (zig s) (Sum.inl i)).card = 3 := by
  rw [Finset.card_eq_three]
  have hi := i.2
  by_cases h0 : i.val = 0
  · refine ⟨Sum.inl ⟨1, by omega⟩, Sum.inr false, Sum.inr true, by simp, by simp, by simp, ?_⟩
    ext x
    rw [mem_nb, mem_zig]
    rcases x with j | (_ | _) <;> simp [zadj, h0, Fin.ext_iff] <;> omega
  by_cases h1 : i.val + 1 = 2 * s
  · refine ⟨Sum.inl ⟨2 * s - 2, by omega⟩, Sum.inr false, Sum.inr true, by simp, by simp, by simp,
      ?_⟩
    ext x
    rw [mem_nb, mem_zig]
    rcases x with j | (_ | _) <;> simp [zadj, h1, Fin.ext_iff] <;> omega
  · refine ⟨Sum.inl ⟨i.val - 1, by omega⟩, Sum.inl ⟨i.val + 1, by omega⟩,
      Sum.inr (decide (i.val % 2 = 1)), by simp, by simp, by simp, ?_⟩
    ext x
    rw [mem_nb, mem_zig]
    rcases x with j | (_ | _) <;> simp [zadj, Fin.ext_iff] <;> omega

lemma zig_card (hs : 2 ≤ s) :
    (zig s).card + 3 = 2 * Fintype.card (Fin (2 * s) ⊕ Bool) := by
  have h := handshake (zig s) zig_sub
  rw [Fintype.sum_sum_type] at h
  simp only [nb_path hs, nb_hub (by omega : 1 ≤ s)] at h
  simp at h ⊢
  omega

/-- number of path edges inside `P` -/
def pe (P : Finset (Fin (2 * s))) : Finset (Fin (2 * s)) :=
  P.filter fun i => ∃ j ∈ P, j.val = i.val + 1

lemma pe_sub_erase {P : Finset (Fin (2 * s))} (hP : P.Nonempty) :
    pe P ⊆ P.erase (P.max' hP) := by
  intro i hi
  obtain ⟨h1, j, hj, hij⟩ := Finset.mem_filter.1 hi
  refine Finset.mem_erase.2 ⟨?_, h1⟩
  intro h
  have h2 := P.le_max' j hj
  rw [← h, Fin.le_def] at h2
  omega

lemma pe_card {P : Finset (Fin (2 * s))} (hP : P.Nonempty) : (pe P).card + 1 ≤ P.card := by
  have h1 := Finset.card_le_card (pe_sub_erase hP)
  have h2 := Finset.card_erase_add_one (P.max'_mem hP)
  omega

/-- if both ends are present but not everything, there are at least two runs -/
lemma pe_card_ends {P : Finset (Fin (2 * s))} (hP : P ≠ Finset.univ) {a b : Fin (2 * s)}
    (ha : a ∈ P) (hb : b ∈ P) (ha0 : a.val = 0) (hb1 : b.val + 1 = 2 * s) :
    (pe P).card + 2 ≤ P.card := by
  obtain ⟨j, hj⟩ : ∃ j, j ∉ P := by
    by_contra h; push Not at h; exact hP (Finset.eq_univ_iff_forall.2 h)
  obtain ⟨i, hi, hij, hi'⟩ : ∃ i ∈ P, i.val < j.val ∧ ∀ k ∈ P, k.val ≠ i.val + 1 := by
    by_contra hcon
    push Not at hcon
    have : ∀ n : ℕ, n ≤ j.val → ∃ k ∈ P, k.val = n := by
      intro n
      induction n with
      | zero => exact fun _ => ⟨a, ha, ha0⟩
      | succ n ih =>
        intro hn
        obtain ⟨k, hk, hkn⟩ := ih (by omega)
        obtain ⟨k', hk', h⟩ := hcon k hk (by omega)
        exact ⟨k', hk', by omega⟩
    obtain ⟨k, hk, hkj⟩ := this j.val le_rfl
    exact hj (Fin.ext hkj ▸ hk)
  have hjb : j ≠ b := by rintro rfl; exact hj hb
  have hjb' : j.val ≠ b.val := fun h => hjb (Fin.ext h)
  have hj2 := j.2
  have hib : i ≠ b := by rintro rfl; omega
  have hsub : pe P ⊆ (P.erase b).erase i := by
    intro k hk
    obtain ⟨h1, l, hl, hkl⟩ := Finset.mem_filter.1 hk
    have hl2 := l.2
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, h1⟩⟩
    · rintro rfl; exact hi' l hl hkl
    · rintro rfl; omega
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_erase_add_one hb
  have h3 := Finset.card_erase_add_one (Finset.mem_erase.2 ⟨hib, hi⟩)
  omega

lemma one_hub {P : Finset (Fin (2 * s))} (h3 : 3 ≤ P.card) (b : Bool) :
    (pe P).card + (P ∩ hubNb s b).card + 2 ≤ 2 * P.card := by
  have hne : P.Nonempty := Finset.card_pos.1 (by omega)
  have h1 := pe_card hne
  by_cases hsub : P ⊆ hubNb s b
  · have h2 : (pe P).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      obtain ⟨hi1, i', hi', hii'⟩ := Finset.mem_filter.1 hi
      obtain ⟨hj1, j', hj', hjj'⟩ := Finset.mem_filter.1 hj
      have a1 := mem_hubNb.1 (hsub hi1)
      have a2 := mem_hubNb.1 (hsub hi')
      have a3 := mem_hubNb.1 (hsub hj1)
      have a4 := mem_hubNb.1 (hsub hj')
      have := i'.2
      have := j'.2
      ext
      cases b <;> simp only [zadj] at a1 a2 a3 a4 <;> omega
    have h4 := Finset.card_le_card (Finset.inter_subset_left : P ∩ hubNb s b ⊆ P)
    omega
  · have h4 : (P ∩ hubNb s b).card < P.card := by
      apply Finset.card_lt_card
      refine ⟨Finset.inter_subset_left, fun h => hsub fun x hx => ?_⟩
      exact (Finset.mem_inter.1 (h hx)).2
    omega

open Classical in
lemma two_hubs {P : Finset (Fin (2 * s))} (hs : 1 ≤ s) (hP : P ≠ Finset.univ) :
    (pe P).card + (P ∩ hubNb s false).card + (P ∩ hubNb s true).card ≤ 2 * P.card := by
  by_cases hne : P.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne; simp [pe]
  let a : Fin (2 * s) := ⟨0, by omega⟩
  let b : Fin (2 * s) := ⟨2 * s - 1, by omega⟩
  have h1 : (P ∩ hubNb s false).card + (P ∩ hubNb s true).card ≤ P.card + (P ∩ {a, b}).card := by
    rw [← Finset.card_union_add_card_inter]
    apply add_le_add
    · apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_union, Finset.mem_inter] at hx; tauto
    · apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_inter, mem_hubNb, zadj] at hx
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, a, b]
      refine ⟨hx.1.1, ?_⟩
      omega
  have h2 := pe_card hne
  by_cases hab : a ∈ P ∧ b ∈ P
  · have h3 := pe_card_ends hP hab.1 hab.2 rfl (by simp only [b]; omega)
    have h4 : (P ∩ {a, b}).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
    omega
  · have h4 : (P ∩ {a, b}).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx hy
      obtain ⟨hx, rfl | rfl⟩ := hx <;> obtain ⟨hy, rfl | rfl⟩ := hy <;> tauto
    omega

lemma zig_strong (hs : 1 ≤ s) : Strong (zig s) := by
  classical
  intro Y hY hYu
  let P : Finset (Fin (2 * s)) := Finset.univ.filter fun i => Sum.inl i ∈ Y
  have hmemP : ∀ i, i ∈ P ↔ Sum.inl i ∈ Y := fun i => by simp [P]
  let W : Finset Bool := Finset.univ.filter fun b => Sum.inr b ∈ Y
  have hYc : Y.card = P.card + W.card := by
    have : Y = P.map Function.Embedding.inl ∪ W.map Function.Embedding.inr := by
      ext x
      rcases x with i | b <;> simp [P, W]
    rw [this, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
    rw [Finset.disjoint_left]
    rintro (i | b) <;> simp
  -- bound the number of induced edges
  have hsub : zig s ∩ cliqueFin Y ⊆
      ((pe P).image fun i => s((Sum.inl i : Fin (2 * s) ⊕ Bool),
        Sum.inl (if h : i.val + 1 < 2 * s then ⟨i.val + 1, h⟩ else i))) ∪
      W.biUnion fun b => (P ∩ hubNb s b).image fun i => s((Sum.inl i : Fin (2 * s) ⊕ Bool),
        Sum.inr b) := by
    rintro ⟨x, y⟩ he
    change s(x, y) ∈ _ at he
    change s(x, y) ∈ _
    rw [Finset.mem_inter, mem_zig, mem_cliqueFin, mem_clique] at he
    obtain ⟨hadj, -, hx, hy⟩ := he
    have hub : ∀ (i : Fin (2 * s)) (b : Bool), Sum.inl i ∈ Y → Sum.inr b ∈ Y →
        zadj s (Sum.inl i) (Sum.inr b) → s((Sum.inl i : Fin (2 * s) ⊕ Bool), Sum.inr b) ∈
        W.biUnion fun b => (P ∩ hubNb s b).image fun i => s((Sum.inl i : Fin (2 * s) ⊕ Bool),
          Sum.inr b) := by
      intro i b hi hb h
      exact Finset.mem_biUnion.2 ⟨b, by simp [W, hb], Finset.mem_image.2
        ⟨i, Finset.mem_inter.2 ⟨(hmemP i).2 hi, mem_hubNb.2 h⟩, rfl⟩⟩
    have path : ∀ i j : Fin (2 * s), Sum.inl i ∈ Y → Sum.inl j ∈ Y → i.val + 1 = j.val →
        s((Sum.inl i : Fin (2 * s) ⊕ Bool), Sum.inl j) ∈
        ((pe P).image fun i => s((Sum.inl i : Fin (2 * s) ⊕ Bool),
          Sum.inl (if h : i.val + 1 < 2 * s then ⟨i.val + 1, h⟩ else i))) := by
      intro i j hi hj hij
      refine Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨(hmemP i).2 hi, j, (hmemP j).2 hj,
        hij.symm⟩, ?_⟩
      have h : i.val + 1 < 2 * s := by have := j.2; omega
      have h2 : (⟨i.val + 1, h⟩ : Fin (2 * s)) = j := Fin.ext hij
      simp only [h, dite_true, h2]
    rcases x with i | b <;> rcases y with j | b'
    · refine Finset.mem_union_left _ ?_
      rcases hadj with h | h
      · exact path i j hx hy h
      · rw [Sym2.eq_swap]; exact path j i hy hx h
    · exact Finset.mem_union_right _ (hub i b' hx hy hadj)
    · rw [Sym2.eq_swap]; exact Finset.mem_union_right _ (hub j b hy hx (zadj_symm hadj))
    · simp [zadj] at hadj
  have hle : ind (zig s) Y ≤ (pe P).card + ∑ b ∈ W, (P ∩ hubNb s b).card := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    refine add_le_add Finset.card_image_le (Finset.card_biUnion_le.trans ?_)
    exact Finset.sum_le_sum fun b _ => Finset.card_image_le
  have hW : W = ∅ ∨ (∃ b, W = {b}) ∨ W = Finset.univ := by
    have : ∀ W : Finset Bool, W = ∅ ∨ (∃ b, W = {b}) ∨ W = Finset.univ := by decide
    exact this W
  rcases hW with h | ⟨b, h⟩ | h
  · rw [h] at hle hYc
    simp at hle hYc
    have := pe_card (P := P) (Finset.card_pos.1 (by omega))
    omega
  · rw [h] at hle hYc
    simp at hle hYc
    have := one_hub (P := P) (by omega) b
    omega
  · rw [h] at hle hYc
    simp at hle hYc
    have hPu : P ≠ Finset.univ := by
      intro hP
      apply hYu
      rw [Finset.eq_univ_iff_forall]
      rintro (i | b)
      · exact (hmemP i).1 (by rw [hP]; simp)
      · have : b ∈ W := by rw [h]; simp
        simpa [W] using this
    have := two_hubs hs hPu
    omega

end Zigzag

/-! ### Matroid isomorphisms are induced by vertex maps -/

section Whitney

set_option linter.unusedSectionVars false

variable {V W : Type} [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W]

lemma count_super {S A : Finset V} (hA : A ⊆ S) {k : ℕ} (hk : A.card ≤ k) :
    ((S.powersetCard k).filter fun T => A ⊆ T).card =
      (S.card - A.card).choose (k - A.card) := by
  rw [← Finset.card_sdiff_of_subset hA, ← Finset.card_powersetCard]
  refine Finset.card_bij' (fun T _ => T \ A) (fun T _ => T ∪ A) ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
    rw [Finset.mem_powersetCard, Finset.card_sdiff_of_subset hT.2, hT.1.2]
    exact ⟨Finset.sdiff_subset_sdiff hT.1.1 le_rfl, rfl⟩
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    have hd : Disjoint T A := (Finset.sdiff_disjoint).mono_left hT.1
    rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_union_of_disjoint hd, hT.2]
    exact ⟨⟨Finset.union_subset (hT.1.trans Finset.sdiff_subset) hA, by omega⟩,
      Finset.subset_union_right⟩
  · intro T hT
    rw [Finset.mem_filter] at hT
    exact Finset.sdiff_union_of_subset hT.2
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    have hd : Disjoint T A := (Finset.sdiff_disjoint).mono_left hT.1
    exact Finset.union_sdiff_cancel_right hd

/-- edges which share an endpoint -/
def Meet (e e' : Sym2 V) : Prop := ∃ v, v ∈ e ∧ v ∈ e'

/-- A map between edge sets which preserves "sharing an endpoint" is induced by a vertex map. -/
lemma whitney (hn : 5 ≤ Fintype.card V) {S : Finset W} (hS : S.card = Fintype.card V)
    {f : Sym2 V → Sym2 W} (hf : ∀ e ∈ cliqueEdges (Finset.univ : Finset V), f e ∈ cliqueEdges S)
    (hinj : Set.InjOn f (cliqueEdges (Finset.univ : Finset V)))
    (hmeet : ∀ e ∈ cliqueEdges (Finset.univ : Finset V),
      ∀ e' ∈ cliqueEdges (Finset.univ : Finset V), e ≠ e' → Meet e e' → Meet (f e) (f e')) :
    ∃ j : V → W, Function.Injective j ∧ (∀ v, j v ∈ S) ∧
      ∀ e ∈ cliqueEdges (Finset.univ : Finset V), f e = Sym2.map j e := by
  have edge : ∀ {a b : V}, a ≠ b → s(a, b) ∈ cliqueEdges (Finset.univ : Finset V) :=
    fun h => mem_clique.2 ⟨h, by simp, by simp⟩
  have inj' : ∀ {v a b : V}, v ≠ a → v ≠ b → a ≠ b → f s(v, a) ≠ f s(v, b) := by
    intro v a b h1 h2 h3 h
    exact h3 (Sym2.congr_right.1 (hinj (edge h1) (edge h2) h))
  have meet' : ∀ {v a b : V}, v ≠ a → v ≠ b → a ≠ b → Meet (f s(v, a)) (f s(v, b)) := by
    intro v a b h1 h2 h3
    exact hmeet _ (edge h1) _ (edge h2) (fun h => h3 (Sym2.congr_right.1 h)) ⟨v, by simp, by simp⟩
  -- the image of a star is a star
  have star_star : ∀ v : V, ∃ c, ∀ w, v ≠ w → c ∈ f s(v, w) := by
    intro v
    have h4 : 4 ≤ (Finset.univ.erase v).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega
    have pick : ∀ A : Finset V, A.card ≤ 3 → ∃ w, v ≠ w ∧ w ∉ A := by
      intro A hA
      obtain ⟨w, hw, hwA⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (lt_of_le_of_lt hA (by omega : 3 < (Finset.univ.erase v).card))
      exact ⟨w, (Finset.ne_of_mem_erase hw).symm, hwA⟩
    obtain ⟨w1, h1, -⟩ := pick ∅ (by simp)
    obtain ⟨w2, h2, h21⟩ := pick {w1} (by simp)
    simp only [Finset.mem_singleton] at h21
    obtain ⟨a, ha1, ha2⟩ := meet' h1 h2 (Ne.symm h21)
    refine ⟨a, fun w hw => ?_⟩
    by_contra haw
    have hw1 : w ≠ w1 := by rintro rfl; exact haw ha1
    have hw2 : w ≠ w2 := by rintro rfl; exact haw ha2
    obtain ⟨b, hb⟩ := ha1
    obtain ⟨c, hc⟩ := ha2
    have hbc : b ≠ c := by
      rintro rfl; exact inj' h1 h2 (Ne.symm h21) (hb.trans hc.symm)
    have hbw : b ∈ f s(v, w) := by
      obtain ⟨x, hx1, hx2⟩ := meet' h1 hw hw1.symm
      rw [hb, Sym2.mem_iff] at hx1
      rcases hx1 with rfl | rfl
      · exact absurd hx2 haw
      · exact hx2
    have hcw : c ∈ f s(v, w) := by
      obtain ⟨x, hx1, hx2⟩ := meet' h2 hw hw2.symm
      rw [hc, Sym2.mem_iff] at hx1
      rcases hx1 with rfl | rfl
      · exact absurd hx2 haw
      · exact hx2
    have hw' := (Sym2.mem_and_mem_iff hbc).1 ⟨hbw, hcw⟩
    obtain ⟨u, hu, huA⟩ := pick {w1, w2, w} Finset.card_le_three
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at huA
    obtain ⟨x, hx1, hx2⟩ := meet' h1 hu (Ne.symm huA.1)
    obtain ⟨y, hy1, hy2⟩ := meet' h2 hu (Ne.symm huA.2.1)
    obtain ⟨z, hz1, hz2⟩ := meet' hw hu (Ne.symm huA.2.2)
    rw [hb, Sym2.mem_iff] at hx1
    rw [hc, Sym2.mem_iff] at hy1
    rw [hw', Sym2.mem_iff] at hz1
    have n1 := inj' h1 hu (Ne.symm huA.1)
    have n2 := inj' h2 hu (Ne.symm huA.2.1)
    have n3 := inj' hw hu (Ne.symm huA.2.2)
    have hab : a ≠ b := by
      have := (hf _ (edge h1)).1; rw [hb] at this; simpa using this
    have hac : a ≠ c := by
      have := (hf _ (edge h2)).1; rw [hc] at this; simpa using this
    have k1 : ¬ (a ∈ f s(v, u) ∧ b ∈ f s(v, u)) := fun h =>
      n1 (hb.trans ((Sym2.mem_and_mem_iff hab).1 h).symm)
    have k2 : ¬ (a ∈ f s(v, u) ∧ c ∈ f s(v, u)) := fun h =>
      n2 (hc.trans ((Sym2.mem_and_mem_iff hac).1 h).symm)
    have k3 : ¬ (b ∈ f s(v, u) ∧ c ∈ f s(v, u)) := fun h =>
      n3 (hw'.trans ((Sym2.mem_and_mem_iff hbc).1 h).symm)
    rcases hx1 with rfl | rfl <;> rcases hy1 with rfl | rfl <;> rcases hz1 with rfl | rfl <;> tauto
  choose j hj using star_star
  have hj2 : ∀ {v w}, v ≠ w → j w ∈ f s(v, w) := by
    intro v w h; rw [Sym2.eq_swap]; exact hj w v h.symm
  have hjinj : Function.Injective j := by
    intro v w hvw
    by_contra hne
    -- all the edges would contain the same vertex
    have h1 : ∀ u, j u = j v := by
      intro u
      by_contra hu
      have huv : u ≠ v := by rintro rfl; exact hu rfl
      have huw : u ≠ w := by rintro rfl; exact hu hvw.symm
      have e1 := (Sym2.mem_and_mem_iff hu).1 ⟨hj u v huv, hj2 huv⟩
      have e2 := (Sym2.mem_and_mem_iff hu).1 ⟨hj u w huw, hvw ▸ hj2 huw⟩
      exact inj' huv huw hne (e1.trans e2.symm)
    have h2 : (cliqueFin (Finset.univ : Finset V)).card ≤ (star (j v) (S.erase (j v))).card := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro e he
        have he := mem_cliqueFin.1 he
        have h3 := hf e he
        have h4 : j v ∈ f e := by
          induction e with | _ a b =>
          rw [← h1 a]; exact hj a b (mem_clique.1 he).1
        obtain ⟨y, hy⟩ := h4
        rw [hy] at h3 ⊢
        have h5 := mem_clique.1 h3
        exact mk_mem_star.2 (Finset.mem_erase.2 ⟨h5.1.symm, h5.2.2⟩)
      · intro e he e' he' h
        exact hinj (mem_cliqueFin.1 he) (mem_cliqueFin.1 he') h
    rw [card_star, card_cliqueFin, Finset.card_univ] at h2
    have h3 := Finset.card_le_card (Finset.erase_subset (j v) S)
    rw [hS] at h3
    have h4 : 2 * (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
    have h5 : Fintype.card V * 4 ≤ Fintype.card V * (Fintype.card V - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hform : ∀ {a b}, a ≠ b → f s(a, b) = s(j a, j b) := fun {a b} hab =>
    (Sym2.mem_and_mem_iff (fun h => hab (hjinj h))).1 ⟨hj a b hab, hj2 hab⟩
  refine ⟨j, hjinj, fun v => ?_, ?_⟩
  · obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
    have := hf _ (edge hw.symm)
    rw [hform hw.symm] at this
    exact (mem_clique.1 this).2.1
  · intro e he
    induction e with | _ a b =>
    rw [hform (mem_clique.1 he).1]; rfl

/-- An isomorphism of an abstract `d`-rigidity matroid on `K_n` with the restriction of another
one to a copy of `K_n` is induced by a bijection of the vertices. -/
lemma iso_induced {d : ℕ} (hd : 2 ≤ d) {M : Matroid (Sym2 V)} {M' : Matroid (Sym2 W)}
    (hM : IsAbstractRigidityMatroid d M) (hM' : IsAbstractRigidityMatroid d M')
    (hn : d + 3 ≤ Fintype.card V) {S : Finset W} (hS : S.card = Fintype.card V)
    (hiso : MatroidIsomorphic (M'.restrict (cliqueEdges S)) M) :
    ∃ j : V → W, Function.Injective j ∧ (∀ v, j v ∈ S) ∧
      ∀ F ⊆ cliqueEdges (Finset.univ : Finset V),
        (M'.Indep (Sym2.map j '' F) ↔ M.Indep F) := by
  classical
  have hW : Fintype.card V ≤ Fintype.card W := hS ▸ Finset.card_le_univ S
  have hME : M.E = cliqueEdges Finset.univ := by rw [hM.ground_eq, edgeSet_top_eq]
  obtain ⟨φ, hφ⟩ := hiso
  have hne : Nonempty W := Fintype.card_pos_iff.1 (by omega)
  let w0 : W := hne.some
  -- the inverse isomorphism as a function on all pairs
  let f : Sym2 V → Sym2 W := fun e => if h : e ∈ M.E then (φ.symm ⟨e, h⟩ : Sym2 W) else s(w0, w0)
  have hfe : ∀ (e) (h : e ∈ M.E), f e = (φ.symm ⟨e, h⟩ : Sym2 W) := fun e h => by simp [f, h]
  have f1 : ∀ e ∈ cliqueEdges (Finset.univ : Finset V), f e ∈ cliqueEdges S := by
    intro e he
    rw [← hME] at he
    rw [hfe e he]; exact (φ.symm ⟨e, he⟩).2
  have f2 : Set.InjOn f (cliqueEdges (Finset.univ : Finset V)) := by
    intro e he e' he' h
    rw [← hME] at he he'
    rw [hfe e he, hfe e' he'] at h
    simpa using φ.symm.injective (Subtype.ext h)
  have f4 : ∀ I ⊆ cliqueEdges (Finset.univ : Finset V), (M'.Indep (f '' I) ↔ M.Indep I) := by
    intro I hI
    rw [← hME] at hI
    have h1 := hφ (φ.symm '' ((↑) ⁻¹' I))
    rw [← Set.image_comp φ φ.symm, Equiv.self_comp_symm, Set.image_id,
      Subtype.image_preimage_coe, Set.inter_eq_right.2 hI] at h1
    have h2 : ((↑) '' (φ.symm '' ((↑) ⁻¹' I : Set M.E)) : Set (Sym2 W)) = f '' I := by
      ext x
      constructor
      · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
        exact ⟨e, he, hfe e e.2⟩
      · rintro ⟨e, he, rfl⟩
        exact ⟨_, ⟨⟨e, hI he⟩, he, rfl⟩, (hfe e (hI he)).symm⟩
    rw [h2, Matroid.restrict_indep_iff] at h1
    rw [← h1]
    refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
    rintro _ ⟨e, he, rfl⟩
    exact f1 e (hME ▸ hI he)
  -- copies of `K_{d+2}` go to copies of `K_{d+2}`
  have f5 : ∀ T : Finset V, T.card = d + 2 → ∃ T' : Finset W, T' ⊆ S ∧ T'.card = d + 2 ∧
      f '' cliqueEdges T = cliqueEdges T' := by
    intro T hT
    have hTu : cliqueEdges T ⊆ cliqueEdges (Finset.univ : Finset V) :=
      clique_mono (Finset.subset_univ T)
    have hC := hM.isCircuit_clique T hT
    have hC' : M'.IsCircuit (((cliqueFin T).image f : Finset (Sym2 W)) : Set (Sym2 W)) := by
      rw [Finset.coe_image, coe_cliqueFin, Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
      refine ⟨⟨fun h => hC.not_indep ((f4 _ hTu).1 h), ?_⟩, ?_⟩
      · rintro _ ⟨e, he, rfl⟩
        exact hM'.clique_subset S (f1 e (hTu he))
      · rintro _ ⟨e, he, rfl⟩
        have : f '' cliqueEdges T \ {f e} = f '' (cliqueEdges T \ {e}) := by
          ext x
          constructor
          · rintro ⟨⟨e', he', rfl⟩, hx⟩
            exact ⟨e', ⟨he', fun h => hx (by rw [Set.mem_singleton_iff.1 h]; rfl)⟩, rfl⟩
          · rintro ⟨e', ⟨he', hx⟩, rfl⟩
            exact ⟨⟨e', he', rfl⟩, fun h => hx (f2 (hTu he') (hTu he) h)⟩
        rw [this, f4 _ (Set.sdiff_subset.trans hTu)]
        exact hC.sdiff_singleton_indep he
    have hcard : ((cliqueFin T).image f).card = (d + 2).choose 2 := by
      rw [Finset.card_image_of_injOn, card_cliqueFin, hT]
      rw [coe_cliqueFin]; exact f2.mono hTu
    obtain ⟨T', hT', hTT'⟩ := hM'.small_circuit (by omega) hC' hcard
    rw [Finset.coe_image, coe_cliqueFin] at hTT'
    refine ⟨T', ?_, hT', hTT'⟩
    intro x hx
    obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < T'.card) x
    have : s(x, y) ∈ f '' cliqueEdges T := by
      rw [hTT']; exact mem_clique.2 ⟨hyx.symm, hx, hy⟩
    obtain ⟨e, he, hexy⟩ := this
    have := f1 e (hTu he)
    rw [hexy] at this
    exact (mem_clique.1 this).2.1
  choose! g g1 g2 g3 using f5
  have f6 : ∀ e ∈ cliqueEdges (Finset.univ : Finset V),
      ∀ e' ∈ cliqueEdges (Finset.univ : Finset V), e ≠ e' → Meet e e' → Meet (f e) (f e') := by
    intro e he e' he' hne' hmeet
    by_contra hnot
    obtain ⟨v, ⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hmeet
    have hva := (mem_clique.1 he).1
    have hvb := (mem_clique.1 he').1
    have hab : a ≠ b := by rintro rfl; exact hne' rfl
    have hfa := f1 _ he
    have hfb := f1 _ he'
    obtain ⟨x, y, hxy⟩ : ∃ x y, f s(v, a) = s(x, y) := by
      induction f s(v, a) with | _ x y => exact ⟨x, y, rfl⟩
    obtain ⟨z, u, hzu⟩ : ∃ x y, f s(v, b) = s(x, y) := by
      induction f s(v, b) with | _ x y => exact ⟨x, y, rfl⟩
    rw [hxy, hzu] at hnot
    rw [hxy] at hfa
    rw [hzu] at hfb
    obtain ⟨n1, n2, n3⟩ := mem_clique.1 hfa
    obtain ⟨n4, n5, n6⟩ := mem_clique.1 hfb
    have hxz : x ≠ z := by rintro rfl; exact hnot ⟨x, by simp, by simp⟩
    have hxu : x ≠ u := by rintro rfl; exact hnot ⟨x, by simp, by simp⟩
    have hyz : y ≠ z := by rintro rfl; exact hnot ⟨y, by simp, by simp⟩
    have hyu : y ≠ u := by rintro rfl; exact hnot ⟨y, by simp, by simp⟩
    have c1 : ({v, a, b} : Finset V).card = 3 :=
      Finset.card_eq_three.2 ⟨v, a, b, hva, hvb, hab, rfl⟩
    have c2 : ({x, y, z, u} : Finset W).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [n1, hxz, hxu]),
        Finset.card_insert_of_notMem (by simp [hyz, hyu]), Finset.card_pair n4]
    have hle : (((Finset.univ : Finset V).powersetCard (d + 2)).filter
        fun T => ({v, a, b} : Finset V) ⊆ T).card ≤
        ((S.powersetCard (d + 2)).filter fun T => ({x, y, z, u} : Finset W) ⊆ T).card := by
      refine Finset.card_le_card_of_injOn g ?_ ?_
      · intro T hT
        obtain ⟨hT1, hT2⟩ := Finset.mem_filter.1 hT
        have hT1 := (Finset.mem_powersetCard.1 hT1).2
        refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨g1 T hT1, g2 T hT1⟩, ?_⟩
        have hv : v ∈ T := hT2 (by simp)
        have ha : a ∈ T := hT2 (by simp)
        have hb : b ∈ T := hT2 (by simp)
        have m1 : s(x, y) ∈ cliqueEdges (g T) := by
          rw [← g3 T hT1, ← hxy]; exact ⟨_, mem_clique.2 ⟨hva, hv, ha⟩, rfl⟩
        have m2 : s(z, u) ∈ cliqueEdges (g T) := by
          rw [← g3 T hT1, ← hzu]; exact ⟨_, mem_clique.2 ⟨hvb, hv, hb⟩, rfl⟩
        have m1 := (mem_clique.1 m1).2
        have m2 := (mem_clique.1 m2).2
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact m1.1
        · exact m1.2
        · exact m2.1
        · exact m2.2
      · intro T hT T1 hT1 h
        have hT := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hT).1).2
        have hT1 := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hT1).1).2
        have h1 : f '' cliqueEdges T = f '' cliqueEdges T1 := by rw [g3 T hT, g3 T1 hT1, h]
        have h2 : cliqueEdges T = cliqueEdges T1 :=
          (f2.image_eq_image_iff (clique_mono (Finset.subset_univ _))
            (clique_mono (Finset.subset_univ _))).1 h1
        apply Finset.eq_of_subset_of_card_le _ (by omega)
        intro q hq
        obtain ⟨r, hr, hrq⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) q
        have : s(q, r) ∈ cliqueEdges T1 := h2 ▸ mem_clique.2 ⟨hrq.symm, hq, hr⟩
        exact (mem_clique.1 this).2.1
    rw [count_super (Finset.subset_univ _) (by omega), count_super (by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> assumption) (by omega), c1, c2, hS,
      Finset.card_univ] at hle
    obtain ⟨n, hnn⟩ : ∃ n, Fintype.card V = n + 4 := ⟨Fintype.card V - 4, by omega⟩
    obtain ⟨d', hd'⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
    rw [hnn, hd'] at hle
    have e1 : n + 4 - 3 = n + 1 := by omega
    have e2 : d' + 2 + 2 - 3 = d' + 1 := by omega
    have e3 : n + 4 - 4 = n := by omega
    have e4 : d' + 2 + 2 - 4 = d' := by omega
    rw [e1, e2, e3, e4, Nat.choose_succ_succ] at hle
    have := Nat.choose_pos (show d' + 1 ≤ n by omega)
    simp only [Nat.succ_eq_add_one] at hle
    omega
  obtain ⟨j, j1, j2, j3⟩ := whitney (by omega) hS f1 f2 f6
  refine ⟨j, j1, j2, fun F hF => ?_⟩
  rw [← f4 F hF, Set.image_congr fun e he => (j3 e (hF he))]

end Whitney

/-! ### The conclusion -/

section Final

set_option linter.unusedSectionVars false

variable {V W : Type} [DecidableEq V] [Fintype V] [DecidableEq W] [Fintype W]
  {κ : Type} [DecidableEq κ] [Fintype κ]

/-- If a symmetric abstract `d`-rigidity matroid `M'` on a larger vertex set contains (via `k`) the
circuit `E`, then the graph obtained from `E` by making `w` a twin of `v` is dependent in `M'`. -/
lemma twin_dependent' {d : ℕ} {M' : Matroid (Sym2 W)} (hM' : IsAbstractRigidityMatroid d M')
    (hsym : IsSymmetricMatroid M') (hn : d + 1 ≤ Fintype.card W) {k : V → W}
    (hk : Function.Injective k) {v' : W} (hv' : ∀ x, k x ≠ v') {E : Finset (Sym2 V)}
    (hE : (E : Set (Sym2 V)) ⊆ cliqueEdges Finset.univ)
    (hC : M'.IsCircuit (Sym2.map k '' (E : Set (Sym2 V)))) {v w : V} (hvw : v ≠ w)
    (hadj : s(v, w) ∉ E) (hv : (nb E v).Nonempty) (hw : (nb E w).Nonempty)
    (hwd : (nb E w).card ≤ d + 1) :
    ¬ M'.Indep (Sym2.map k '' (twin E v w : Set (Sym2 V))) := by
  classical
  intro hI
  let D : Finset (Sym2 W) := E.image (Sym2.map k)
  have hDc : (D : Set (Sym2 W)) = Sym2.map k '' (E : Set (Sym2 V)) := Finset.coe_image
  have hkinj := Sym2.map.injective hk
  have hmemD : ∀ x y, s(k x, k y) ∈ D ↔ s(x, y) ∈ E := by
    intro x y
    rw [← Finset.mem_coe, hDc, ← Sym2.map_mk, hkinj.mem_set_image, Finset.mem_coe]
  have hnb : ∀ x, nb D (k x) = (nb E x).image k := by
    intro x
    refine Finset.ext fun y => ?_
    rw [mem_nb, Finset.mem_image (s := nb E x)]
    constructor
    · intro h
      obtain ⟨e, he, hey⟩ := Finset.mem_image.1 h
      have hx : k x ∈ Sym2.map k e := by rw [hey]; simp
      rw [Sym2.mem_map] at hx
      obtain ⟨x', ⟨z, rfl⟩, hxx⟩ := hx
      obtain rfl := hk hxx
      refine ⟨z, mem_nb.2 he, ?_⟩
      rw [Sym2.map_mk] at hey
      exact Sym2.congr_right.1 hey
    · rintro ⟨z, hz, rfl⟩
      exact (hmemD x z).2 (mem_nb.1 hz)
  have hv'D : ∀ e ∈ D, v' ∉ e := by
    intro e he hmem
    obtain ⟨e0, -, rfl⟩ := Finset.mem_image.1 he
    rw [Sym2.mem_map] at hmem
    obtain ⟨x, -, hx⟩ := hmem
    exact hv' x hx
  have key := twin_dependent hM' hsym hn (D := D) (by rw [hDc]; exact hC) (v := k v) (v' := v')
    (w := k w) hv'D (fun h => hvw (hk h)) (fun h => hadj ((hmemD v w).1 h))
    (by rw [hnb]; exact hv.image k) (by rw [hnb]; exact hw.image k)
    (by rw [hnb, Finset.card_image_of_injective _ hk]; exact hwd)
  apply key
  -- move `w` to `v'`
  have hTsub : (twin E v w : Set (Sym2 V)) ⊆ cliqueEdges Finset.univ := by
    intro e he
    rcases Finset.mem_union.1 (Finset.mem_coe.1 he) with h | h
    · exact hE (Finset.mem_filter.1 h).1
    · obtain ⟨y, hy, rfl⟩ := mem_star.1 h
      refine mem_clique.2 ⟨?_, by simp, by simp⟩
      rintro rfl; exact hadj (mem_nb.1 hy)
  have hTsub' : Sym2.map k '' (twin E v w : Set (Sym2 V)) ⊆ cliqueEdges Finset.univ := by
    rintro _ ⟨e, he, rfl⟩
    have := hTsub he
    induction e with | _ a b =>
    exact mem_clique.2 ⟨fun h => (mem_clique.1 this).1 (hk h), by simp, by simp⟩
  have h2 := (hsym.map_iff (Equiv.swap (k w) v') hTsub').2 hI
  refine h2.subset ?_
  rintro e (⟨he, hwe⟩ | he)
  · obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he)
    have hwe0 : w ∉ e0 := fun h => hwe (Sym2.mem_map.2 ⟨w, h, rfl⟩)
    refine ⟨Sym2.map k e0, ⟨e0, Finset.mem_coe.2 (Finset.mem_union_left _
      (Finset.mem_filter.2 ⟨he0, hwe0⟩)), rfl⟩, ?_⟩
    induction e0 with | _ a b =>
    simp only [Sym2.mem_iff, not_or] at hwe0
    simp only [Sym2.map_mk]
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => hwe0.1 (hk h).symm) (hv' a),
      Equiv.swap_apply_of_ne_of_ne (fun h => hwe0.2 (hk h).symm) (hv' b)]
  · obtain ⟨y, hy, rfl⟩ := mem_star.1 he
    rw [hnb, Finset.mem_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    refine ⟨s(k w, k z), ⟨s(w, z), Finset.mem_coe.2 (Finset.mem_union_right _
      (mk_mem_star.2 hz)), rfl⟩, ?_⟩
    have hzw : z ≠ w := by rintro rfl; exact hadj (mem_nb.1 hz)
    rw [Sym2.map_mk, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (fun h => hzw (hk h)) (hv' z)]

/-- transport of acceptability along a bijection -/
lemma Acceptable.transport {d : ℕ} {E : Finset (Sym2 V)} (h : Acceptable κ d E) (ε : V ≃ W) :
    Acceptable κ d (E.image (Sym2.map ε)) := by
  have hinj := Sym2.map.injective ε.injective
  have hcl : ∀ {A B : Type} [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B] (η : A ≃ B)
      {e : Sym2 A}, e ∈ cliqueEdges (Finset.univ : Finset A) →
      Sym2.map η e ∈ cliqueEdges (Finset.univ : Finset B) := by
    intro A B _ _ _ _ η e he
    induction e with | _ a b =>
    exact mem_clique.2 ⟨fun h => (mem_clique.1 he).1 (η.injective h), by simp, by simp⟩
  have hback : ∀ e : Sym2 W, Sym2.map ε (Sym2.map ε.symm e) = e := fun e => by
    rw [Sym2.map_map]; simp
  have hcard : (E.image (Sym2.map ε)).card = E.card := Finset.card_image_of_injective _ hinj
  have hcV : Fintype.card W = Fintype.card V := (Fintype.card_congr ε).symm
  have key : ∀ f g, insert (Sym2.map ε g) (((E.image (Sym2.map ε) : Finset (Sym2 W)) :
      Set (Sym2 W)) \ {Sym2.map ε f}) =
      Sym2.map ε '' (insert g ((E : Set (Sym2 V)) \ {f})) := by
    intro f g
    rw [Finset.coe_image, Set.image_insert_eq, Set.image_sdiff hinj, Set.image_singleton]
  refine ⟨?_, by rw [hcard, hcV]; exact h.card, by rw [hcard]; exact h.big, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he)
    exact hcl ε (h.sub he0)
  · obtain ⟨g, hg, hgE⟩ := h.ne
    refine ⟨Sym2.map ε g, hcl ε hg, fun hh => ?_⟩
    obtain ⟨e0, he0, h0⟩ := Finset.mem_image.1 hh
    exact hgE (hinj h0 ▸ he0)
  · intro f hf g hg hgE
    obtain ⟨f0, hf0, rfl⟩ := Finset.mem_image.1 hf
    rw [← hback g] at hgE ⊢
    rw [key]
    exact (h.exch f0 hf0 _ (hcl ε.symm hg)
      (fun hh => hgE (Finset.mem_image_of_mem _ hh))).map ε
  · intro f hf g hg hgE σ hσ
    obtain ⟨f0, hf0, rfl⟩ := Finset.mem_image.1 hf
    rw [← hback g] at hgE hσ
    rw [key] at hσ
    apply h.iso f0 hf0 _ (hcl ε.symm hg) (fun hh => hgE (Finset.mem_image_of_mem _ hh))
      ((ε.trans σ).trans ε.symm)
    apply hinj.image_injective
    rw [hσ, Finset.coe_image, Set.image_image, Set.image_image]
    refine Set.image_congr fun e _ => ?_
    simp only [Sym2.map_map]
    congr 1
    ext x; simp

/-- The matroid built from `E` is in no family. -/
lemma not_in_family {d : ℕ} (hd : 2 ≤ d) {E : Finset (Sym2 V)} (h : Acceptable κ d E)
    (hκ : Fintype.card κ = d + 1) (hn : d + 3 ≤ Fintype.card V)
    {v w : V} (hvw : v ≠ w)
    (hadj : s(v, w) ∉ E) (hv : (nb E v).Nonempty) (hw : (nb E w).Nonempty)
    (hwd : (nb E w).card ≤ d + 1) (hT : GI κ (twin E v w : Set (Sym2 V)))
    (hTc : ¬ ∃ σ : Equiv.Perm V, (twin E v w : Set (Sym2 V)) =
      Sym2.map σ '' (E : Set (Sym2 V))) :
    ∃ M : Matroid (Sym2 (Fin (Fintype.card V))),
      IsAbstractRigidityMatroid d M ∧ IsSymmetricMatroid M ∧
      ¬ ∃ (N : ℕ) (F : ∀ m : ℕ, Matroid (Sym2 (Fin m))),
        IsRigidityFamily d N F ∧ N ≤ Fintype.card V ∧ F (Fintype.card V) = M := by
  classical
  let ε : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hd' : d ≤ Fintype.card (Fin (Fintype.card V)) := by rw [Fintype.card_fin]; omega
  have hA := modMatroid_abstract (h.transport ε) hκ hd' (by omega)
  refine ⟨modMatroid (h.transport ε) hκ hd', hA, modMatroid_symm _ _ _, ?_⟩
  rintro ⟨N, F, ⟨hF1, hF2⟩, hN, hFM⟩
  obtain ⟨hM', hsym⟩ := hF1 (Fintype.card V + 1) (by omega)
  let S : Finset (Fin (Fintype.card V + 1)) := Finset.univ.erase (Fin.last _)
  have hS : S.card = Fintype.card V := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; rfl
  have hiso := hF2 (Fintype.card V) hN S hS
  rw [hFM] at hiso
  obtain ⟨j, j1, j2, j3⟩ := iso_induced hd hA hM' (by rw [Fintype.card_fin]; exact hn)
    (by rw [Fintype.card_fin]; exact hS) hiso
  have hEsub := (h.transport ε).sub
  have hcomp : ∀ X : Set (Sym2 V), Sym2.map j '' (Sym2.map ε '' X) = Sym2.map (j ∘ ε) '' X := by
    intro X
    rw [Set.image_image]
    refine Set.image_congr fun e _ => ?_
    rw [Sym2.map_map]
  have hcirc := modMatroid_circuit (h.transport ε) hκ hd'
  have hC : (F (Fintype.card V + 1)).IsCircuit (Sym2.map (j ∘ ε) '' (E : Set (Sym2 V))) := by
    rw [← hcomp, ← Finset.coe_image]
    rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
    refine ⟨⟨fun hh => hcirc.not_indep ((j3 _ hEsub).1 hh), ?_⟩, ?_⟩
    · rintro _ ⟨e, he, rfl⟩
      have := hEsub he
      induction e with | _ a b =>
      exact hM'.clique_subset Finset.univ
        (mem_clique.2 ⟨fun hh => (mem_clique.1 this).1 (j1 hh), by simp, by simp⟩)
    · rintro _ ⟨e, he, rfl⟩
      rw [← Set.image_singleton, ← Set.image_sdiff (Sym2.map.injective j1),
        j3 _ (Set.sdiff_subset.trans hEsub)]
      exact hcirc.sdiff_singleton_indep he
  refine twin_dependent' hM' hsym (by rw [Fintype.card_fin]; omega) (j1.comp ε.injective)
    (v' := Fin.last _) (fun x => Finset.ne_of_mem_erase (j2 (ε x))) h.sub hC hvw hadj hv hw hwd ?_
  have hTsub : Sym2.map ε '' (twin E v w : Set (Sym2 V)) ⊆ cliqueEdges Finset.univ := by
    rintro _ ⟨e, he, rfl⟩
    have h1 : e ∈ cliqueEdges (Finset.univ : Finset V) := by
      rcases Finset.mem_union.1 (Finset.mem_coe.1 he) with h' | h'
      · exact h.sub (Finset.mem_filter.1 h').1
      · obtain ⟨y, hy, rfl⟩ := mem_star.1 h'
        refine mem_clique.2 ⟨?_, by simp, by simp⟩
        rintro rfl; exact hadj (mem_nb.1 hy)
    induction e with | _ a b =>
    exact mem_clique.2 ⟨fun hh => (mem_clique.1 h1).1 (ε.injective hh), by simp, by simp⟩
  rw [← hcomp, j3 _ hTsub, modMatroid_indep]
  refine ⟨hTsub, hT.map ε, ?_⟩
  rintro ⟨σ, hσ⟩
  apply hTc
  refine ⟨(ε.trans σ).trans ε.symm, ?_⟩
  apply (Sym2.map.injective ε.injective).image_injective
  rw [hσ, Finset.coe_image, Set.image_image, Set.image_image]
  refine Set.image_congr fun e _ => ?_
  simp only [Sym2.map_map]
  congr 1
  ext x; simp

/-! the cone over the zigzag graph -/

variable {C U : Type} [DecidableEq C] [Fintype C] [DecidableEq U] [Fintype U]

lemma nb_cone_inr {H : Finset (Sym2 U)} (hH : (H : Set (Sym2 U)) ⊆ cliqueEdges Finset.univ)
    (u : U) : (nb (cone C H) (Sum.inr u)).card = Fintype.card C + (nb H u).card := by
  have : nb (cone C H) (Sum.inr u) = (Finset.univ : Finset C).disjSum (nb H u) := by
    ext x
    rw [mem_nb]
    rcases x with i | w
    · rw [Sym2.eq_swap, mem_cone_inl]; simp
    · rw [mem_cone_inr hH]; simp [mem_nb]
  rw [this, Finset.card_disjSum, Finset.card_univ]

lemma nb_cone_inl {H : Finset (Sym2 U)} (i : C) :
    (nb (cone C H) (Sum.inl i)).card = Fintype.card C + Fintype.card U - 1 := by
  have : nb (cone C H) (Sum.inl i) = Finset.univ.erase (Sum.inl i) := by
    ext x
    rw [mem_nb, mem_cone_inl]
    simp [eq_comm]
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_sum]

end Final

/-- **Conjecture 4.1 of Dewar and Vermant is true.** For `d = m + 2` and every `s ≥ 4` there is a
matroid as required on `n = m + 2s + 2` vertices. -/
theorem main (m s : ℕ) (hs : 4 ≤ s) :
    ∃ M : Matroid (Sym2 (Fin (m + (2 * s + 2)))),
      IsAbstractRigidityMatroid (m + 2) M ∧ IsSymmetricMatroid M ∧
      ¬ ∃ (N : ℕ) (F : ∀ k : ℕ, Matroid (Sym2 (Fin k))),
        IsRigidityFamily (m + 2) N F ∧ N ≤ m + (2 * s + 2) ∧ F (m + (2 * s + 2)) = M := by
  classical
  let U := Fin (2 * s) ⊕ Bool
  let G : Finset (Sym2 U) := zig s
  have hG : (G : Set (Sym2 U)) ⊆ cliqueEdges Finset.univ := zig_sub
  have hstrong : Strong G := zig_strong (by omega)
  have hGc : G.card + 3 = 2 * Fintype.card U := zig_card (by omega)
  have hU : Fintype.card U = 2 * s + 2 := by simp [U]
  have hV : Fintype.card (Fin m ⊕ U) = m + (2 * s + 2) := by
    rw [Fintype.card_sum, hU, Fintype.card_fin]
  have hκ3 : Fintype.card (Fin 3) = 3 := by simp
  have hκ : Fintype.card (Fin m ⊕ Fin 3) = m + 2 + 1 := by simp
  have sparse_GI : ∀ H : Finset (Sym2 U), (H : Set (Sym2 U)) ⊆ cliqueEdges Finset.univ →
      Sparse H → GI (Fin 3) (H : Set (Sym2 U)) := fun H hH hH' =>
    laman hκ3 _ Finset.univ rfl H (fun e he => mem_cliqueFin.2 (hH he)) hH'
  let E : Finset (Sym2 (Fin m ⊕ U)) := cone (Fin m) G
  have hEsub : (E : Set (Sym2 (Fin m ⊕ U))) ⊆ cliqueEdges Finset.univ := fun e he =>
    mem_cliqueFin.1 (Finset.mem_filter.1 (Finset.mem_coe.1 he)).1
  -- degrees
  have degG : ∀ u : U, (nb G u).card = 3 ∨ (nb G u).card = s + 1 := by
    rintro (i | b)
    · exact Or.inl (nb_path (by omega) i)
    · exact Or.inr (nb_hub (by omega) b)
  have degE : ∀ x, (nb E x).card = m + 3 ∨ (nb E x).card = m + (s + 1) ∨
      (nb E x).card = m + (2 * s + 1) := by
    rintro (i | u)
    · right; right
      rw [nb_cone_inl, hU, Fintype.card_fin]; omega
    · rw [nb_cone_inr hG, Fintype.card_fin]
      rcases degG u with h | h <;> rw [h] <;> simp
  have hgap : Gap E := by
    intro x y
    rcases degE x with h | h | h <;> rcases degE y with h' | h' | h' <;> rw [h, h'] <;> omega
  -- number of edges
  have hEc : E.card + (m + 2 + 1).choose 2 = (m + 2) * Fintype.card (Fin m ⊕ U) := by
    have h1 := handshake E hEsub
    have h2 := handshake G hG
    rw [Fintype.sum_sum_type] at h1
    simp only [E, nb_cone_inl, nb_cone_inr hG, Finset.sum_add_distrib, h2, Finset.sum_const,
      Finset.card_univ, hU, Fintype.card_fin, smul_eq_mul] at h1
    rw [hU] at hGc
    have h3 := choose_aux (m + 2)
    have h4 : 2 * (m + 2 + 1).choose 2 = (m + 3) * (m + 2) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 3)).two_dvd
    rw [hV]
    have h5 : m + (2 * s + 2) - 1 = m + 2 * s + 1 := by omega
    rw [h5] at h1
    change _ = 2 * E.card at h1
    nlinarith
  have hne : ∃ g ∈ cliqueEdges (Finset.univ : Finset (Fin m ⊕ U)), g ∉ E := by
    refine ⟨s(Sum.inr (Sum.inr false), Sum.inr (Sum.inr true)),
      mem_clique.2 ⟨fun h => Bool.noConfusion (Sum.inr_injective (Sum.inr_injective h)), by simp,
        by simp⟩, ?_⟩
    rw [mem_cone_inr hG, mem_zig]; simp [zadj]
  have hacc : Acceptable (Fin m ⊕ Fin 3) (m + 2) E := by
    refine ⟨hEsub, hEc, ?_, hne, ?_, ?_⟩
    · have h3 := choose_aux (m + 3)
      rw [hV] at hEc
      have h4 : (m + 3) * (m + 3) ≤ (m + 2) * (m + (2 * s + 2)) := by nlinarith
      have h5 : m + 2 + 2 = m + 3 + 1 := rfl
      have h6 : m + 2 + 1 = m + 3 := rfl
      rw [h6] at hEc
      rw [h5]
      omega
    · intro f hf g hg hgE
      -- `g` is a non-edge of the base graph
      obtain ⟨u, w, rfl⟩ : ∃ u w : U, g = s(Sum.inr u, Sum.inr w) := by
        induction g with | _ x y =>
        rcases x with i | u
        · exact absurd (mem_cone_inl.2 (mem_clique.1 hg).1) hgE
        rcases y with i | w
        · rw [Sym2.eq_swap] at hgE
          exact absurd (mem_cone_inl.2 (mem_clique.1 hg).1.symm) hgE
        · exact ⟨u, w, rfl⟩
      have hgG : s(u, w) ∉ G := fun h => hgE ((mem_cone_inr hG).2 h)
      have huw : u ≠ w := fun h => (mem_clique.1 hg).1 (by rw [h])
      let H : Finset (Sym2 U) := insert s(u, w) G
      have hH : (H : Set (Sym2 U)) ⊆ cliqueEdges Finset.univ := by
        rw [Finset.coe_insert]
        exact Set.insert_subset (mem_clique.2 ⟨huw, by simp, by simp⟩) hG
      have h1 := GI_cone_del (C := Fin m) (κ := Fin 3) hH
        (fun e he => sparse_GI _ ((Finset.coe_subset.2 (Finset.erase_subset _ _)).trans hH)
          (exch_sparse hstrong hGc hgG he))
        (fun x => by
          have h2 : 0 < (nb G x).card := by rcases degG x with h | h <;> omega
          obtain ⟨y, hy⟩ := Finset.card_pos.1 h2
          exact ⟨y, mem_nb.2 (Finset.mem_insert_of_mem (mem_nb.1 hy))⟩)
        ⟨_, Finset.mem_insert_self _ _⟩ (e := f) (cone_mono (Finset.subset_insert _ _) hf)
      refine h1.mono (Set.insert_subset ⟨?_, ?_⟩ ?_)
      · exact Finset.mem_coe.2 ((mem_cone_inr hH).2 (Finset.mem_insert_self _ _))
      · rintro h; exact hgE (Set.mem_singleton_iff.1 h ▸ hf)
      · exact Set.sdiff_subset_sdiff_left
          (Finset.coe_subset.2 (cone_mono (Finset.subset_insert _ _)))
    · intro f hf g hg hgE σ hσ
      apply hgap.not_copy hf (hEsub hf).1 hgE
      exact ⟨σ, by rw [Finset.coe_insert, Finset.coe_erase]; exact hσ⟩
  -- the twins
  let v0 : U := Sum.inl ⟨1, by omega⟩
  let w0 : U := Sum.inl ⟨4, by omega⟩
  let z0 : U := Sum.inl ⟨0, by omega⟩
  have hvw0 : s(v0, w0) ∉ G := by rw [mem_zig]; simp [zadj, v0, w0]
  have hvz0 : s(v0, z0) ∈ G := by rw [mem_zig]; simp [zadj, v0, z0]
  have hzw0 : s(z0, w0) ∉ G := by rw [mem_zig]; simp [zadj, z0, w0]
  have hne0 : v0 ≠ w0 := fun h => by
    have := congrArg Fin.val (Sum.inl_injective h); simp at this
  have hnez : z0 ≠ w0 := fun h => by
    have := congrArg Fin.val (Sum.inl_injective h); simp at this
  have hloop : s(v0, v0) ∉ G := fun h => (mem_clique.1 (hG h)).1 rfl
  have hTs : Sparse (twin G v0 w0) :=
    twin_sparse hstrong hGc hne0 hvw0 hloop (nb_path (by omega) _).le
  have hTsub : (twin G v0 w0 : Set (Sym2 U)) ⊆ cliqueEdges Finset.univ := by
    intro e he
    rcases Finset.mem_union.1 (Finset.mem_coe.1 he) with h | h
    · exact hG (Finset.mem_filter.1 h).1
    · obtain ⟨y, hy, rfl⟩ := mem_star.1 h
      refine mem_clique.2 ⟨?_, by simp, by simp⟩
      rintro rfl; exact hvw0 (mem_nb.1 hy)
  have hTcone : twin E (Sum.inr v0) (Sum.inr w0) ⊆ cone (Fin m) (twin G v0 w0) := by
    have aux : ∀ x : U, s((Sum.inr w0 : Fin m ⊕ U), Sum.inr x) ∉ del E (Sum.inr w0) :=
      fun x h => (Finset.mem_filter.1 h).2 (by simp)
    intro e he
    rcases Finset.mem_union.1 he with h | h
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
      refine Finset.mem_filter.2 ⟨mem_cliqueFin.2 (hEsub h1), ?_⟩
      rintro u w rfl
      refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨(mem_cone_inr hG).1 h1, ?_⟩)
      simpa using h2
    · obtain ⟨y, hy, rfl⟩ := mem_star.1 h
      rw [mem_nb] at hy
      rcases y with i | u
      · rw [Sym2.eq_swap]; exact mem_cone_inl.2 (by simp)
      · rw [mem_cone_inr hTsub]
        exact Finset.mem_union_right _ (mk_mem_star.2 (mem_nb.2 ((mem_cone_inr hG).1 hy)))
  have nbc : ∀ i, (nb E (Sum.inr (Sum.inl i : U))).card = m + 3 := by
    intro i
    rw [nb_cone_inr hG, Fintype.card_fin]
    exact congrArg _ (nb_path (by omega) i)
  have := not_in_family (by omega : 2 ≤ m + 2) hacc hκ (by rw [hV]; omega)
    (v := Sum.inr v0) (w := Sum.inr w0) (fun h => hne0 (Sum.inr_injective h))
    (fun h => hvw0 ((mem_cone_inr hG).1 h))
    (Finset.card_pos.1 (by rw [nbc]; omega)) (Finset.card_pos.1 (by rw [nbc]; omega))
    (nbc _).le ((GI_cone (sparse_GI _ hTsub hTs)).mono (Finset.coe_subset.2 hTcone))
    (hgap.twin_not_copy (z := Sum.inr z0) ((mem_cone_inr hG).2 hvz0)
      (fun h => hzw0 ((mem_cone_inr hG).1 h)) (fun h => hnez (Sum.inr_injective h)))
  rw [hV] at this
  exact this

theorem solution : statement := by
  intro d hd
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  refine Set.infinite_of_injective_forall_mem (f := fun s : ℕ => m + (2 * (s + 4) + 2)) ?_ ?_
  · intro a b h
    simp only at h
    omega
  · intro s
    exact ⟨by omega, main m (s + 4) (by omega)⟩

end Problems.A2610_12036_02
