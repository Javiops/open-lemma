import Problems.A2607_09624_01.Statement

namespace Problems.A2607_09624_01

open SimpleGraph

/-! ### Straight line drawings -/

lemma planar_of_straight {V : Type*} (G : SimpleGraph V) (p : V → ℝ × ℝ)
    (hp : Function.Injective p) (hdeg : ∀ v, ∃ u, G.Adj v u)
    (hc : ∀ u v u' v', G.Adj u v → G.Adj u' v' → s(u, v) ≠ s(u', v') →
      ∀ P, P ∈ segment ℝ (p u) (p v) → P ∈ segment ℝ (p u') (p v') →
        ∃ c, c ∈ s(u, v) ∧ c ∈ s(u', v') ∧ P = p c) : IsPlanar G := by
  have hA : ∀ u v, convexHull ℝ (p '' {x | x ∈ s(u, v)}) = segment ℝ (p u) (p v) := by
    intro u v
    rw [← convexHull_pair]
    congr 1
    ext P
    simp only [Set.mem_image, Set.mem_ofPred_eq, Sym2.mem_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨u, Or.inl rfl, rfl⟩
      · exact ⟨v, Or.inr rfl, rfl⟩
  have hcross : ∀ e ∈ G.edgeSet, ∀ e' ∈ G.edgeSet, e ≠ e' →
      ∀ P ∈ convexHull ℝ (p '' {x | x ∈ e}) ∩ convexHull ℝ (p '' {x | x ∈ e'}),
        ∃ v, v ∈ e ∧ v ∈ e' ∧ P = p v := by
    intro e he e' he' hne P hP
    induction e using Sym2.ind with | _ u v
    induction e' using Sym2.ind with | _ u' v'
    rw [hA, hA] at hP
    exact hc u v u' v' he he' hne P hP.1 hP.2
  refine ⟨p, fun e => convexHull ℝ (p '' {x | x ∈ e}), hp, ?_, ?_, hcross⟩
  · intro u v huv
    refine ⟨⟨⟨fun t => AffineMap.lineMap (p u) (p v) (t : ℝ), by
      simp only [AffineMap.lineMap_apply_module]; fun_prop⟩, by simp, by simp⟩, ?_, ?_⟩
    · intro s t hst
      have h1 : AffineMap.lineMap (p u) (p v) (s : ℝ) = AffineMap.lineMap (p u) (p v) (t : ℝ) := hst
      exact Subtype.ext (AffineMap.lineMap_injective ℝ (hp.ne huv.ne) h1)
    · show convexHull ℝ (p '' {x | x ∈ s(u, v)}) = _
      rw [hA, segment_eq_image_lineMap]
      ext P
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, ht⟩, rfl⟩
      · rintro ⟨t, rfl⟩
        exact ⟨t, t.2, rfl⟩
  · intro e he v hv
    by_contra hve
    obtain ⟨u, hu⟩ := hdeg v
    have hne : e ≠ s(v, u) := by
      rintro rfl
      exact hve (Sym2.mem_mk_left v u)
    have hv' : p v ∈ convexHull ℝ (p '' {x | x ∈ s(v, u)}) :=
      subset_convexHull ℝ _ ⟨v, Sym2.mem_mk_left v u, rfl⟩
    obtain ⟨c, hc1, _, hc3⟩ := hcross e he _ hu hne (p v) ⟨hv, hv'⟩
    exact hve (hp hc3 ▸ hc1)

/-! ### The construction -/

/-- Names of vertices: hubs `H_0, …, H_k`, members of the blown up classes, and the extra vertex. -/
inductive U : Type
  | hub : ℕ → U
  | cls : ℕ → ℕ → U
  | w : U
  deriving DecidableEq

open U

/-- Oriented adjacency of the construction. -/
def R (k : ℕ) : U → U → Prop
  | hub a, hub b => a = 0 ∧ b = k
  | hub a, cls i _ => i < k ∧ (a = i ∨ a = i + 1)
  | w, hub a => a = 0 ∨ a = k
  | w, cls i j => j = 0 ∧ (i = 0 ∨ i + 1 = k)
  | _, _ => False

/-- The graph on all names. -/
def GG (k : ℕ) : SimpleGraph U := SimpleGraph.fromRel (R k)

/-- Height of a hub. -/
noncomputable def hh (k i : ℕ) : ℝ := if i = 0 ∨ i = k then 0 else 2

/-- Height of a class vertex. -/
noncomputable def tt (k i j : ℕ) : ℝ := if j = 0 ∧ (i = 0 ∨ i + 1 = k) then 1 else j + 2

/-- The drawing. -/
noncomputable def pos (k : ℕ) : U → ℝ × ℝ
  | hub i => (2 * i, hh k i)
  | cls i j => (2 * i + 1, tt k i j)
  | w => (k, 1)

lemma tt_inj {k i j j' : ℕ} (e : tt k i j = tt k i j') : j = j' := by
  unfold tt at e
  have h1 : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have h2 : (0:ℝ) ≤ j' := Nat.cast_nonneg _
  split_ifs at e with a b b
  · omega
  · linarith
  · linarith
  · exact_mod_cast (by linarith : (j:ℝ) = j')

lemma pos_inj {k : ℕ} (hk : 3 ≤ k) : Function.Injective (pos k) := by
  intro u v e
  rcases u with a | ⟨i, j⟩ | _ <;> rcases v with b | ⟨i', j'⟩ | _ <;>
    simp only [pos, Prod.mk.injEq] at e <;> obtain ⟨e1, e2⟩ := e
  · have : a = b := by exact_mod_cast (by linarith : (a:ℝ) = b)
    rw [this]
  · exfalso
    have : 2 * a = 2 * i' + 1 := by exact_mod_cast e1
    omega
  · unfold hh at e2; split_ifs at e2 <;> norm_num at e2
  · exfalso
    have : 2 * i + 1 = 2 * b := by exact_mod_cast e1
    omega
  · have : i = i' := by exact_mod_cast (by linarith : (i:ℝ) = i')
    subst this
    rw [tt_inj e2]
  · exfalso
    have h0 : 2 * i + 1 = k := by exact_mod_cast e1
    unfold tt at e2
    split_ifs at e2 with c
    · omega
    · have : (0:ℝ) ≤ j := Nat.cast_nonneg _
      linarith
  · unfold hh at e2; split_ifs at e2 <;> norm_num at e2
  · exfalso
    have h0 : k = 2 * i' + 1 := by exact_mod_cast e1
    unfold tt at e2
    split_ifs at e2 with c
    · omega
    · have : (0:ℝ) ≤ j' := Nat.cast_nonneg _
      linarith
  · rfl

lemma tt_ge (k i j : ℕ) : 1 ≤ tt k i j := by
  have : (0:ℝ) ≤ j := Nat.cast_nonneg _
  unfold tt; split_ifs <;> linarith

/-- Points of the edges between a hub and a class. -/
def Strut (k : ℕ) (u v : U) (P : ℝ × ℝ) : Prop :=
  ∃ (i j : ℕ) (s : ℝ), i < k ∧ 0 ≤ s ∧ s ≤ 1 ∧ v = cls i j ∧
    ((u = hub i ∧ P.1 = 2 * i + s ∧ P.2 = (1 - s) * hh k i + s * tt k i j) ∨
     (u = hub (i + 1) ∧ P.1 = 2 * i + 2 - s ∧ P.2 = (1 - s) * hh k (i + 1) + s * tt k i j))

/-- Points of the other five edges. -/
def Low (k : ℕ) (u v : U) (P : ℝ × ℝ) : Prop :=
  (u = hub 0 ∧ v = hub k ∧ P.2 = 0) ∨
  (u = w ∧ v = hub 0 ∧ 0 ≤ P.1 ∧ P.1 ≤ k ∧ k * P.2 = P.1) ∨
  (u = w ∧ v = hub k ∧ k ≤ P.1 ∧ P.1 ≤ 2 * k ∧ k * P.2 = 2 * k - P.1) ∨
  (u = w ∧ v = cls 0 0 ∧ 1 ≤ P.1 ∧ P.1 ≤ k ∧ P.2 = 1) ∨
  (u = w ∧ v = cls (k - 1) 0 ∧ k ≤ P.1 ∧ P.1 ≤ 2 * k - 1 ∧ P.2 = 1)

lemma classify {k : ℕ} (hk : 3 ≤ k) {u v : U} (huv : R k u v) {P : ℝ × ℝ}
    (hP : P ∈ segment ℝ (pos k u) (pos k v)) : Strut k u v P ∨ Low k u v P := by
  obtain ⟨a, s, ha, hs, has, rfl⟩ := hP
  obtain rfl : a = 1 - s := by linarith
  have hkR : (3:ℝ) ≤ k := by exact_mod_cast hk
  rcases u with a | ⟨i, j⟩ | _ <;> rcases v with b | ⟨i', j'⟩ | _ <;> simp only [R] at huv
  · obtain ⟨rfl, rfl⟩ := huv
    right; left
    refine ⟨rfl, rfl, ?_⟩
    simp [pos, hh]
  · left
    obtain ⟨hi, h | h⟩ := huv <;> subst h
    · refine ⟨_, j', s, hi, hs, by linarith, rfl, Or.inl ⟨rfl, ?_, ?_⟩⟩ <;> simp [pos] <;> ring
    · refine ⟨_, j', s, hi, hs, by linarith, rfl, Or.inr ⟨rfl, ?_, ?_⟩⟩ <;> simp [pos] <;> ring
  · right
    rcases huv with h | h <;> subst h
    · right; left
      refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> simp [pos, hh] <;> nlinarith
    · right; right; left
      refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> simp [pos, hh] <;> nlinarith
  · right
    obtain ⟨rfl, h | h⟩ := huv
    · subst h
      right; right; right; left
      refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> simp [pos, tt] <;> nlinarith
    · right; right; right; right
      have h1 : i' = k - 1 := by omega
      have h2 : (i':ℝ) = k - 1 := by
        have : (i':ℝ) + 1 = k := by exact_mod_cast h
        linarith
      refine ⟨rfl, by rw [h1], ?_, ?_, ?_⟩ <;> simp [pos, tt, h, h2] <;> nlinarith

/-- Where struts can meet the low part. -/
lemma strut_low {k : ℕ} (hk : 3 ≤ k) {u v : U} {P : ℝ × ℝ} (hs : Strut k u v P) :
    (u = hub 0 ∧ P = pos k (hub 0)) ∨ (u = hub k ∧ P = pos k (hub k)) ∨
    (v = cls 0 0 ∧ P = pos k (cls 0 0)) ∨ (v = cls (k - 1) 0 ∧ P = pos k (cls (k - 1) 0)) ∨
    (0 < P.2 ∧ 0 < P.1 ∧ P.1 < 2 * k ∧
      (1 < P.2 ∨ (P.1 < 1 ∧ P.1 ≤ P.2) ∨ (2 * k - 1 < P.1 ∧ 2 * k - P.1 ≤ P.2))) := by
  obtain ⟨i, j, s, hi, hs0, hs1, rfl, h⟩ := hs
  obtain ⟨x, y⟩ := P
  have ht := tt_ge k i j
  have hkR : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hiR : (i:ℝ) + 1 ≤ k := by exact_mod_cast hi
  have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have hc1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
  -- the end at the class vertex
  have key1 : s = 1 → (x = 2 * i + 1 ∧ y = tt k i j) →
      (cls i j = cls 0 0 ∧ (x, y) = pos k (cls 0 0)) ∨
      (cls i j = cls (k - 1) 0 ∧ (x, y) = pos k (cls (k - 1) 0)) ∨
      (0 < y ∧ 0 < x ∧ x < 2 * k ∧
        (1 < y ∨ (x < 1 ∧ x ≤ y) ∨ (2 * k - 1 < x ∧ 2 * k - x ≤ y))) := by
    rintro - ⟨hx, hy⟩
    by_cases c : j = 0 ∧ (i = 0 ∨ i + 1 = k)
    · obtain ⟨rfl, rfl | h⟩ := c
      · left; exact ⟨rfl, by simp [pos, hx, hy]⟩
      · right; left
        have : i = k - 1 := by omega
        subst this
        exact ⟨rfl, by simp only [pos, hx, hy]⟩
    · right; right
      have : tt k i j = j + 2 := by unfold tt; rw [if_neg c]
      exact ⟨by linarith, by linarith, by linarith, Or.inl (by linarith)⟩
  rcases h with ⟨rfl, hx, hy⟩ | ⟨rfl, hx, hy⟩ <;> simp only at hx hy ⊢
  · by_cases c : i = 0
    · subst c
      have e : hh k 0 = 0 := by simp [hh]
      rw [e] at hy
      rcases eq_or_lt_of_le hs0 with rfl | hs0
      · left; refine ⟨rfl, ?_⟩; simp [pos, hx, hy, e]
      · rcases eq_or_lt_of_le hs1 with rfl | hs1
        · exact Or.inr (Or.inr (key1 rfl ⟨by linarith, by linarith⟩))
        · right; right; right; right
          push_cast at hx
          refine ⟨by nlinarith, by linarith, by linarith, Or.inr (Or.inl ⟨by linarith, by nlinarith⟩)⟩
    · have e : hh k i = 2 := by unfold hh; rw [if_neg (by omega)]
      rw [e] at hy
      have : (1:ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
      rcases eq_or_lt_of_le hs1 with rfl | hs1
      · exact Or.inr (Or.inr (key1 rfl ⟨by linarith, by linarith⟩))
      · right; right; right; right
        have : 1 < y := by nlinarith
        exact ⟨by linarith, by linarith, by linarith, Or.inl this⟩
  · by_cases c : i + 1 = k
    · have c' : (i:ℝ) + 1 = k := by exact_mod_cast c
      have e : hh k (i + 1) = 0 := by simp [hh, c]
      rw [e] at hy
      rcases eq_or_lt_of_le hs0 with rfl | hs0
      · right; left
        refine ⟨by rw [c], ?_⟩
        rw [← c]
        simp only [pos, Prod.mk.injEq]
        rw [← c] at e
        push_cast
        constructor
        · linarith
        · rw [hy, e]; ring
      · rcases eq_or_lt_of_le hs1 with rfl | hs1
        · exact Or.inr (Or.inr (key1 rfl ⟨by linarith, by linarith⟩))
        · right; right; right; right
          refine ⟨by nlinarith, by linarith, by linarith, Or.inr (Or.inr ⟨by linarith, by nlinarith⟩)⟩
    · have e : hh k (i + 1) = 2 := by unfold hh; rw [if_neg (by omega)]
      rw [e] at hy
      have : (i:ℝ) + 2 ≤ k := by exact_mod_cast (by omega : i + 2 ≤ k)
      rcases eq_or_lt_of_le hs1 with rfl | hs1
      · exact Or.inr (Or.inr (key1 rfl ⟨by linarith, by linarith⟩))
      · right; right; right; right
        have : 1 < y := by nlinarith
        exact ⟨by linarith, by linarith, by linarith, Or.inl this⟩

/-- Conclusion of the crossing lemma. -/
def Good (k : ℕ) (u v u' v' : U) (P : ℝ × ℝ) : Prop :=
  (u = u' ∧ v = v') ∨ ∃ c, (c = u ∨ c = v) ∧ (c = u' ∨ c = v') ∧ P = pos k c

lemma Good.symm {k : ℕ} {u v u' v' : U} {P : ℝ × ℝ} (h : Good k u v u' v' P) :
    Good k u' v' u v P := by
  rcases h with ⟨a, b⟩ | ⟨c, a, b, d⟩
  · exact Or.inl ⟨a.symm, b.symm⟩
  · exact Or.inr ⟨c, b, a, d⟩

lemma strut_strut {k : ℕ} {u v u' v' : U} {P : ℝ × ℝ} (h1 : Strut k u v P)
    (h2 : Strut k u' v' P) : Good k u v u' v' P := by
  obtain ⟨i, j, s, hi, hs0, hs1, rfl, h⟩ := h1
  obtain ⟨i', j', s', hi', hs0', hs1', rfl, h'⟩ := h2
  obtain ⟨x, y⟩ := P
  have tri : i = i' ∨ i + 1 = i' ∨ i' + 1 = i ∨ i + 2 ≤ i' ∨ i' + 2 ≤ i := by omega
  rcases h with ⟨rfl, hx, hy⟩ | ⟨rfl, hx, hy⟩ <;> rcases h' with ⟨rfl, hx', hy'⟩ | ⟨rfl, hx', hy'⟩ <;>
    simp only at hx hy hx' hy'
  · rcases tri with rfl | rfl | rfl | h | h
    · obtain rfl : s = s' := by linarith
      rcases eq_or_lt_of_le hs0 with rfl | hs0
      · exact Or.inr ⟨hub i, by simp, by simp, by simp [pos, hx, hy]⟩
      · have : tt k i j = tt k i j' := by
          have : s * tt k i j = s * tt k i j' := by linarith
          exact mul_left_cancel₀ hs0.ne' this
        exact Or.inl ⟨rfl, by rw [tt_inj this]⟩
    · push_cast at hx'; linarith
    · push_cast at hx; linarith
    · have : (i:ℝ) + 2 ≤ i' := by exact_mod_cast h
      linarith
    · have : (i':ℝ) + 2 ≤ i := by exact_mod_cast h
      linarith
  · rcases tri with rfl | rfl | rfl | h | h
    · obtain rfl : s = 1 := by linarith
      obtain rfl : s' = 1 := by linarith
      have : tt k i j = tt k i j' := by linarith
      obtain rfl := tt_inj this
      exact Or.inr ⟨cls i j, by simp, by simp, by simp [pos, hx, hy]⟩
    · push_cast at hx'; linarith
    · push_cast at hx
      obtain rfl : s = 0 := by linarith
      refine Or.inr ⟨hub (i' + 1), by simp, by simp, ?_⟩
      simp only [pos, Prod.mk.injEq]; push_cast
      constructor <;> linarith
    · have : (i:ℝ) + 2 ≤ i' := by exact_mod_cast h
      linarith
    · have : (i':ℝ) + 2 ≤ i := by exact_mod_cast h
      linarith
  · rcases tri with rfl | rfl | rfl | h | h
    · obtain rfl : s = 1 := by linarith
      obtain rfl : s' = 1 := by linarith
      have : tt k i j = tt k i j' := by linarith
      obtain rfl := tt_inj this
      exact Or.inr ⟨cls i j, by simp, by simp, by simp only [pos, Prod.mk.injEq]; constructor <;> linarith⟩
    · push_cast at hx'
      obtain rfl : s = 0 := by linarith
      refine Or.inr ⟨hub (i + 1), by simp, by simp, ?_⟩
      simp only [pos, Prod.mk.injEq]; push_cast
      constructor <;> linarith
    · push_cast at hx; linarith
    · have : (i:ℝ) + 2 ≤ i' := by exact_mod_cast h
      linarith
    · have : (i':ℝ) + 2 ≤ i := by exact_mod_cast h
      linarith
  · rcases tri with rfl | rfl | rfl | h | h
    · obtain rfl : s = s' := by linarith
      rcases eq_or_lt_of_le hs0 with rfl | hs0
      · refine Or.inr ⟨hub (i + 1), by simp, by simp, ?_⟩
        simp only [pos, Prod.mk.injEq]; push_cast
        constructor <;> linarith
      · have : tt k i j = tt k i j' := by
          have : s * tt k i j = s * tt k i j' := by linarith
          exact mul_left_cancel₀ hs0.ne' this
        exact Or.inl ⟨rfl, by rw [tt_inj this]⟩
    · push_cast at hx'; linarith
    · push_cast at hx; linarith
    · have : (i:ℝ) + 2 ≤ i' := by exact_mod_cast h
      linarith
    · have : (i':ℝ) + 2 ≤ i := by exact_mod_cast h
      linarith

lemma strut_low_good {k : ℕ} (hk : 3 ≤ k) {u v u' v' : U} {P : ℝ × ℝ} (h1 : Strut k u v P)
    (h2 : Low k u' v' P) : Good k u v u' v' P := by
  have hkR : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hc1 : ((k - 1 : ℕ) : ℝ) = k - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
  have hk0 : k ≠ 0 := by omega
  rcases strut_low hk h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, b, c, d⟩
  · have e : hh k 0 = 0 := by simp [hh]
    simp only [Low, pos, e, Nat.cast_zero] at h2
    rcases h2 with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h, _⟩ | ⟨rfl, rfl, h, _⟩ | ⟨rfl, rfl, h, _⟩
    · exact Or.inr ⟨hub 0, by simp, by simp, rfl⟩
    · exact Or.inr ⟨hub 0, by simp, by simp, rfl⟩
    all_goals linarith
  · have e : hh k k = 0 := by simp [hh]
    simp only [Low, pos, e] at h2
    rcases h2 with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, _, h, _⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, _, h, _⟩ |
      ⟨rfl, rfl, _, h, _⟩
    · exact Or.inr ⟨hub k, by simp, by simp, rfl⟩
    · linarith
    · exact Or.inr ⟨hub k, by simp, by simp, rfl⟩
    all_goals linarith
  · have e : tt k 0 0 = 1 := by simp [tt]
    simp only [Low, pos, e, Nat.cast_zero] at h2
    rcases h2 with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, _, _, h⟩ | ⟨rfl, rfl, h, _⟩ | ⟨rfl, rfl, h, _⟩ |
      ⟨rfl, rfl, h, _⟩
    · linarith
    · linarith
    · linarith
    · exact Or.inr ⟨cls 0 0, by simp, by simp, rfl⟩
    · linarith
  · have e : tt k (k - 1) 0 = 1 := by unfold tt; simp; omega
    simp only [Low, pos, e, hc1] at h2
    rcases h2 with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, _, h, _⟩ | ⟨rfl, rfl, _, _, h⟩ | ⟨rfl, rfl, _, h, _⟩ |
      ⟨rfl, rfl, h, _⟩
    · linarith
    · linarith
    · linarith
    · linarith
    · exact Or.inr ⟨cls (k - 1) 0, by simp, by simp, rfl⟩
  · exfalso
    obtain ⟨x, y⟩ := P
    simp only [Low] at *
    rcases h2 with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h, h', h''⟩ | ⟨rfl, rfl, h, h', h''⟩ |
      ⟨rfl, rfl, h, h', h''⟩ | ⟨rfl, rfl, h, h', h''⟩
    · linarith
    · rcases d with d | ⟨d, d'⟩ | ⟨d, d'⟩ <;> nlinarith
    · rcases d with d | ⟨d, d'⟩ | ⟨d, d'⟩ <;> nlinarith
    · rcases d with d | ⟨d, d'⟩ | ⟨d, d'⟩ <;> linarith
    · rcases d with d | ⟨d, d'⟩ | ⟨d, d'⟩ <;> linarith

lemma low_low {k : ℕ} (hk : 3 ≤ k) {u v u' v' : U} {P : ℝ × ℝ} (h1 : Low k u v P)
    (h2 : Low k u' v' P) : Good k u v u' v' P := by
  have hkR : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0:ℝ) < k := by linarith
  obtain ⟨x, y⟩ := P
  have e0 : hh k 0 = 0 := by simp [hh]
  have ek : hh k k = 0 := by simp [hh]
  have q0 : x = 0 → y = 0 → (x, y) = pos k (hub 0) := by
    rintro rfl rfl; simp [pos, e0]
  have qk : x = 2 * k → y = 0 → (x, y) = pos k (hub k) := by
    rintro rfl rfl; simp [pos, ek]
  have qw : x = k → y = 1 → (x, y) = pos k w := by
    rintro rfl rfl; simp [pos]
  have hy1 : (k:ℝ) * y = k → y = 1 := fun h => mul_left_cancel₀ hkp.ne' (by linarith)
  simp only [Low] at h1 h2
  rcases h1 with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h, h', h''⟩ | ⟨rfl, rfl, h, h', h''⟩ |
      ⟨rfl, rfl, h, h', h''⟩ | ⟨rfl, rfl, h, h', h''⟩ <;>
  rcases h2 with ⟨rfl, rfl, g⟩ | ⟨rfl, rfl, g, g', g''⟩ | ⟨rfl, rfl, g, g', g''⟩ |
      ⟨rfl, rfl, g, g', g''⟩ | ⟨rfl, rfl, g, g', g''⟩ <;>
  first
  | exact Or.inl ⟨rfl, rfl⟩
  | (exfalso; linarith)
  | (refine Or.inr ⟨w, by simp, by simp, qw (by linarith) (by linarith)⟩)
  | (refine Or.inr ⟨w, by simp, by simp, qw (by linarith) (hy1 (by linarith))⟩)
  | (refine Or.inr ⟨w, by simp, by simp, qw (by subst g''; linarith) (by linarith)⟩)
  | (refine Or.inr ⟨w, by simp, by simp, qw (by subst h''; linarith) (by linarith)⟩)
  | (refine Or.inr ⟨hub 0, by simp, by simp, q0 (by subst h; linarith) (by linarith)⟩)
  | (refine Or.inr ⟨hub 0, by simp, by simp, q0 (by subst g; linarith) (by linarith)⟩)
  | (refine Or.inr ⟨hub k, by simp, by simp, qk (by subst h; linarith) (by linarith)⟩)
  | (refine Or.inr ⟨hub k, by simp, by simp, qk (by subst g; linarith) (by linarith)⟩)

lemma crossing {k : ℕ} (hk : 3 ≤ k) {u v u' v' : U} (h : R k u v) (h' : R k u' v') {P : ℝ × ℝ}
    (hP : P ∈ segment ℝ (pos k u) (pos k v)) (hP' : P ∈ segment ℝ (pos k u') (pos k v')) :
    Good k u v u' v' P := by
  rcases classify hk h hP with a | a <;> rcases classify hk h' hP' with b | b
  · exact strut_strut a b
  · exact strut_low_good hk a b
  · exact (strut_low_good hk b a).symm
  · exact low_low hk a b

lemma crossing' {k : ℕ} (hk : 3 ≤ k) {u v u' v' : U} (h : (GG k).Adj u v) (h' : (GG k).Adj u' v')
    (hne : s(u, v) ≠ s(u', v')) {P : ℝ × ℝ}
    (hP : P ∈ segment ℝ (pos k u) (pos k v)) (hP' : P ∈ segment ℝ (pos k u') (pos k v')) :
    ∃ c, c ∈ s(u, v) ∧ c ∈ s(u', v') ∧ P = pos k c := by
  have fin : ∀ {u v u' v'}, s(u, v) ≠ s(u', v') → Good k u v u' v' P →
      ∃ c, c ∈ s(u, v) ∧ c ∈ s(u', v') ∧ P = pos k c := by
    rintro u v u' v' hne (⟨rfl, rfl⟩ | ⟨c, a, b, d⟩)
    · exact absurd rfl hne
    · exact ⟨c, Sym2.mem_iff.2 a, Sym2.mem_iff.2 b, d⟩
  simp only [GG, SimpleGraph.fromRel_adj] at h h'
  have sw : ∀ {u v}, P ∈ segment ℝ (pos k u) (pos k v) → P ∈ segment ℝ (pos k v) (pos k u) := by
    intro u v h; rwa [segment_symm]
  rcases h.2 with a | a <;> rcases h'.2 with b | b
  · exact fin hne (crossing hk a b hP hP')
  · rw [Sym2.eq_swap (a := u')] at hne ⊢
    exact fin hne (crossing hk a b hP (sw hP'))
  · rw [Sym2.eq_swap (a := u)] at hne ⊢
    exact fin hne (crossing hk a b (sw hP) hP')
  · rw [Sym2.eq_swap (a := u), Sym2.eq_swap (a := u')] at hne ⊢
    exact fin hne (crossing hk a b (sw hP) (sw hP'))

lemma planar_comap {k : ℕ} (hk : 3 ≤ k) {V : Type*} (φ : V → U) (hφ : Function.Injective φ)
    (hdeg : ∀ v, ∃ u, (GG k).Adj (φ v) (φ u)) : IsPlanar ((GG k).comap φ) := by
  refine planar_of_straight _ (fun v => pos k (φ v)) ((pos_inj hk).comp hφ) hdeg ?_
  intro u v u' v' h h' hne P hP hP'
  have hne' : s(φ u, φ v) ≠ s(φ u', φ v') := by
    intro e
    apply hne
    exact Sym2.map.injective hφ (by simpa using e)
  obtain ⟨c, hc, hc', rfl⟩ := crossing' hk h h' hne' hP hP'
  have key : ∀ {a b : V}, c ∈ s(φ a, φ b) → ∃ d, d ∈ s(a, b) ∧ φ d = c := by
    intro a b hc
    rcases Sym2.mem_iff.1 hc with rfl | rfl
    · exact ⟨a, by simp, rfl⟩
    · exact ⟨b, by simp, rfl⟩
  obtain ⟨d, hd, rfl⟩ := key hc
  obtain ⟨d', hd', e⟩ := key hc'
  obtain rfl := hφ e
  exact ⟨d', hd, hd', rfl⟩

/-! ### The induced cycles -/

lemma cyc_adj {k : ℕ} (hk : 1 ≤ k) (a b : Fin (2 * k + 1)) :
    (cycleGraph (2 * k + 1)).Adj a b ↔ (a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
      (a.val = 0 ∧ b.val = 2 * k) ∨ (b.val = 0 ∧ a.val = 2 * k)) := by
  rw [cycleGraph_adj']
  have h1 := a.2
  have h2 := b.2
  have key : ∀ a b : Fin (2 * k + 1), (a - b).val = if b.val ≤ a.val then a.val - b.val
      else 2 * k + 1 + a.val - b.val := by
    intro a b
    split_ifs with h
    · exact Fin.sub_val_of_le h
    · rw [Fin.sub_def]
      have h1 := a.2
      have h2 := b.2
      show (2 * k + 1 - b.val + a.val) % (2 * k + 1) = _
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  rw [key, key]
  split_ifs <;> omega

/-- The cycles: `c i` is the member used in the `i`-th class; if `a` then `w` replaces `H_0`, and
if `b` then `w` replaces `H_k`. -/
def cyc (k : ℕ) (a b : Bool) (c : ℕ → ℕ) (q : ℕ) : U :=
  if q % 2 = 1 then cls (q / 2) (c (q / 2))
  else if (q = 0 ∧ a = true) ∨ (q = 2 * k ∧ b = true) then w else hub (q / 2)

/-- The admissible data for `cyc`. -/
def Adm (k : ℕ) (a b : Bool) (c : ℕ → ℕ) : Prop :=
  ¬ (a = true ∧ b = true) ∧ (a = true → c 0 = 0 ∧ c (k - 1) ≠ 0) ∧
    (b = true → c 0 ≠ 0 ∧ c (k - 1) = 0)

lemma cyc_inj {k : ℕ} (hk : 3 ≤ k) {a b : Bool} {c : ℕ → ℕ} (hA : Adm k a b c) {q r : ℕ}
    (e : cyc k a b c q = cyc k a b c r) : q = r := by
  obtain ⟨h1, -, -⟩ := hA
  unfold cyc at e
  split_ifs at e with p1 p2 p3 p4 p5 p6
  all_goals first
    | (simp only [U.cls.injEq] at e; omega)
    | (simp only [U.hub.injEq] at e; omega)
    | (rcases a <;> rcases b <;> simp_all)
    | cases e

lemma cyc_odd (k : ℕ) (a b : Bool) (c : ℕ → ℕ) (s : ℕ) :
    cyc k a b c (2 * s + 1) = cls s (c s) := by
  have h : (2 * s + 1) / 2 = s := by omega
  unfold cyc
  rw [ite_eq_left (by omega), h]

lemma cyc_even (k : ℕ) (a b : Bool) (c : ℕ → ℕ) (s : ℕ) :
    cyc k a b c (2 * s) = if (s = 0 ∧ a = true) ∨ (s = k ∧ b = true) then w else hub s := by
  have h : 2 * s / 2 = s := by omega
  have h0 : 2 * s = 0 ↔ s = 0 := by omega
  have h1 : 2 * s = 2 * k ↔ s = k := by omega
  unfold cyc
  rw [ite_eq_right (by omega), h]
  simp only [h0, h1]

lemma cyc_edge {k : ℕ} (hk : 3 ≤ k) {a b : Bool} {c : ℕ → ℕ} (hA : Adm k a b c) {q r : ℕ}
    (hq : q < 2 * k + 1) (hr : r < 2 * k + 1) :
    (GG k).Adj (cyc k a b c q) (cyc k a b c r) ↔ (q + 1 = r ∨ r + 1 = q ∨
      (q = 0 ∧ r = 2 * k) ∨ (r = 0 ∧ q = 2 * k)) := by
  have hne : cyc k a b c q ≠ cyc k a b c r ↔ q ≠ r :=
    ⟨fun h e => h (by rw [e]), fun h e => h (cyc_inj hk hA e)⟩
  obtain ⟨h1, h2, h3⟩ := hA
  have z : ∀ m, m = 0 → c m = c 0 := fun m h => by rw [h]
  have l : ∀ m, m + 1 = k → c m = c (k - 1) := fun m h => by
    rw [show m = k - 1 by omega]
  rw [GG, SimpleGraph.fromRel_adj, hne]
  clear hne
  have hq' : ∃ s, q = 2 * s ∨ q = 2 * s + 1 := ⟨q / 2, by omega⟩
  have hr' : ∃ s, r = 2 * s ∨ r = 2 * s + 1 := ⟨r / 2, by omega⟩
  obtain ⟨s, hs⟩ := hq'
  obtain ⟨t, ht⟩ := hr'
  have zq := z s
  have zr := z t
  have lq := l s
  have lr := l t
  clear z l
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
  simp only [cyc_odd, cyc_even] <;>
  generalize c s = cq at * <;>
  generalize c t = cr at * <;>
  generalize c 0 = c0 at * <;>
  generalize c (k - 1) = c1 at * <;>
  rcases a <;> rcases b <;>
  simp only [Bool.false_eq_true, and_false, or_false, false_or, and_true,
    ite_false, false_implies, true_implies, not_true, and_self, not_false_eq_true] at * <;>
  (try split_ifs) <;> simp only [R, or_false, false_or, and_false] <;>
  (try simp only [false_and, false_or, or_false, false_iff]) <;>
  first
  | omega
  | (constructor <;> intro h <;> omega)

/-- Extension of a choice by zero. -/
def ext {k : ℕ} {x : Fin k → ℕ} (c : ∀ i, Fin (x i)) (i : ℕ) : ℕ :=
  if h : i < k then (c ⟨i, h⟩).val else 0

/-- The vertex set of the cycle with data `a b c`. -/
def cset {V : Type*} (φ : V → U) (k : ℕ) (a b : Bool) (c : ℕ → ℕ) : Set V :=
  {v | ∃ q, q < 2 * k + 1 ∧ φ v = cyc k a b c q}

/-- The names that are used, for class sizes `x`. -/
def Valid {k : ℕ} (x : Fin k → ℕ) : U → Prop
  | hub i => i ≤ k
  | cls i j => ∃ h : i < k, j < x ⟨i, h⟩
  | w => True

lemma cyc_valid {k : ℕ} {x : Fin k → ℕ} (c : ∀ i, Fin (x i)) (a b : Bool) {q : ℕ}
    (hq : q < 2 * k + 1) : Valid x (cyc k a b (ext c) q) := by
  unfold cyc
  split_ifs with h1 h2
  · have h : q / 2 < k := by omega
    refine ⟨h, ?_⟩
    simp [ext, h]
  · trivial
  · show q / 2 ≤ k
    omega

lemma cset_iso {k : ℕ} (hk : 3 ≤ k) {x : Fin k → ℕ} {V : Type*} {φ : V → U}
    (hφ : Function.Injective φ) (hv : ∀ u, Valid x u → ∃ v, φ v = u) (a b : Bool)
    (c : ∀ i, Fin (x i)) (hA : Adm k a b (ext c)) :
    Nonempty ((((GG k).comap φ).induce (cset φ k a b (ext c))) ≃g cycleGraph (2 * k + 1)) := by
  choose g hg using fun q : Fin (2 * k + 1) => hv _ (cyc_valid c a b q.2)
  let F : Fin (2 * k + 1) → cset φ k a b (ext c) := fun q => ⟨g q, q.1, q.2, hg q⟩
  have hF : Function.Bijective F := by
    constructor
    · intro q r e
      have e1 : g q = g r := congrArg Subtype.val e
      have e2 := congrArg φ e1
      rw [hg, hg] at e2
      exact Fin.ext (cyc_inj hk hA e2)
    · rintro ⟨v, q, hq, e⟩
      refine ⟨⟨q, hq⟩, Subtype.ext (hφ ?_)⟩
      rw [e]
      exact hg ⟨q, hq⟩
  refine ⟨RelIso.symm ⟨Equiv.ofBijective F hF, ?_⟩⟩
  intro q r
  show (GG k).Adj (φ (g q)) (φ (g r)) ↔ _
  rw [hg, hg, cyc_edge hk hA q.2 r.2, cyc_adj (by omega)]

lemma bool_aux : ∀ a a' : Bool, (a = false ↔ a' = false) → a = a' := by decide

lemma cset_inj {k : ℕ} (hk : 3 ≤ k) {x : Fin k → ℕ} {V : Type*} {φ : V → U}
    (hv : ∀ u, Valid x u → ∃ v, φ v = u) {a b a' b' : Bool}
    {c c' : ∀ i, Fin (x i)} (hA : Adm k a b (ext c)) (hA' : Adm k a' b' (ext c'))
    (e : cset φ k a b (ext c) = cset φ k a' b' (ext c')) : a = a' ∧ b = b' ∧ c = c' := by
  have mem : ∀ u, Valid x u → ((∃ q, q < 2 * k + 1 ∧ u = cyc k a b (ext c) q) ↔
      (∃ q, q < 2 * k + 1 ∧ u = cyc k a' b' (ext c') q)) := by
    intro u hu
    obtain ⟨v, rfl⟩ := hv u hu
    exact Set.ext_iff.1 e v
  have hub0 : ∀ a b (c : ℕ → ℕ), (∃ q, q < 2 * k + 1 ∧ hub 0 = cyc k a b c q) ↔ a = false := by
    intro a b c
    constructor
    · rintro ⟨q, hq, e⟩
      unfold cyc at e
      split_ifs at e with h1 h2
      simp only [U.hub.injEq] at e
      have : q = 0 := by omega
      simpa [this] using fun h => h2 (Or.inl ⟨this, h⟩)
    · rintro rfl
      refine ⟨0, by omega, ?_⟩
      have : k ≠ 0 := by omega
      simp [cyc, this.symm]
      try (intro h; omega)
  have hubk : ∀ a b (c : ℕ → ℕ), (∃ q, q < 2 * k + 1 ∧ hub k = cyc k a b c q) ↔ b = false := by
    intro a b c
    constructor
    · rintro ⟨q, hq, e⟩
      unfold cyc at e
      split_ifs at e with h1 h2
      simp only [U.hub.injEq] at e
      have : q = 2 * k := by omega
      simpa [this] using fun h => h2 (Or.inr ⟨this, h⟩)
    · rintro rfl
      refine ⟨2 * k, by omega, ?_⟩
      have : k ≠ 0 := by omega
      simp only [cyc, show ¬ (2 * k % 2 = 1) by omega, show 2 * k / 2 = k by omega, this,
        show ¬ (2 * k = 0) by omega, false_and, Bool.false_eq_true, and_false, or_false, ite_false]
  have clsi : ∀ a b (c : ℕ → ℕ) i j, (∃ q, q < 2 * k + 1 ∧ cls i j = cyc k a b c q) → j = c i := by
    rintro a b c i j ⟨q, hq, e⟩
    unfold cyc at e
    split_ifs at e with h1 h2
    simp only [U.cls.injEq] at e
    rw [e.2, ← e.1]
  have h0 := mem (hub 0) (Nat.zero_le _)
  have h1 := mem (hub k) (le_refl k)
  rw [hub0, hub0] at h0
  rw [hubk, hubk] at h1
  refine ⟨bool_aux _ _ h0, bool_aux _ _ h1, ?_⟩
  funext i
  have hi := i.2
  have h2 := (mem (cls i (c i)) ⟨i.2, (c i).2⟩).1 ⟨2 * i.val + 1, by omega, by
    have h1 : (2 * i.val + 1) / 2 = i.val := by omega
    have hE : ext c i.val = (c i).val := by simp [ext]
    unfold cyc
    rw [ite_eq_left (by omega), h1, hE]⟩
  have h3 := clsi _ _ _ _ _ h2
  apply Fin.ext
  rw [h3]
  simp [ext]

/-- Admissible members of the classes when `w` replaces `H_k`. -/
def sB {k : ℕ} (x : Fin k → ℕ) (i : Fin k) : Finset (Fin (x i)) :=
  Finset.univ.filter fun j => (i.val = 0 → j.val ≠ 0) ∧ (i.val + 1 = k → j.val = 0)

/-- Admissible members of the classes when `w` replaces `H_0`. -/
def sC {k : ℕ} (x : Fin k → ℕ) (i : Fin k) : Finset (Fin (x i)) :=
  Finset.univ.filter fun j => (i.val = 0 → j.val = 0) ∧ (i.val + 1 = k → j.val ≠ 0)

lemma card_ne (m : ℕ) : (Finset.univ.filter fun j : Fin m => j.val ≠ 0).card = m - 1 := by
  rcases m with _ | m
  · simp
  · have : (Finset.univ.filter fun j : Fin (m + 1) => j.val ≠ 0) = Finset.univ.erase 0 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq,
        Fin.ext_iff, Fin.val_zero]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp

lemma card_eq {m : ℕ} (hm : 0 < m) : (Finset.univ.filter fun j : Fin m => j.val = 0).card = 1 := by
  rw [Finset.card_eq_one]
  exact ⟨⟨0, hm⟩, by ext j; simp [Fin.ext_iff]⟩

lemma numInduced_ge {k n : ℕ} (hk : 3 ≤ k) {x : Fin k → ℕ} {φ : Fin n → U}
    (hφ : Function.Injective φ) (hv : ∀ u, Valid x u → ∃ v, φ v = u) :
    (∏ i, x i) + ((∏ i, (sB x i).card) + ∏ i, (sC x i).card) ≤
      numInduced (cycleGraph (2 * k + 1)) ((GG k).comap φ) := by
  have h0 : 0 < k := by omega
  have h1 : k - 1 < k := by omega
  have aA : ∀ c : ∀ i, Fin (x i), Adm k false false (ext c) := fun c => by simp [Adm]
  have aB : ∀ c : Fintype.piFinset (sB x), Adm k false true (ext c.1) := by
    rintro ⟨c, hc⟩
    rw [Fintype.mem_piFinset] at hc
    have e0 := (Finset.mem_filter.1 (hc ⟨0, h0⟩)).2.1 rfl
    have e1 := (Finset.mem_filter.1 (hc ⟨k - 1, h1⟩)).2.2 (by simp only; omega)
    refine ⟨by simp, by simp, fun _ => ?_⟩
    simp only [ext, h0, h1, dite_true]
    exact ⟨e0, e1⟩
  have aC : ∀ c : Fintype.piFinset (sC x), Adm k true false (ext c.1) := by
    rintro ⟨c, hc⟩
    rw [Fintype.mem_piFinset] at hc
    have e0 := (Finset.mem_filter.1 (hc ⟨0, h0⟩)).2.1 rfl
    have e1 := (Finset.mem_filter.1 (hc ⟨k - 1, h1⟩)).2.2 (by simp only; omega)
    refine ⟨by simp, fun _ => ?_, by simp⟩
    simp only [ext, h0, h1, dite_true]
    exact ⟨e0, e1⟩
  let J := (∀ i, Fin (x i)) ⊕ (Fintype.piFinset (sB x)) ⊕ (Fintype.piFinset (sC x))
  let F : J → {S : Set (Fin n) //
      Nonempty (((GG k).comap φ).induce S ≃g cycleGraph (2 * k + 1))} := fun t =>
    match t with
    | Sum.inl c => ⟨_, cset_iso hk hφ hv false false c (aA c)⟩
    | Sum.inr (Sum.inl c) => ⟨_, cset_iso hk hφ hv false true c.1 (aB c)⟩
    | Sum.inr (Sum.inr c) => ⟨_, cset_iso hk hφ hv true false c.1 (aC c)⟩
  have hF : Function.Injective F := by
    rintro (c | c | c) (d | d | d) e <;> have e := congrArg Subtype.val e
    · rw [(cset_inj hk hv (aA c) (aA d) e).2.2]
    · have := (cset_inj hk hv (aA c) (aB d) e).2.1; simp at this
    · have := (cset_inj hk hv (aA c) (aC d) e).1; simp at this
    · have := (cset_inj hk hv (aB c) (aA d) e).2.1; simp at this
    · rw [Subtype.ext (cset_inj hk hv (aB c) (aB d) e).2.2]
    · have := (cset_inj hk hv (aB c) (aC d) e).1; simp at this
    · have := (cset_inj hk hv (aC c) (aA d) e).1; simp at this
    · have := (cset_inj hk hv (aC c) (aB d) e).1; simp at this
    · rw [Subtype.ext (cset_inj hk hv (aC c) (aC d) e).2.2]
  have := Nat.card_le_card_of_injective F hF
  refine le_trans (le_of_eq ?_) this
  simp only [J, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_pi, Fintype.card_fin,
    Fintype.card_coe, Fintype.card_piFinset]

/-- Names of the vertices of the finite graph. -/
def name {k : ℕ} (x : Fin k → ℕ) : Fin (k + 1) ⊕ (Σ i : Fin k, Fin (x i)) ⊕ Unit → U
  | Sum.inl i => hub i.val
  | Sum.inr (Sum.inl ⟨i, j⟩) => cls i.val j.val
  | Sum.inr (Sum.inr _) => w

lemma name_inj {k : ℕ} (x : Fin k → ℕ) : Function.Injective (name x) := by
  rintro (i | ⟨i, j⟩ | _) (i' | ⟨i', j'⟩ | _) e <;> simp only [name, U.hub.injEq, U.cls.injEq, reduceCtorEq] at e
  · rw [Fin.ext e]
  · obtain ⟨e1, e2⟩ := e
    obtain rfl := Fin.ext e1
    rw [Fin.ext e2]
  · rfl

lemma name_valid {k : ℕ} (x : Fin k → ℕ) (v) : Valid x (name x v) := by
  rcases v with i | ⟨i, j⟩ | _
  · exact Nat.lt_succ_iff.1 i.2
  · exact ⟨i.2, j.2⟩
  · trivial

lemma name_surj {k : ℕ} (x : Fin k → ℕ) (u) (hu : Valid x u) : ∃ v, name x v = u := by
  rcases u with i | ⟨i, j⟩ | _
  · exact ⟨Sum.inl ⟨i, Nat.lt_succ_iff.2 hu⟩, rfl⟩
  · obtain ⟨h, h'⟩ := hu
    exact ⟨Sum.inr (Sum.inl ⟨⟨i, h⟩, ⟨j, h'⟩⟩), rfl⟩
  · exact ⟨Sum.inr (Sum.inr ()), rfl⟩

/-- The construction, for arbitrary class sizes `x`. -/
lemma construction {k n : ℕ} (hk : 3 ≤ k) (x : Fin k → ℕ) (hx : ∀ i, 0 < x i)
    (hn : (∑ i, x i) + k + 2 = n) : ∃ G : SimpleGraph (Fin n), IsPlanar G ∧
      (∏ i, x i) + ((∏ i, (sB x i).card) + ∏ i, (sC x i).card) ≤
        numInduced (cycleGraph (2 * k + 1)) G := by
  have hc : Fintype.card (Fin (k + 1) ⊕ (Σ i : Fin k, Fin (x i)) ⊕ Unit) = n := by
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fintype.card_unit]
    omega
  let e := (Fintype.equivFinOfCardEq hc).symm
  have hφ : Function.Injective (fun v => name x (e v)) := (name_inj x).comp e.injective
  have hv : ∀ u, Valid x u → ∃ v, name x (e v) = u := by
    intro u hu
    obtain ⟨v, rfl⟩ := name_surj x u hu
    exact ⟨e.symm v, by simp⟩
  refine ⟨(GG k).comap (fun v => name x (e v)), planar_comap hk _ hφ ?_, numInduced_ge hk hφ hv⟩
  intro v
  have hval := name_valid x (e v)
  have nb : ∀ u, Valid x u → (GG k).Adj (name x (e v)) u →
      ∃ u, (GG k).Adj (name x (e v)) (name x (e u)) := by
    intro u hu h
    obtain ⟨z, rfl⟩ := hv u hu
    exact ⟨z, h⟩
  generalize name x (e v) = u at hval nb
  rcases u with i | ⟨i, j⟩ | _
  · by_cases h : i < k
    · exact nb (cls i 0) ⟨h, hx _⟩ (by simp [GG, R, h])
    · have h' : i = k := le_antisymm hval (not_lt.1 h)
      exact nb (hub 0) (Nat.zero_le _) (by simp [GG, R, h']; omega)
  · obtain ⟨h, _⟩ := hval
    exact nb (hub i) h.le (by simp [GG, R, h])
  · exact nb (hub 0) (Nat.zero_le _) (by simp [GG, R])

/-! ### Comparison with `h k n` -/

lemma split_two {k : ℕ} {i j : Fin k} (hij : i ≠ j) (f : Fin k → ℕ) :
    (∏ l, f l = f i * (f j * ∏ l ∈ (Finset.univ.erase i).erase j, f l)) ∧
    (∑ l, f l = f i + (f j + ∑ l ∈ (Finset.univ.erase i).erase j, f l)) := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ _⟩
  constructor
  · rw [Finset.mul_prod_erase _ _ hj, Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
  · rw [Finset.add_sum_erase _ _ hj, Finset.add_sum_erase _ _ (Finset.mem_univ _)]

/-- An optimal choice of sizes exists, and its sizes differ by at most one. -/
lemma optimal {k n : ℕ} (hk : 3 ≤ k) (hn : 2 * k + 1 ≤ n) : ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧
    (∑ i, x i) + k + 1 = n ∧ h k n = ∏ i, x i ∧ ∀ i j, x i ≤ x j + 1 := by
  have hb : BddAbove {P | ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ (∑ i, x i) + k + 1 = n ∧
      P = ∏ i, x i} := by
    refine ⟨n ^ k, ?_⟩
    rintro P ⟨x, -, hs, rfl⟩
    calc ∏ i, x i ≤ ∏ _i : Fin k, n := by
          refine Finset.prod_le_prod' fun i _ => ?_
          have := Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
      _ = n ^ k := by simp
  have hne : {P | ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ (∑ i, x i) + k + 1 = n ∧
      P = ∏ i, x i}.Nonempty := by
    let i0 : Fin k := ⟨0, by omega⟩
    refine ⟨_, fun i => if i = i0 then n - 2 * k else 1, ?_, ?_, rfl⟩
    · intro i
      simp only
      split_ifs <;> omega
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), Finset.sum_congr rfl
        (g := fun _ => 1) (fun i hi => by simp [(Finset.mem_erase.1 hi).1])]
      simp
      omega
  obtain ⟨x, hx, hs, hP⟩ := Nat.sSup_mem hne hb
  refine ⟨x, hx, hs, hP, ?_⟩
  intro i j
  by_contra hij
  push Not at hij
  have hne : i ≠ j := by rintro rfl; omega
  let y : Fin k → ℕ := fun l => if l = i then x i - 1 else if l = j then x j + 1 else x l
  have yi : y i = x i - 1 := by simp [y]
  have yj : y j = x j + 1 := by simp [y, hne.symm]
  have yl : ∀ l ∈ (Finset.univ.erase i).erase j, y l = x l := by
    intro l hl
    simp only [Finset.mem_erase] at hl
    simp [y, hl.1, hl.2.1]
  obtain ⟨p1, s1⟩ := split_two hne x
  obtain ⟨p2, s2⟩ := split_two hne y
  have tp : ∏ l ∈ (Finset.univ.erase i).erase j, y l = ∏ l ∈ (Finset.univ.erase i).erase j, x l :=
    Finset.prod_congr rfl yl
  have ts : ∑ l ∈ (Finset.univ.erase i).erase j, y l = ∑ l ∈ (Finset.univ.erase i).erase j, x l :=
    Finset.sum_congr rfl yl
  rw [tp, yi, yj] at p2
  rw [ts, yi, yj] at s2
  have hy : ∏ l, y l ≤ h k n := by
    refine le_csSup hb ⟨y, ?_, by omega, rfl⟩
    intro l
    have := hx l
    have := hx i
    simp only [y]
    split_ifs <;> omega
  have hP' : h k n = ∏ i, x i := hP
  rw [hP', p1, p2] at hy
  have hQ : 0 < ∏ l ∈ (Finset.univ.erase i).erase j, x l := Finset.prod_pos fun l _ => hx l
  generalize ∏ l ∈ (Finset.univ.erase i).erase j, x l = Q at hy hQ
  obtain ⟨d, hd⟩ : ∃ d, x i = x j + 2 + d := ⟨x i - (x j + 2), by omega⟩
  rw [hd, show x j + 2 + d - 1 = x j + 1 + d by omega] at hy
  nlinarith [Nat.zero_le (d * Q)]

lemma prod_split {m : ℕ} (f : Fin (m + 3) → ℕ) :
    ∏ i, f i = f 0 * (f 1 * ((∏ i : Fin m, f i.castSucc.succ.succ) * f (Fin.last _))) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  rfl

lemma arith (a b c Q : ℕ) (hQ : 0 < Q) (ha : c + 3 ≤ a) (ha' : a ≤ c + 5) (hb : c + 3 ≤ b)
    (hb' : b ≤ c + 5) : (a + 1) * ((c + 5) * (Q * (b + 1))) <
      (a + 1) * ((c + 4) * (Q * (b + 1))) +
        (a * ((c + 4) * (Q * 1)) + 1 * ((c + 4) * (Q * b))) := by
  have main : (a + 1) * (b + 1) < (c + 4) * (a + b) := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hb
    have hs : s ≤ 2 := by omega
    have ht : t ≤ 2 := by omega
    interval_cases s <;> interval_cases t <;> ring_nf <;> nlinarith
  have h2 := Nat.mul_lt_mul_of_pos_right main hQ
  calc _ = (a + 1) * ((c + 4) * (Q * (b + 1))) + (a + 1) * (b + 1) * Q := by ring
    _ < (a + 1) * ((c + 4) * (Q * (b + 1))) + (c + 4) * (a + b) * Q := by omega
    _ = _ := by ring

/-- For every `k ≥ 3` and every `n ≥ 6k + 2` some planar graph on `n` vertices has more than
`h_k(n)` induced copies of `C_{2k+1}`. -/
theorem beats {k n : ℕ} (hk : 3 ≤ k) (hn : 6 * k + 2 ≤ n) : ∃ G : SimpleGraph (Fin n),
    IsPlanar G ∧ h k n < numInduced (cycleGraph (2 * k + 1)) G := by
  obtain ⟨X, hX, hs, hP, hbal⟩ := optimal (n := n) hk (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  have h5 : 5 ≤ X 1 := by
    by_contra hlt
    have : ∑ i, X i ≤ ∑ _i : Fin (m + 3), 5 := Finset.sum_le_sum fun i _ => by
      have := hbal i 1
      omega
    simp at this
    omega
  let x : Fin (m + 3) → ℕ := fun i => if i = 1 then X 1 - 1 else X i
  have h01 : (0 : Fin (m + 3)) ≠ 1 := by simp [Fin.ext_iff]
  have hl1 : Fin.last (m + 2) ≠ 1 := by simp [Fin.ext_iff]
  have x1 : x 1 = X 1 - 1 := by simp [x]
  have x0 : x 0 = X 0 := by simp only [x]; rw [ite_eq_right h01]
  have xl : x (Fin.last _) = X (Fin.last _) := by simp only [x]; rw [ite_eq_right hl1]
  have xm : ∀ i : Fin m, x i.castSucc.succ.succ = X i.castSucc.succ.succ := by
    intro i; simp only [x]; rw [ite_eq_right]; simp [Fin.ext_iff]
  have hx : ∀ i, 0 < x i := by
    intro i
    have := hX i
    simp only [x]
    split_ifs <;> omega
  have hsum : (∑ i, x i) + (m + 3) + 2 = n := by
    have e1 := (split_two h01.symm x).2
    have e2 := (split_two h01.symm X).2
    have e3 : ∑ l ∈ (Finset.univ.erase 1).erase 0, x l = ∑ l ∈ (Finset.univ.erase 1).erase 0, X l :=
      Finset.sum_congr rfl fun l hl => by
        simp only [Finset.mem_erase] at hl
        simp [x, hl.2.1]
    omega
  obtain ⟨G, hG, hc⟩ := construction hk x hx hsum
  refine ⟨G, hG, lt_of_lt_of_le ?_ hc⟩
  have b0 : (sB x 0).card = x 0 - 1 := by
    rw [← card_ne]; congr 1; ext j; simp [sB]
  have bl : (sB x (Fin.last _)).card = 1 := by
    rw [← card_eq (hx (Fin.last _))]; congr 1; ext j; simp [sB]
  have c0 : (sC x 0).card = 1 := by
    rw [← card_eq (hx 0)]; congr 1; ext j; simp [sC]
  have cl : (sC x (Fin.last _)).card = x (Fin.last _) - 1 := by
    rw [← card_ne]; congr 1; ext j; simp [sC]
  have mid : ∀ i : Fin (m + 3), i.val ≠ 0 → i.val + 1 ≠ m + 3 →
      (sB x i).card = x i ∧ (sC x i).card = x i := by
    intro i h1 h2
    simp only [sB, sC, h1, h2, false_implies, and_self, Finset.filter_true, Finset.card_univ,
      Fintype.card_fin]
  have m1 := mid 1 (by simp) (by simp)
  have mm : ∀ i : Fin m, _ := fun i => mid i.castSucc.succ.succ (by simp) (by simp; omega)
  rw [hP, prod_split X, prod_split x, prod_split fun i => (sB x i).card,
    prod_split fun i => (sC x i).card]
  simp only [b0, bl, c0, cl, m1.1, m1.2, fun i => (mm i).1, fun i => (mm i).2, xm, x0, x1, xl]
  have hQ : 0 < ∏ i : Fin m, X i.castSucc.succ.succ := Finset.prod_pos fun i _ => hX _
  have a1 := hbal 0 1
  have a2 := hbal 1 0
  have a3 := hbal (Fin.last _) 1
  have a4 := hbal 1 (Fin.last _)
  generalize ∏ i : Fin m, X i.castSucc.succ.succ = Q at hQ ⊢
  generalize X 0 = a at *
  generalize X (Fin.last _) = b at *
  obtain ⟨c, hc⟩ : ∃ c, X 1 = c + 5 := ⟨X 1 - 5, by omega⟩
  rw [hc] at a1 a2 a3 a4 ⊢
  have e : c + 5 - 1 = c + 4 := by omega
  rw [e]
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  exact arith a b c Q hQ (by omega) (by omega) (by omega) (by omega)

/-- The conjecture fails for every `k ≥ 3` and every `n ≥ 6k + 2`. -/
theorem fails {k n : ℕ} (hk : 3 ≤ k) (hn : 6 * k + 2 ≤ n) : ¬ MaxInducedOddCycles k n := by
  intro H
  obtain ⟨G, hG, hlt⟩ := beats hk hn
  exact absurd (H.2 ⟨G, hG, rfl⟩) (not_le.2 hlt)

/-- The reading of the conjecture "for all `n`" (with at least `2k + 1` vertices) fails as well. -/
theorem not_all_n : ¬ ∀ k : ℕ, 3 ≤ k → ∀ n : ℕ, 2 * k + 1 ≤ n → MaxInducedOddCycles k n :=
  fun H => fails (k := 3) (n := 20) le_rfl (by norm_num) (H 3 le_rfl 20 (by norm_num))

theorem solution : ¬ statement := by
  intro H
  obtain ⟨N, hN⟩ := H 3 le_rfl
  exact fails (k := 3) (n := N + 20) le_rfl (by omega) (hN _ (by omega))

end Problems.A2607_09624_01
