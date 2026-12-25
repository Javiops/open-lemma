import Problems.A2609_25395_02.Statement

namespace Problems.A2609_25395_02

open Real

section Definitions

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

end Definitions

/-! ### Data for `E₈`: the 240 roots, numbered so that `k + 120` is the negative of `k` -/

/-- Packed tables of the permutations of the 240 roots given by the simple reflections. -/
def tab : Fin 8 → ℕ :=
  ![0xefeeedecebeae9e7e8e5e6e3e4e0e1e2dddedfd9dbdadcd4d7d6d5d8d3d2d1d0cfcecdcccbcac9c8c7c1c5c4c3c2c6bbbfbebdbcc0b5b4b8b7b6bab9afaeb1b0b3b2a9a8a7aaadacaba2a09fa3a6a1a5a49a98979b9e999d9c929094939691958a888d8c8b8f898e828685848387817a7f7e7d7c7b807900777675747372716f706d6e6b6c68696a656667616362645c5f5e5d605b5a595857565554535251504f494d4c4b4a4e4347464544483d3c403f3e4241373639383b3a31302f323534332a28272b2e292d2c22201f23262125241a181c1b1e191d12101514131711160a0e0d0c0b0f09020706050403080178,
    0xefeeedecebe9eae6e5e8e7e4e3e2e1e0dfdedddcd7dad9d8dbd3d5d4d6cfced0d2d1cac9cbcdccc4c3c6c5c8c7bdc1c0bfbec2b6bbbab9b8b7bcb5b4b3b2b1b0afaea6acabaaa2a8a7ad9ea4a3a99b9a9fa5969ca1a09392979d8f9499988b8a95878d8c919083828e86858489887b807f7e7d7c817a0178777675747371726e6d706f6c6b6a6968676665645f626160635b5d5c5e5756585a5952515355544c4b4e4d504f45494847464a3e434241403f443d3c3b3a393837362e3433322a302f35262c2b312322272d1e2429281b1a1f25171c212013121d0f151419180b0a160e0d0c111003080706050409027900,
    0xefeeedecebe8e6eae7e9e5e4e1e2e3dedfe0dadcdbddd5d8d7d6d9d0d3d2d1d4cfcecdccc6cac9c8c7cbc0c4c3c2c1c5bab9bdbcbbbfbeb3b2b6b5b4b8b7acabafaeadb1b0a4a1a8a7a6a5aa9c9ba9999f9e9da3a293a091979695949a8b98898f8e8d8c92839081878685848a7b88787f7e7d7c820279807776757473706e726f716d6c696a6b666768626463655d605f5e61585b5a595c575655544e5251504f53484c4b4a494d424145444347463b3a3e3d3c403f343337363539382c29302f2e2d32242331212726252b2a1b28191f1e1d1c22132011171615141a0b18090f0e0d0c12031000070605040a7a0108,
    0xefeeedeceaebe9e8e7e4e3e6e5e2e1e0dfdbdddcded6d9d8d7dad1d4d3d2d5cccbcecdd0cfc5c9c8c7c6cabfbec2c1c0c4c3b7bcbbbab9b8bdb0b5b4adb2b1b6a9aeb3a5abaaafa0a7a6ac9da3a2a1a8989ea495949a999f90969c9b8c9291978f8e8d93848a89888086858b7c7a79877f7e7d830382817877767574727371706f6c6b6e6d6a696867636564665e61605f62595c5b5a5d5453565558574d51504f4e5247464a49484c4b3f444342414045383d3c353a393e31363b2d333237282f2e34252b2a293020262c1d1c222127181e2423141a191f1716151b0c121110080e0d130402010f0706050b7b0a0900,
    0xefeeedebeceae9e8e7e6e5e2e0e4dee3dfe1dddcdbdad9d8d7d2d5d4cfd6cdd0d3cad1c7cbcec3c8ccc6c5c4c9c2c1c0b8bebdbcbbb3b9bfb1b6afb4baacb7aab5a8adb2a4b0a9ae9fa6a5aba3a2a1a0a79e9d9c9b9a999897968e8d93929188879594858b8281908f868c7d7b8a89807f7e8404837a797877767573747271706f6e6d6a686c666b67696564636261605f5a5d5c575e55585b52594f53564b50544e4d4c514a494840464544433b4147393e373c42343f323d30353a2c383136272e2d332b2a29282f262524232221201f1e16151b1a19100f1d1c0d130a0918170e14050312110807060c7c0b020100,
    0xefeeecedebeae9e8e7e6e5e4e3dfe1dde2dae0dcd6ded9d8d3dbd5d4d7d2d1d0cfcec8cccbc4c9cdc2c6bfcabdc7c1bac5b7c3bcb5c0b2b8beb6bbaeb3b9b1b0afb4adacaba3a9a8a7a6a59caaa2a1a0979e95a49b9a99909f8f9d94938a8998968e868c83929188878d7e7c8b8281807f8505847b7a797877767475737271706f6e6d6c6b6769656a6268645e6661605b635d5c5f5a595857565054534c51554a4e4752454f49424d3f4b443d483a40463e43363b413938373c3534332b31302f2e2d24322a29281f261d2c232221182717251c1b1211201e160e140b1a19100f150604130a0908070d7d0c03020100,
    0xefedeeecebeae9e8e7e6e5e4e3e2e1e0dcded9dfdbd5ddd8d7d1dad4cecdd6d0cad3d2ccc5cfc9c8c7c0cbc4c3bcbbc6bfbeb6c2c1bab9b8b0bdb5b4b3abaab7afa7ada4b2b1a99faea69daca3a2a198a896a59c9b9291a0979e95948b9a99908f8e8d84938a8988877f7d8c838281808606857c7b7a797877757674737271706f6e6d6c6b6a696864666167635d65605f59625c56555e58525b5a544d5751504f48534c4b44434e47463e4a4942414038453d3c3b33323f372f352c3a393127362e25342b2a2920301e2d24231a19281f261d1c132221181716150c1b1211100f0705140b0a09080e7e0d0403020100,
    0xeeefedecebeae9e8e7e6e5e4e3e2e1e0dfdeddd8dbdad4dcd7d6d0d9d3d2ccd5cfc9c7d1cbc3cec2cdc6bebdcac8c1b9b7c5c4bcb4b2c0b1bfb6aebbacbab8b0a8b5a5b3abaaa0afa79eada4a39a99a99fa69d9c93a2a1989796958c9b9291908f8e85948b8a8988877e8d848382818007867d7c7b7a797876777574737271706f6e6d6c6b6a69686766656063625c645f5e58615b5a545d57514f59534b564a554e4645525049413f4d4c443c3a4839473e364334424038303d2d3b333228372f26352c2b222131272e25241b2a29201f1e1d14231a191817160d1c131211100f06150c0b0a09087f0e050403020100]

/-- Packed coordinates of the 120 positive roots. -/
def vtab : ℕ := 0x234564321345643212456432123564321234643212345432123454221234533212345331123453221234532112344322123443211233432212344221123343211223432212334221122343211123432212333221122342211123432101234322123332111223322111234221012343211223321112223221112332210123422112223211112332111122322101233221122222111122321101233211111232210122322112222111112222111112321101223211011232211222211011222111111222110122221101123211001232211122211011122111012221111111221101122211001232111112211001222110111121110112211101112211001222111111211001122110111111110111211100122111001122111111111001112110001221101111110101111111001121110001221111111100111110100111111000112110011111010011111100012111111110000111110001111010001111100001211000111101000111111111000001111000001111000011101000011110000111010000111111100000011100000011100000011100000110100000111000001101110000000110000000110000000110000000110000001010000001011000000001000000001000000001000000001000000001000000001000000001

/-- Action of a simple reflection on root numbers. -/
def act (i : Fin 8) (k : ℕ) : ℕ := (tab i >>> (8 * k)) % 256

/-- Coordinates of the root number `k`. -/
def v (k : Fin 240) (c : Fin 8) : ℤ :=
  if k.val < 120 then ((vtab >>> (4 * (8 * k.val + c.val))) % 16 : ℕ)
  else -((vtab >>> (4 * (8 * (k.val - 120) + c.val))) % 16 : ℕ)

/-- Number of the negative of a root. -/
def neg (k : Fin 240) : Fin 240 := ⟨(k.val + 120) % 240, Nat.mod_lt _ (by norm_num)⟩

/-- Number of a simple root. -/
def ι (i : Fin 8) : Fin 240 := ⟨i.val, by omega⟩

theorem act_lt : ∀ (i : Fin 8) (k : Fin 240), act i k.val < 240 := by decide +kernel

theorem act_act : ∀ (i : Fin 8) (k : Fin 240), act i (act i k.val) = k.val := by decide +kernel

/-- The permutation of root numbers given by a simple reflection. -/
def σ (i : Fin 8) : Equiv.Perm (Fin 240) where
  toFun k := ⟨act i k.val, act_lt i k⟩
  invFun k := ⟨act i k.val, act_lt i k⟩
  left_inv k := Fin.ext (act_act i k)
  right_inv k := Fin.ext (act_act i k)

/-- The Cartan matrix of `E₈`. -/
def Cz (i j : Fin 8) : ℤ :=
  if CoxeterMatrix.E₈ i j = 1 then 2 else if CoxeterMatrix.E₈ i j = 3 then -1 else 0

/-- Integral matrices of the simple reflections. -/
def S (i : Fin 8) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun c j => (if c = j then 1 else 0) - (if c = i then Cz i j else 0)

theorem S_rel : CoxeterMatrix.E₈.IsLiftable S := by
  unfold CoxeterMatrix.IsLiftable; decide +kernel

theorem σ_rel' : ∀ (i j : Fin 8) (k : Fin 240),
    ((σ i * σ j) ^ (CoxeterMatrix.E₈ i j)) k = k := by decide +kernel

theorem σ_rel : CoxeterMatrix.E₈.IsLiftable σ := fun i j => Equiv.ext (σ_rel' i j)

theorem S_v : ∀ (i : Fin 8) (k : Fin 240) (c : Fin 8),
    (S i).mulVec (v k) c = v (σ i k) c := by decide +kernel

theorem pos_iff : ∀ k : Fin 240, k.val < 120 ↔ ∀ c, 0 ≤ v k c := by decide +kernel

theorem neg_pos : ∀ k : Fin 240, (neg k).val < 120 ↔ ¬ k.val < 120 := by decide +kernel

theorem neg_neg' : ∀ k : Fin 240, neg (neg k) = k := by decide +kernel

theorem σ_neg : ∀ (i : Fin 8) (k : Fin 240), σ i (neg k) = neg (σ i k) := by decide +kernel

theorem σ_ι : ∀ i : Fin 8, σ i (ι i) = neg (ι i) := by decide +kernel

theorem σ_pos : ∀ (i : Fin 8) (k : Fin 240), k.val < 120 → k ≠ ι i → (σ i k).val < 120 := by
  decide +kernel

theorem σ_eq_neg : ∀ (i : Fin 8) (k : Fin 240), σ i k = neg k → k = ι i ∨ k = neg (ι i) := by
  decide +kernel

theorem v_ι : ∀ i c : Fin 8, v (ι i) c = if i = c then 1 else 0 := by decide +kernel

/-- Entries of the Coxeter matrix, as natural numbers. -/
def mE (i j : Fin 8) : ℕ := CoxeterMatrix.E₈ i j

theorem m_cases' : ∀ i j : Fin 8, i = j ∨ mE i j = 2 ∨ mE i j = 3 := by
  decide +kernel

theorem m_cases (i j : Fin 8) (h : i ≠ j) :
    CoxeterMatrix.E₈ i j = 2 ∨ CoxeterMatrix.E₈ i j = 3 := (m_cases' i j).resolve_left h

theorem m_two' : ∀ i j : Fin 8, ¬ mE i j = 2 ∨ σ j (ι i) = ι i := by decide +kernel

theorem m_two (i j : Fin 8) (h : CoxeterMatrix.E₈ i j = 2) : σ j (ι i) = ι i :=
  (m_two' i j).resolve_left (not_not.2 h)

theorem m_three' : ∀ i j : Fin 8, ¬ mE i j = 3 ∨
    (σ i (σ j (ι i)) = ι j ∧ ∀ c, v (σ j (ι i)) c = v (ι i) c + v (ι j) c) := by decide +kernel

theorem m_three (i j : Fin 8) (h : CoxeterMatrix.E₈ i j = 3) :
    σ i (σ j (ι i)) = ι j ∧ ∀ c, v (σ j (ι i)) c = v (ι i) c + v (ι j) c :=
  (m_three' i j).resolve_left (not_not.2 h)

section Relations

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (c : CoxeterSystem M W)

theorem mul_ss (w : W) (i : B) : w * c.simple i * c.simple i = w := by simp

theorem comm_of_two {i j : B} (h2 : M i j = 2) :
    c.simple i * c.simple j = c.simple j * c.simple i := by
  have h := c.simple_mul_simple_pow i j
  rw [h2, pow_two] at h
  have h' := eq_inv_of_mul_eq_one_left h
  rwa [mul_inv_rev, c.inv_simple, c.inv_simple] at h'

theorem braid_of_three {i j : B} (h3 : M i j = 3) :
    c.simple j * c.simple i * c.simple j * c.simple i = c.simple i * c.simple j := by
  have h := c.simple_mul_simple_pow i j
  rw [h3, pow_succ, pow_two, mul_assoc] at h
  have h' := eq_inv_of_mul_eq_one_left h
  rw [mul_inv_rev, mul_inv_rev, c.inv_simple, c.inv_simple] at h'
  rw [h']; simp only [mul_assoc]

end Relations

/-! ### Length equals number of inversions -/

/-- The Coxeter group of type `E₈`. -/
abbrev W8 : Type := CoxeterMatrix.E₈.Group

/-- Its standard Coxeter system. -/
abbrev cs : CoxeterSystem CoxeterMatrix.E₈ W8 := CoxeterMatrix.E₈.toCoxeterSystem

/-- Action on root numbers. -/
noncomputable def φ : W8 →* Equiv.Perm (Fin 240) := cs.lift ⟨σ, σ_rel⟩

/-- Integral geometric representation. -/
noncomputable def ρZ : W8 →* Matrix (Fin 8) (Fin 8) ℤ := cs.lift ⟨S, S_rel⟩

theorem φ_s (i : Fin 8) : φ (cs.simple i) = σ i := cs.lift_apply_simple σ_rel i

theorem ρZ_s (i : Fin 8) : ρZ (cs.simple i) = S i := cs.lift_apply_simple S_rel i

theorem ρZ_v (w : W8) : ∀ k, (ρZ w).mulVec (v k) = v (φ w k) := by
  induction w using cs.simple_induction_left with
  | one => intro k; simp
  | mul_simple_left w i ih =>
    intro k
    rw [map_mul, map_mul, ← Matrix.mulVec_mulVec, ih, ρZ_s, φ_s]
    funext c
    exact S_v i _ c

theorem φ_neg (w : W8) : ∀ k, φ w (neg k) = neg (φ w k) := by
  induction w using cs.simple_induction_left with
  | one => intro k; simp
  | mul_simple_left w i ih =>
    intro k
    rw [map_mul, Equiv.Perm.mul_apply, ih, φ_s, σ_neg, Equiv.Perm.mul_apply]

/-- If `ℓ (w s_i) > ℓ w` then `w α_i` is positive. -/
theorem pos_of_lt (n : ℕ) : ∀ (w : W8) (i : Fin 8), cs.length w = n →
    cs.length w < cs.length (w * cs.simple i) → (φ w (ι i)).val < 120 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w i hn hi
  by_cases h1 : w = 1
  · subst h1; simp [ι]; omega
  obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one h1
  have hj' := (cs.isRightDescent_iff).1 hj
  have hij : i ≠ j := by
    rintro rfl
    unfold CoxeterSystem.IsRightDescent at hj; omega
  set w1 := w * cs.simple j with hw1
  have hw : w = w1 * cs.simple j := (mul_ss cs w j).symm
  have hj1 : (φ w1 (ι j)).val < 120 := ih (cs.length w1) (by omega) w1 j rfl (by rw [← hw]; omega)
  have hφ : φ w (ι i) = φ w1 (σ j (ι i)) := by rw [hw, map_mul, φ_s]; rfl
  rcases m_cases i j hij with h2 | h3
  · -- commuting case
    rw [hφ, m_two i j h2]
    refine ih (cs.length w1) (by omega) w1 i rfl ?_
    by_contra hc
    have hc' : cs.length (w1 * cs.simple i) + 1 = cs.length w1 := by
      rcases cs.length_mul_simple w1 i with h | h <;> omega
    have hcomm := comm_of_two cs h2
    have e : w * cs.simple i = w1 * cs.simple i * cs.simple j := by
      rw [mul_assoc w1, hcomm, ← mul_assoc, ← hw]
    have := cs.length_mul_le (w1 * cs.simple i) (cs.simple j)
    rw [← e, cs.length_simple] at this
    omega
  · obtain ⟨h3a, h3b⟩ := m_three i j h3
    by_cases hc : cs.length w1 < cs.length (w1 * cs.simple i)
    · have hi1 := ih (cs.length w1) (by omega) w1 i rfl hc
      rw [hφ, pos_iff]
      rw [pos_iff] at hi1 hj1
      intro c
      rw [← ρZ_v] at hi1 hj1 ⊢
      have : v (σ j (ι i)) = v (ι i) + v (ι j) := funext h3b
      rw [this, Matrix.mulVec_add]
      exact add_nonneg (hi1 c) (hj1 c)
    · have hc' : cs.length (w1 * cs.simple i) + 1 = cs.length w1 := by
        rcases cs.length_mul_simple w1 i with h | h <;> omega
      set w2 := w1 * cs.simple i with hw2
      have hw1' : w1 = w2 * cs.simple i := (mul_ss cs w1 i).symm
      have : φ w (ι i) = φ w2 (ι j) := by
        rw [hφ, hw1', map_mul, φ_s, ← h3a]; rfl
      rw [this]
      refine ih (cs.length w2) (by omega) w2 j rfl ?_
      by_contra hd
      have hd' : cs.length (w2 * cs.simple j) + 1 = cs.length w2 := by
        rcases cs.length_mul_simple w2 j with h | h <;> omega
      have braid := braid_of_three cs h3
      have e : w * cs.simple i = w2 * cs.simple j * (cs.simple i * cs.simple j) := by
        rw [hw, hw1', ← braid, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_ss cs w2 j]
      have a1 := cs.length_mul_le (w2 * cs.simple j) (cs.simple i * cs.simple j)
      have a2 := cs.length_mul_le (cs.simple i) (cs.simple j)
      rw [cs.length_simple, cs.length_simple] at a2
      rw [← e] at a1
      omega

/-- The inversions of `w`: positive roots made negative by `w`. -/
noncomputable def Inv (w : W8) : Finset (Fin 240) :=
  Finset.univ.filter fun k => k.val < 120 ∧ ¬ (φ w k).val < 120

theorem mem_Inv {w : W8} {k : Fin 240} : k ∈ Inv w ↔ k.val < 120 ∧ ¬ (φ w k).val < 120 := by
  simp [Inv]

theorem ι_pos (i : Fin 8) : (ι i).val < 120 := by simp [ι]; omega

theorem σσ (i : Fin 8) (k : Fin 240) : σ i (σ i k) = k := (σ i).left_inv k

theorem Inv_mul (w : W8) (i : Fin 8) (h : (φ w (ι i)).val < 120) :
    (Inv (w * cs.simple i)).card = (Inv w).card + 1 := by
  have e : Inv (w * cs.simple i) = insert (ι i) ((Inv w).image (σ i)) := by
    ext k
    have hm : φ (w * cs.simple i) k = φ w (σ i k) := by rw [map_mul, φ_s]; rfl
    rw [Finset.mem_insert, Finset.mem_image, mem_Inv, hm]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hk : k = ι i
      · exact Or.inl hk
      · exact Or.inr ⟨σ i k, mem_Inv.2 ⟨σ_pos i k h1 hk, h2⟩, σσ i k⟩
    · rintro (rfl | ⟨l, hl, rfl⟩)
      · refine ⟨ι_pos i, ?_⟩
        rw [σ_ι, φ_neg, neg_pos]; simpa using h
      · rw [mem_Inv] at hl
        have hne : l ≠ ι i := by rintro rfl; exact hl.2 h
        exact ⟨σ_pos i l hl.1 hne, by rw [σσ]; exact hl.2⟩
  rw [e, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (σ i).injective]
  rw [Finset.mem_image]
  rintro ⟨l, hl, hl'⟩
  have : l = neg (ι i) := by rw [← σσ i l, hl', σ_ι]
  rw [mem_Inv, this, neg_pos] at hl
  exact hl.1 (ι_pos i)

theorem length_eq (w : W8) : cs.length w = (Inv w).card := by
  induction w using cs.simple_induction_right with
  | one => 
    have : Inv 1 = ∅ := by
      ext k; simp [mem_Inv]
    simp [this]
  | mul_simple_right w i ih =>
    rcases cs.length_mul_simple w i with h | h
    · rw [Inv_mul w i (pos_of_lt _ w i rfl (by omega)), h, ih]
    · have h' := Inv_mul (w * cs.simple i) i
        (pos_of_lt _ (w * cs.simple i) i rfl (by rw [mul_ss]; omega))
      rw [mul_ss] at h'
      omega

theorem φ_inj : Function.Injective φ := by
  rw [injective_iff_map_eq_one]
  intro w hw
  rw [← cs.length_eq_zero_iff, length_eq, Finset.card_eq_zero]
  ext k; simp [mem_Inv, hw]

theorem finite_W8 : Finite W8 := Finite.of_injective φ φ_inj

/-! ### The fifteen reflections -/

/-- Words `(u, i)`, standing for the reflections `u s_i u⁻¹`. -/
def words : List (List (Fin 8) × Fin 8) :=
  [([0, 3, 1, 2, 3, 4, 5, 6], 7),
    ([4, 3, 1, 2, 3, 4, 5, 6], 7),
    ([1, 3, 2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6], 7),
    ([1, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6], 7),
    ([2, 0, 5, 4, 3, 1, 2, 3, 4, 5, 6], 7),
    ([0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6], 7),
    ([3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6], 7),
    ([2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6], 7),
    ([1, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6], 7),
    ([0, 2, 3, 1, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6], 7),
    ([0, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6], 7),
    ([2, 3, 1, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6], 7),
    ([2, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6], 7),
    ([3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6], 7),
    ([6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6], 7)]

/-- The word for the highest root. -/
def thetaWord : List (Fin 8) × Fin 8 := ([7, 6, 5, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 5, 4, 3, 2, 0, 6, 5, 4, 3, 1, 2, 3, 4, 5, 6], 7)

/-- Palindromic word of a reflection. -/
def pal (p : List (Fin 8) × Fin 8) : List (Fin 8) := p.1 ++ p.2 :: p.1.reverse

/-- The reflection of a word. -/
noncomputable def refl (p : List (Fin 8) × Fin 8) : W8 :=
  cs.wordProd p.1 * cs.simple p.2 * (cs.wordProd p.1)⁻¹

theorem refl_eq (p) : refl p = cs.wordProd (pal p) := by
  rw [refl, pal, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_cons,
    CoxeterSystem.wordProd_reverse, mul_assoc]

/-- Running a word on root numbers. -/
def run (ω : List (Fin 8)) (k : ℕ) : ℕ := ω.foldr act k

theorem φ_run (ω : List (Fin 8)) (k : Fin 240) : (φ (cs.wordProd ω) k).val = run ω k.val := by
  induction ω with
  | nil => simp [run]
  | cons i ω ih =>
    rw [CoxeterSystem.wordProd_cons, map_mul, φ_s, Equiv.Perm.mul_apply]
    change act i _ = _
    rw [ih]; rfl

/-- Word of a product of reflections. -/
def prodWord (l : List (List (Fin 8) × Fin 8)) : List (Fin 8) := (l.map pal).flatten

theorem prod_refl (l : List (List (Fin 8) × Fin 8)) :
    (l.map refl).prod = cs.wordProd (prodWord l) := by
  induction l with
  | nil => simp [prodWord]
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, ih, refl_eq, prodWord, List.flatten_cons,
      CoxeterSystem.wordProd_append]

/-- Number of inversions of a word. -/
def cnt (ω : List (Fin 8)) : ℕ :=
  (Finset.univ.filter fun k : Fin 240 => k.val < 120 ∧ ¬ run ω k.val < 120).card

theorem length_word (ω : List (Fin 8)) : cs.length (cs.wordProd ω) = cnt ω := by
  rw [length_eq, Inv, cnt]
  simp only [φ_run]

theorem cnt_lt : ∀ r : Fin 15, cnt (prodWord (words.take r.val)) <
    cnt (prodWord (words.take (r.val + 1))) := by decide +kernel

theorem run_theta : ∀ k : Fin 240, run (prodWord words) k.val = run (pal thetaWord) k.val := by
  decide +kernel

theorem prod_eq_theta : (words.map refl).prod = refl thetaWord := by
  apply φ_inj
  ext k
  rw [prod_refl, refl_eq, φ_run, φ_run, run_theta]

/-- Root numbers of the fifteen reflections. -/
def cix : Fin 15 → Fin 240 := ![59, 61, 85, 90, 77, 78, 87, 83, 94, 103, 108, 101, 104, 109, 118]

/-- Root number of a reflection given by a word. -/
def rootNo (p : List (Fin 8) × Fin 8) : ℕ := run p.1 p.2.val

theorem words_root : ∀ p ∈ words, ∃ j : Fin 15, rootNo p = (cix j).val := by decide +kernel

theorem root_words : ∀ j : Fin 15, ∃ p ∈ words, rootNo p = (cix j).val := by decide +kernel

theorem cix_pos : ∀ j : Fin 15, (cix j).val < 120 := by decide +kernel

theorem theta_root : rootNo thetaWord = 119 := by decide +kernel

theorem theta_not : ∀ j : Fin 15, (cix j).val ≠ 119 := by decide +kernel

/-! ### The real geometric representation -/

/-- Coordinates of finitely supported functions. -/
noncomputable abbrev e8 : (Fin 8 →₀ ℝ) ≃ₗ[ℝ] (Fin 8 → ℝ) := Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 8)

/-- Integral matrices acting on `Fin 8 →₀ ℝ`. -/
noncomputable def toEnd : Matrix (Fin 8) (Fin 8) ℤ →* Module.End ℝ (Fin 8 →₀ ℝ) where
  toFun X := e8.symm.toLinearMap ∘ₗ Matrix.toLin' (X.map (Int.cast : ℤ → ℝ)) ∘ₗ e8.toLinearMap
  map_one' := by
    refine LinearMap.ext fun x => ?_
    simp [Matrix.map_one]
  map_mul' X Y := by
    have : (X * Y).map (Int.cast : ℤ → ℝ) = X.map Int.cast * Y.map Int.cast :=
      Matrix.map_mul_intCast X Y
    rw [this, Matrix.toLin'_mul]
    ext x : 2
    simp

/-- The geometric representation of `E₈`. -/
noncomputable def ρ : W8 →* Module.End ℝ (Fin 8 →₀ ℝ) := toEnd.comp ρZ

theorem toEnd_apply (X : Matrix (Fin 8) (Fin 8) ℤ) (x : Fin 8 →₀ ℝ) (c : Fin 8) :
    toEnd X x c = ∑ j, (X c j : ℝ) * x j := by
  simp [toEnd, Matrix.mulVec, dotProduct]

theorem gram_eq (i j : Fin 8) :
    2 * (if CoxeterMatrix.E₈ i j = 0 then (-1 : ℝ)
      else -Real.cos (π / (CoxeterMatrix.E₈ i j : ℝ))) = (Cz i j : ℝ) := by
  have h : CoxeterMatrix.E₈ i j = 1 ∨ CoxeterMatrix.E₈ i j = 2 ∨ CoxeterMatrix.E₈ i j = 3 := by
    have : ∀ i j : Fin 8, mE i j = 1 ∨ mE i j = 2 ∨ mE i j = 3 := by decide +kernel
    exact this i j
  unfold Cz
  rcases h with h | h | h <;> rw [h] <;> norm_num [Real.cos_pi_div_three, Real.cos_pi_div_two]

theorem ρ_geometric : IsGeometricRep cs ρ := by
  intro i x
  have hf : 2 * form CoxeterMatrix.E₈ (Finsupp.single i 1) x = ∑ j, (Cz i j : ℝ) * x j := by
    unfold form
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_fintype _ _ (by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← gram_eq i j]; ring
  ext c
  have h1 : ρ (cs.simple i) x c = ∑ j, (S i c j : ℝ) * x j := by
    change toEnd (ρZ (cs.simple i)) x c = _
    rw [ρZ_s, toEnd_apply]
  rw [h1, hf]
  simp only [S, Matrix.of_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  push_cast
  simp only [sub_mul, Finset.sum_sub_distrib]
  by_cases hc : c = i
  · subst hc; simp
  · simp [hc]

/-- The real vector of the root number `k`. -/
noncomputable def rv (k : Fin 240) : Fin 8 →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm fun c => (v k c : ℝ)

theorem rv_apply (k : Fin 240) (c : Fin 8) : rv k c = v k c := by simp [rv]

theorem single_eq (i : Fin 8) : Finsupp.single i (1 : ℝ) = rv (ι i) := by
  ext c
  rw [rv_apply, v_ι, Finsupp.single_apply]; split <;> simp

theorem ρ_rv (w : W8) (k : Fin 240) : ρ w (rv k) = rv (φ w k) := by
  ext c
  change toEnd (ρZ w) (rv k) c = _
  rw [toEnd_apply, rv_apply, ← ρZ_v]
  simp [Matrix.mulVec, dotProduct, rv_apply]

theorem pos_rv (k : Fin 240) : k.val < 120 ↔ ∀ c, 0 ≤ rv k c := by
  rw [pos_iff]
  simp [rv_apply]

theorem posRoots_index {α : Fin 8 →₀ ℝ} (h : α ∈ posRoots ρ) :
    ∃ k : Fin 240, k.val < 120 ∧ α = rv k := by
  obtain ⟨⟨w, i, rfl⟩, h2⟩ := h
  rw [single_eq, ρ_rv] at h2 ⊢
  exact ⟨_, (pos_rv _).2 h2, rfl⟩

/-- A reflection determines the number of its positive root. -/
theorem refl_unique {t : W8} {α β : Fin 8 →₀ ℝ} (h1 : IsReflectionIn cs ρ t α)
    (h2 : IsReflectionIn cs ρ t β) (hα : ∀ c, 0 ≤ α c) (hβ : ∀ c, 0 ≤ β c) : α = β := by
  obtain ⟨w, i, rfl, rfl⟩ := h1
  obtain ⟨u, j, rfl, ht⟩ := h2
  rw [single_eq, ρ_rv, ← pos_rv] at hα hβ
  rw [single_eq, single_eq, ρ_rv, ρ_rv]
  congr 1
  set a := φ w (ι i) with ha
  have h3 : φ (w * cs.simple i * w⁻¹) a = neg a := by
    rw [ha, map_mul, map_mul, φ_s, map_inv]
    simp [σ_ι, φ_neg]
  rw [ht, map_mul, map_mul, φ_s, map_inv] at h3
  have h4 : σ j ((φ u)⁻¹ a) = neg ((φ u)⁻¹ a) := by
    apply (φ u).injective
    rw [φ_neg]
    simpa using h3
  rcases σ_eq_neg j _ h4 with h5 | h5
  · rw [← h5]; simp
  · exfalso
    have : a = neg (φ u (ι j)) := by rw [← φ_neg, ← h5]; simp
    rw [this, neg_pos] at hα
    exact hα hβ

theorem refl_isReflectionIn (p : List (Fin 8) × Fin 8) (k : Fin 240) (h : rootNo p = k.val) :
    IsReflectionIn cs ρ (refl p) (rv k) := by
  refine ⟨cs.wordProd p.1, p.2, ?_, rfl⟩
  rw [single_eq, ρ_rv]
  congr 1
  ext
  rw [φ_run, ← h]; rfl

/-! ### The set is 2-closed -/

/-- The integral form (twice the form of the geometric representation) on root numbers. -/
def Bz (k l : Fin 240) : ℤ := ∑ i, ∑ j, v k i * Cz i j * v l j

/-- Its real version. -/
noncomputable def Br (x y : Fin 8 →₀ ℝ) : ℝ := ∑ i, ∑ j, x i * (Cz i j : ℝ) * y j

theorem Br_rv (k l : Fin 240) : Br (rv k) (rv l) = Bz k l := by
  simp [Br, Bz, rv_apply]

theorem Br_left (a b : ℝ) (x y z : Fin 8 →₀ ℝ) :
    Br (a • x + b • y) z = a * Br x z + b * Br y z := by
  simp only [Br, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem Br_right (a b : ℝ) (x y z : Fin 8 →₀ ℝ) :
    Br z (a • x + b • y) = a * Br z x + b * Br z y := by
  simp only [Br, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem B_self : ∀ k : Fin 240, Bz k k = 2 := by decide +kernel

theorem B_nonneg : ∀ j l : Fin 15, 0 ≤ Bz (cix j) (cix l) := by decide +kernel

theorem B_le : ∀ (k : Fin 240) (j : Fin 15), Bz k (cix j) ≤ 1 ∨ k = cix j := by decide +kernel

/-- The fifteen roots. -/
def C : Set (Fin 8 →₀ ℝ) := {α | ∃ j : Fin 15, α = rv (cix j)}

theorem C_closed : TwoClosed ρ C := by
  rintro _ ⟨j, rfl⟩ _ ⟨l, rfl⟩ a b ha hb h
  obtain ⟨k, -, hk⟩ := posRoots_index h
  rw [hk]
  rcases B_le k j with h1 | h1
  swap
  · exact ⟨j, by rw [h1]⟩
  rcases B_le k l with h2 | h2
  swap
  · exact ⟨l, by rw [h2]⟩
  exfalso
  have e1 : Br (rv k) (rv (cix j)) = 2 * a + b * (Bz (cix l) (cix j) : ℝ) := by
    rw [← hk, Br_left, Br_rv, Br_rv, B_self]; push_cast; ring
  have e2 : Br (rv k) (rv (cix l)) = a * (Bz (cix j) (cix l) : ℝ) + 2 * b := by
    rw [← hk, Br_left, Br_rv, Br_rv, B_self]; push_cast; ring
  have e3 : Br (rv k) (rv k) = a * Br (rv k) (rv (cix j)) + b * Br (rv k) (rv (cix l)) := by
    conv_lhs => rw [← hk]
    rw [← Br_right, hk]
  rw [Br_rv, B_self, Br_rv, Br_rv] at e3
  rw [Br_rv] at e1 e2
  have h1' : (Bz k (cix j) : ℝ) ≤ 1 := by exact_mod_cast h1
  have h2' : (Bz k (cix l) : ℝ) ≤ 1 := by exact_mod_cast h2
  have n1 : (0 : ℝ) ≤ Bz (cix l) (cix j) := by exact_mod_cast B_nonneg l j
  have n2 : (0 : ℝ) ≤ Bz (cix j) (cix l) := by exact_mod_cast B_nonneg j l
  push_cast at e3
  have m1 := mul_nonneg hb n1
  have m2 := mul_nonneg ha n2
  have m3 := mul_le_mul_of_nonneg_left h1' ha
  have m4 := mul_le_mul_of_nonneg_left h2' hb
  linarith

/-- The counterexample: fifteen reflections. -/
def A : Set W8 := {t | ∃ p ∈ words, t = refl p}

theorem refl_isReflection (p) : cs.IsReflection (refl p) := ⟨_, _, rfl⟩

theorem theta_mem : refl thetaWord ∈ bruhatPreclosure cs A := by
  refine ⟨refl_isReflection _, words.map refl, ?_, prod_eq_theta.symm, ?_⟩
  · intro u hu
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu
    exact ⟨p, hp, rfl⟩
  · intro r hr
    have hr' : r < 15 := by simpa [words] using hr
    rw [← List.map_take, ← List.map_take, prod_refl, prod_refl, length_word, length_word]
    exact cnt_lt ⟨r, hr'⟩

theorem C_sub : C ⊆ posRoots ρ := by
  rintro _ ⟨j, rfl⟩
  obtain ⟨p, -, hp⟩ := root_words j
  obtain ⟨w, i, h, -⟩ := refl_isReflectionIn p (cix j) hp
  exact ⟨⟨w, i, h⟩, (pos_rv _).1 (cix_pos j)⟩

theorem theta_notMem : refl thetaWord ∉ reflTwoClosure cs ρ A := by
  rintro ⟨α, hα, hr⟩
  have hC : α ∈ C := by
    refine Set.mem_sInter.1 hα C ⟨?_, C_sub, C_closed⟩
    rintro β ⟨hβ, _, ⟨p, hp, rfl⟩, hβ'⟩
    obtain ⟨j, hj⟩ := words_root p hp
    exact ⟨j, refl_unique hβ' (refl_isReflectionIn p _ hj) hβ.2 ((pos_rv _).1 (cix_pos j))⟩
  obtain ⟨j, rfl⟩ := hC
  have h1 := refl_isReflectionIn thetaWord ⟨119, by norm_num⟩ theta_root
  have h2 := refl_unique hr h1 ((pos_rv _).1 (cix_pos j)) ((pos_rv _).1 (by norm_num))
  have h3 : Bz (cix j) (cix j) = Bz ⟨119, by norm_num⟩ (cix j) := by
    have : Br (rv (cix j)) (rv (cix j)) = Br (rv ⟨119, by norm_num⟩) (rv (cix j)) := by rw [← h2]
    rw [Br_rv, Br_rv] at this
    exact_mod_cast this
  rw [B_self] at h3
  rcases B_le ⟨119, by norm_num⟩ j with h4 | h4
  · omega
  · exact theta_not j (by rw [← h4])

/-- The conjecture fails for the finite Coxeter group of type `E₈`. -/
theorem fails_for_E₈ : Finite W8 ∧ ¬ HoldsFor cs :=
  ⟨finite_W8, fun h => theta_notMem
    (h ρ ρ_geometric A (by rintro _ ⟨p, -, rfl⟩; exact refl_isReflection p) theta_mem)⟩

theorem solution : ¬ statement := fun h => fails_for_E₈.2 (h _ _ _ cs)

end Problems.A2609_25395_02
