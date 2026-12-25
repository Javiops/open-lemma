import Problems.A2611_21947_15.Statement

namespace Problems.A2611_21947_15

/-! ### A finite combinatorial lemma on sign patterns -/

/-- Signs of four vertices of the cube forming a regular tetrahedron. -/
def sg : Fin 4 → Fin 3 → ℤ := ![![1,1,1], ![1,-1,-1], ![-1,1,-1], ![-1,-1,1]]

/-- The 14 sign patterns of a vector of `ℝ³`, up to a global sign. -/
def T : Fin 14 → Fin 3 → ℤ := ![![0,0,0], ![1,0,0], ![0,1,0], ![0,0,1], ![0,1,1], ![0,1,-1],
  ![1,0,1], ![1,0,-1], ![1,1,0], ![1,-1,0], ![1,1,1], ![1,-1,-1], ![-1,1,-1], ![-1,-1,1]]

/-- Bit `n` of `m`, in a form that the kernel evaluates fast. -/
def bit (m n : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m n) 1) 1

/-- Pattern `r` is nonzero and compatible with the sign vector `sg j` (bit table). -/
def act (r : Fin 14) (j : Fin 4) : Bool := bit 37191434562174960 (4 * r.val + j.val)

/-- Pattern `r` is active at `j` and has nonzero coordinate `k` (bit table). -/
def cv (r : Fin 14) (j : Fin 4) (k : Fin 3) : Bool := bit 327386357800873570971914193387002906082030116966400 (12 * r.val + 3 * j.val + k.val)

/-- Pattern `r` is nonzero and its coordinate `k` is zero (bit table). -/
def tz (r : Fin 14) (k : Fin 3) : Bool := bit 608737136 (3 * r.val + k.val)

/-- `T r l * T r m = 1` (bit table). -/
def ps (r : Fin 14) (l m : Fin 3) : Bool := bit 47132376256672465362332803200135987712 (9 * r.val + 3 * l.val + m.val)

/-- `T r l * T r m = -1` (bit table). -/
def ng (r : Fin 14) (l m : Fin 3) : Bool := bit 37938215472389622965845516702065885184 (9 * r.val + 3 * l.val + m.val)

lemma act_spec : ∀ r j, act r j = (decide (r ≠ 0) &&
    (decide (∀ k, 0 ≤ sg j k * T r k) || decide (∀ k, sg j k * T r k ≤ 0))) := by decide +kernel

lemma cv_spec : ∀ r j k, cv r j k = (act r j && decide (T r k ≠ 0)) := by decide +kernel

lemma tz_spec : ∀ r k, tz r k = true → r ≠ 0 ∧ T r k = 0 := by decide +kernel

lemma ps_spec : ∀ r l m, ps r l m = true → T r l * T r m = 1 := by decide +kernel

lemma ng_spec : ∀ r l m, ng r l m = true → T r l * T r m = -1 := by decide +kernel

def e4 (f : Fin 4 → Bool) : Bool := f ⟨0, by decide⟩ || f ⟨1, by decide⟩ || f ⟨2, by decide⟩ || f ⟨3, by decide⟩

def a4 (f : Fin 4 → Bool) : Bool := f ⟨0, by decide⟩ && f ⟨1, by decide⟩ && f ⟨2, by decide⟩ && f ⟨3, by decide⟩

def e3 (f : Fin 3 → Bool) : Bool := f ⟨0, by decide⟩ || f ⟨1, by decide⟩ || f ⟨2, by decide⟩

def a14 (f : Fin 14 → Bool) : Bool :=
  f ⟨0, by decide⟩ && f ⟨1, by decide⟩ && f ⟨2, by decide⟩ && f ⟨3, by decide⟩ &&
  f ⟨4, by decide⟩ && f ⟨5, by decide⟩ && f ⟨6, by decide⟩ && f ⟨7, by decide⟩ &&
  f ⟨8, by decide⟩ && f ⟨9, by decide⟩ && f ⟨10, by decide⟩ && f ⟨11, by decide⟩ &&
  f ⟨12, by decide⟩ && f ⟨13, by decide⟩

lemma e4_iff (f : Fin 4 → Bool) : e4 f = true ↔ ∃ i, f i = true := by
  constructor
  · intro h
    simp only [e4, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h <;> exact ⟨_, h⟩
  · rintro ⟨i, h⟩
    simp only [e4, Bool.or_eq_true]
    fin_cases i <;> simp_all

lemma a4_iff (f : Fin 4 → Bool) : a4 f = true ↔ ∀ i, f i = true := by
  constructor
  · intro h i
    simp only [a4, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    fin_cases i <;> assumption
  · intro h
    simp only [a4, h, Bool.and_self]

lemma e3_iff (f : Fin 3 → Bool) : e3 f = true ↔ ∃ i, f i = true := by
  constructor
  · intro h
    simp only [e3, Bool.or_eq_true] at h
    rcases h with (h | h) | h <;> exact ⟨_, h⟩
  · rintro ⟨i, h⟩
    simp only [e3, Bool.or_eq_true]
    fin_cases i <;> simp_all

lemma a14_iff (f : Fin 14 → Bool) (h : a14 f = true) : ∀ i, f i = true := by
  intro i
  simp only [a14, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  fin_cases i <;> assumption

/-- boolean disequality -/
def nq {n : ℕ} (i j : Fin n) : Bool := !(Nat.beq i.val j.val)

lemma nq_iff {n : ℕ} (i j : Fin n) : nq i j = true ↔ i ≠ j := by
  unfold nq
  rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq, Fin.ext_iff.not.symm]

/-- boolean strict order -/
def ltb (l m : Fin 3) : Bool := Nat.ble (l.val + 1) m.val

section

variable (r : Fin 4 → Fin 14)

/-- Coordinate `k` is served at `j` by nobody but possibly `i`. -/
def only (j : Fin 4) (k : Fin 3) (i : Fin 4) : Bool := a4 fun i' => !(nq i' i) || !(cv (r i') j k)

def single (i : Fin 4) (l m : Fin 3) : Bool := e4 fun j => only r j l i && only r j m i

def dbl (i : Fin 4) (l : Fin 3) (q : Fin 4) (k : Fin 3) : Bool :=
  e4 fun j => only r j l i && only r j k q && a4 fun i' => !(nq i' i) || !(nq i' q) || !(act (r i') j)

def vert (i : Fin 4) (k : Fin 3) : Bool := a4 fun q' => Nat.ble 3 q'.val || Nat.beq q'.val k.val ||
  tz (r i) ⟨q'.val % 3, Nat.mod_lt _ (by decide)⟩

def cDep : Bool := e4 fun i4 => e3 fun k => a4 fun i => !(nq i i4) || tz (r i) k

def cA : Bool := e4 fun i0 => vert r i0 ⟨0, by decide⟩ && e4 fun i1 => nq i1 i0 && vert r i1 ⟨1, by decide⟩ &&
  e4 fun i2 => nq i2 i0 && nq i2 i1 && vert r i2 ⟨2, by decide⟩

def cE : Bool := a4 fun i => single r i ⟨0, by decide⟩ ⟨1, by decide⟩ && single r i ⟨1, by decide⟩ ⟨2, by decide⟩

def opp (r r' : Fin 14) (l m : Fin 3) : Bool := (ps r l m && ng r' l m) || (ng r l m && ps r' l m)

def cB : Bool := e3 fun l => e3 fun m => ltb l m && e4 fun i1 => single r i1 l m && a4 fun i =>
  !(nq i i1) || (tz (r i) l && tz (r i) m) || (opp (r i) (r i1) l m && single r i l m)

def cC : Bool := e3 fun k => e3 fun l => nq k l && e3 fun m => ltb l m && nq k m &&
  e4 fun i0 => vert r i0 k && e4 fun i1 => nq i1 i0 && tz (r i1) k && single r i1 l m &&
  e4 fun i2 => nq i2 i0 && nq i2 i1 && tz (r i2) k && opp (r i1) (r i2) l m && single r i2 l m

def cG : Bool := e3 fun k => e3 fun l => nq k l && e4 fun i1 => tz (r i1) k && e4 fun i2 =>
  nq i2 i1 && tz (r i2) k && e4 fun i3 => nq i3 i1 && nq i3 i2 && tz (r i3) l && e4 fun i4 =>
  nq i4 i1 && nq i4 i2 && nq i4 i3 && tz (r i4) l && dbl r i1 l i3 k && dbl r i2 l i3 k && dbl r i1 l i4 k

def cF : Bool := e4 fun i1 => tz (r i1) ⟨0, by decide⟩ && e4 fun i2 => nq i2 i1 && tz (r i2) ⟨1, by decide⟩ &&
  e4 fun i3 => nq i3 i1 && nq i3 i2 && tz (r i3) ⟨2, by decide⟩ &&
  dbl r i1 ⟨1, by decide⟩ i2 ⟨0, by decide⟩ && dbl r i1 ⟨2, by decide⟩ i3 ⟨0, by decide⟩ &&
  dbl r i2 ⟨2, by decide⟩ i3 ⟨1, by decide⟩

def cls : Bool := cDep r || (cA r || (cC r || (cB r || (cG r || (cF r || cE r)))))

def Cover : Prop := ∀ j k, ∃ i, cv (r i) j k = true

def Only (j : Fin 4) (k : Fin 3) (i : Fin 4) : Prop := ∀ i', i' ≠ i → cv (r i') j k = false

def Single (i : Fin 4) (l m : Fin 3) : Prop := ∃ j, Only r j l i ∧ Only r j m i

def Dbl (i : Fin 4) (l : Fin 3) (q : Fin 4) (k : Fin 3) : Prop :=
  ∃ j, Only r j l i ∧ Only r j k q ∧ ∀ i', i' ≠ i → i' ≠ q → act (r i') j = false

def Vert (i : Fin 4) (k : Fin 3) : Prop := r i ≠ 0 ∧ ∀ q, q ≠ k → T (r i) q = 0

def Zer (i : Fin 4) (k : Fin 3) : Prop := r i ≠ 0 ∧ T (r i) k = 0

lemma only_iff (j k i) : only r j k i = true ↔ Only r j k i := by
  unfold only Only; rw [a4_iff]
  refine forall_congr' fun i' => ?_
  rw [← nq_iff]
  cases nq i' i <;> cases cv (r i') j k <;> simp

lemma single_iff (i l m) : single r i l m = true ↔ Single r i l m := by
  unfold single Single; rw [e4_iff]
  simp only [Bool.and_eq_true, only_iff]

lemma dbl_iff (i l q k) : dbl r i l q k = true ↔ Dbl r i l q k := by
  unfold dbl Dbl; rw [e4_iff]
  simp only [Bool.and_eq_true, only_iff, a4_iff, and_assoc]
  refine exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun i' => ?_))
  rw [← nq_iff, ← nq_iff]
  cases nq i' i <;> cases nq i' q <;> cases act (r i') j <;> simp

lemma tz_imp {i k} (h : tz (r i) k = true) : Zer r i k := tz_spec _ _ h

lemma vert_imp {i k} (h : vert r i k = true) : Vert r i k := by
  unfold vert at h; rw [a4_iff] at h
  have h' : ∀ q, q ≠ k → tz (r i) q = true := by
    intro q hq
    have := h ⟨q.val, by omega⟩
    simp only [Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at this
    rcases this with (h | h) | h
    · omega
    · exact absurd (Fin.ext h) hq
    · have e : (⟨q.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = q := Fin.ext (Nat.mod_eq_of_lt q.isLt)
      rwa [e] at h
  have hk : ∀ k : Fin 3, ∃ q, q ≠ k := by decide
  obtain ⟨q, hq⟩ := hk k
  exact ⟨(tz_spec _ _ (h' q hq)).1, fun q hq => (tz_spec _ _ (h' q hq)).2⟩

lemma ltb_imp {l m : Fin 3} (h : ltb l m = true) : l < m := by
  unfold ltb at h; rw [Nat.ble_eq] at h; exact h

end

lemma opp_imp {r r' : Fin 14} {l m : Fin 3} (h : opp r r' l m = true) :
    T r l * T r m = - (T r' l * T r' m) := by
  unfold opp at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ps_spec _ _ _ h1, ng_spec _ _ _ h2]; norm_num
  · rw [ng_spec _ _ _ h1, ps_spec _ _ _ h2]

section

variable (r : Fin 4 → Fin 14)

def CDep : Prop := ∃ i4 k, ∀ i, i ≠ i4 → Zer r i k

def CA : Prop :=
  ∃ i0 i1, i1 ≠ i0 ∧ ∃ i2, i2 ≠ i0 ∧ i2 ≠ i1 ∧ Vert r i0 0 ∧ Vert r i1 1 ∧ Vert r i2 2

def CE : Prop := ∀ i, Single r i 0 1 ∧ Single r i 1 2

def CB : Prop :=
  ∃ l m, l < m ∧ ∃ i1, Single r i1 l m ∧ ∀ i, i ≠ i1 →
    (Zer r i l ∧ Zer r i m) ∨ (Single r i l m ∧
      T (r i) l * T (r i) m = - (T (r i1) l * T (r i1) m))

def CC : Prop :=
  ∃ k l m, l < m ∧ k ≠ l ∧ k ≠ m ∧ ∃ i0, Vert r i0 k ∧ ∃ i1, i1 ≠ i0 ∧ Zer r i1 k ∧ Single r i1 l m ∧
    ∃ i2, i2 ≠ i0 ∧ i2 ≠ i1 ∧ Zer r i2 k ∧ Single r i2 l m ∧
      T (r i1) l * T (r i1) m = - (T (r i2) l * T (r i2) m)

def CG : Prop :=
  ∃ k l, k ≠ l ∧ ∃ i1, Zer r i1 k ∧ ∃ i2, i2 ≠ i1 ∧ Zer r i2 k ∧ ∃ i3, i3 ≠ i1 ∧ i3 ≠ i2 ∧
    Zer r i3 l ∧ ∃ i4, i4 ≠ i1 ∧ i4 ≠ i2 ∧ i4 ≠ i3 ∧ Zer r i4 l ∧
      Dbl r i1 l i3 k ∧ Dbl r i2 l i3 k ∧ Dbl r i1 l i4 k

def CF : Prop :=
  ∃ i1, Zer r i1 0 ∧ ∃ i2, i2 ≠ i1 ∧ Zer r i2 1 ∧ ∃ i3, i3 ≠ i1 ∧ i3 ≠ i2 ∧ Zer r i3 2 ∧
    Dbl r i1 1 i2 0 ∧ Dbl r i1 2 i3 0 ∧ Dbl r i2 2 i3 1

lemma cls_imp (h : cls r = true) :
    CDep r ∨ CA r ∨ CE r ∨ CB r ∨ CC r ∨ CG r ∨ CF r := by
  unfold cls at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h | h | h | h | h | h
  · left
    simp only [cDep, e4_iff, e3_iff, a4_iff] at h
    obtain ⟨i4, k, h⟩ := h
    refine ⟨i4, k, fun i hi => ?_⟩
    have := h i
    rw [(nq_iff _ _).2 hi] at this
    exact tz_imp r (by simpa using this)
  · right; left
    simp only [cA, e4_iff, Bool.and_eq_true, nq_iff] at h
    obtain ⟨i0, v0, i1, ⟨n1, v1⟩, i2, ⟨n2, n3⟩, v2⟩ := h
    exact ⟨i0, i1, n1, i2, n2, n3, vert_imp r v0, vert_imp r v1, vert_imp r v2⟩
  · right; right; right; right; left
    simp only [cC, e4_iff, e3_iff, Bool.and_eq_true, nq_iff, single_iff] at h
    obtain ⟨k, l, n1, m, ⟨hlm, n2⟩, i0, v0, i1, ⟨⟨m1, z1⟩, s1⟩, i2, ⟨⟨⟨m2, m3⟩, z2⟩, o⟩, s2⟩ := h
    exact ⟨k, l, m, ltb_imp hlm, n1, n2, i0, vert_imp r v0, i1, m1, tz_imp r z1, s1, i2, m2, m3,
      tz_imp r z2, s2, opp_imp o⟩
  · right; right; right; left
    simp only [cB, e4_iff, e3_iff, a4_iff, Bool.and_eq_true, single_iff] at h
    obtain ⟨l, m, hlm, i1, s1, h⟩ := h
    refine ⟨l, m, ltb_imp hlm, i1, s1, fun i hi => ?_⟩
    have := h i
    rw [(nq_iff _ _).2 hi] at this
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, single_iff] at this
    rcases this with h | h
    · exact Or.inl ⟨tz_imp r h.1, tz_imp r h.2⟩
    · exact Or.inr ⟨h.2, opp_imp h.1⟩
  · right; right; right; right; right; left
    simp only [cG, e4_iff, e3_iff, Bool.and_eq_true, nq_iff, dbl_iff] at h
    obtain ⟨k, l, n, i1, z1, i2, ⟨n2, z2⟩, i3, ⟨⟨n3, n4⟩, z3⟩, i4,
      ⟨⟨⟨⟨⟨⟨n5, n6⟩, n7⟩, z4⟩, d1⟩, d2⟩, d3⟩⟩ := h
    exact ⟨k, l, n, i1, tz_imp r z1, i2, n2, tz_imp r z2, i3, n3, n4, tz_imp r z3, i4, n5, n6, n7,
      tz_imp r z4, d1, d2, d3⟩
  · right; right; right; right; right; right
    simp only [cF, e4_iff, Bool.and_eq_true, nq_iff, dbl_iff] at h
    obtain ⟨i1, z1, i2, ⟨n2, z2⟩, i3, ⟨⟨⟨⟨⟨n3, n4⟩, z3⟩, d1⟩, d2⟩, d3⟩⟩ := h
    exact ⟨i1, tz_imp r z1, i2, n2, tz_imp r z2, i3, n3, n4, tz_imp r z3, d1, d2, d3⟩
  · right; right; left
    simp only [cE, a4_iff, Bool.and_eq_true, single_iff] at h
    exact h

end

/-- `mask r` has bit `3 * j + k` set iff `cv r j k`. -/
def mask : Fin 14 → ℕ := ![0, 585, 1170, 2340, 54, 3456, 325, 2600, 1539, 216, 7, 56, 448, 3584]

lemma mask_spec : ∀ (r : Fin 14) (j : Fin 4) (k : Fin 3),
    (mask r).testBit (3 * j.val + k.val) = cv r j k := by decide +kernel

lemma cover_mask (r : Fin 4 → Fin 14) (h : Cover r) :
    mask (r 0) ||| mask (r 1) ||| mask (r 2) ||| mask (r 3) = 4095 := by
  have hb : ∀ r, mask r < 2 ^ 12 := by decide +kernel
  apply Nat.eq_of_testBit_eq
  intro n
  by_cases hn : n < 12
  · have h1 : (4095 : ℕ).testBit n = true := by interval_cases n <;> decide
    rw [h1]
    obtain ⟨i, hi⟩ := h ⟨n / 3, by omega⟩ ⟨n % 3, by omega⟩
    have h2 := mask_spec (r i) ⟨n / 3, by omega⟩ ⟨n % 3, by omega⟩
    rw [hi] at h2
    have h3 : 3 * (n / 3) + n % 3 = n := by omega
    simp only [h3] at h2
    simp only [Nat.testBit_or, Bool.or_eq_true]
    fin_cases i <;> simp_all
  · have h0 : ∀ m, m < 2 ^ 12 → m.testBit n = false := fun m hm =>
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp only [Nat.testBit_or, h0 _ (hb _), h0 4095 (by norm_num), Bool.or_false]

/-- Four patterns as a function. -/
def quad (r0 r1 r2 r3 : Fin 14) (i : Fin 4) : Fin 14 :=
  match i with
  | ⟨0, _⟩ => r0
  | ⟨1, _⟩ => r1
  | ⟨2, _⟩ => r2
  | ⟨3, _⟩ => r3

/-- All quadruples with first pattern `r0` (whose mask is `m0`) are covered by the seven cases. -/
def slice (m0 : ℕ) (r0 : Fin 14) : Bool :=
  a14 fun r1 => a14 fun r2 => a14 fun r3 =>
    !(Nat.beq (Nat.lor (Nat.lor (Nat.lor m0 (mask r1)) (mask r2)) (mask r3)) 4095) ||
      cls (quad r0 r1 r2 r3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma slice0 : slice 0 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma slice1 : slice 585 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma slice2 : slice 1170 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma slice3 : slice 2340 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma slice4 : slice 54 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma slice5 : slice 3456 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma slice6 : slice 325 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma slice7 : slice 2600 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma slice8 : slice 1539 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma slice9 : slice 216 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma slice10 : slice 7 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma slice11 : slice 56 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma slice12 : slice 448 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma slice13 : slice 3584 13 = true := by decide +kernel

lemma slices (r0 : Fin 14) : slice (mask r0) r0 = true := by
  fin_cases r0
  · exact slice0
  · exact slice1
  · exact slice2
  · exact slice3
  · exact slice4
  · exact slice5
  · exact slice6
  · exact slice7
  · exact slice8
  · exact slice9
  · exact slice10
  · exact slice11
  · exact slice12
  · exact slice13

lemma combi (r : Fin 4 → Fin 14) (h : Cover r) :
    CDep r ∨ CA r ∨ CE r ∨ CB r ∨ CC r ∨ CG r ∨ CF r := by
  apply cls_imp
  have h1 := a14_iff _ (a14_iff _ (a14_iff _ (slices (r 0)) (r 1)) (r 2)) (r 3)
  have h2 : Nat.beq (Nat.lor (Nat.lor (Nat.lor (mask (r 0)) (mask (r 1))) (mask (r 2))) (mask (r 3)))
      4095 = true := by rw [Nat.beq_eq]; exact cover_mask r h
  rw [h2] at h1
  have e : quad (r 0) (r 1) (r 2) (r 3) = r := by
    funext i; fin_cases i <;> rfl
  rw [e] at h1
  simpa using h1

/-! ### The real-algebraic core -/

lemma T_sq : ∀ (r : Fin 14) (k : Fin 3), T r k = 0 ∨ T r k * T r k = 1 := by decide +kernel

lemma patt_fin : ∀ e0 e1 e2 : SignType, ∃ r : Fin 14,
    (∀ k, ((![e0, e1, e2] k : SignType) : ℤ) = T r k) ∨
    (∀ k, ((![e0, e1, e2] k : SignType) : ℤ) = - T r k) := by decide +kernel

lemma patt (x : Fin 3 → ℝ) : ∃ r : Fin 14, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    (∀ k, x k = s * (T r k : ℝ) * |x k|) ∧ ∀ k, T r k = 0 ↔ x k = 0 := by
  obtain ⟨r, hr⟩ := patt_fin (SignType.sign (x 0)) (SignType.sign (x 1)) (SignType.sign (x 2))
  have e : ∀ k, ![SignType.sign (x 0), SignType.sign (x 1), SignType.sign (x 2)] k
      = SignType.sign (x k) := by intro k; fin_cases k <;> rfl
  have hx : ∀ k, (((SignType.sign (x k) : SignType) : ℤ) : ℝ) * |x k| = x k := by
    intro k
    have := sign_mul_abs (x k)
    rcases lt_trichotomy (x k) 0 with h | h | h
    · simp [sign_neg h, abs_of_neg h]
    · simp [h]
    · simp [sign_pos h, abs_of_pos h]
  have h0 : ∀ k, ((SignType.sign (x k) : SignType) : ℤ) = 0 ↔ x k = 0 := by
    intro k
    rcases lt_trichotomy (x k) 0 with h | h | h
    · simp [sign_neg h, h.ne]
    · simp [h]
    · simp [sign_pos h, h.ne']
  rcases hr with hr | hr
  · refine ⟨r, 1, Or.inl rfl, fun k => ?_, fun k => ?_⟩
    · have := hr k; rw [e] at this; have h2 := hx k; rw [this] at h2; linarith
    · have := hr k; rw [e] at this; rw [← this]; exact h0 k
  · refine ⟨r, -1, Or.inr rfl, fun k => ?_, fun k => ?_⟩
    · have := hr k; rw [e] at this; have h2 := hx k; rw [this] at h2; push_cast at h2; linarith
    · have := hr k; rw [e] at this; rw [← h0 k, this]; simp

lemma sum4 (f : Fin 4 → ℝ) : ∀ i0 i1 i2 i3 : Fin 4, i1 ≠ i0 → i2 ≠ i0 → i2 ≠ i1 → i3 ≠ i0 →
    i3 ≠ i1 → i3 ≠ i2 → ∑ i, f i = f i0 + f i1 + f i2 + f i3 := by
  intro i0 i1 i2 i3 h1 h2 h3 h4 h5 h6
  have hu : (Finset.univ : Finset (Fin 4)) = {i0, i1, i2, i3} := by
    revert i0 i1 i2 i3; decide
  rw [hu, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ring
  · simp [h6.symm]
  · simp [h3.symm, h5.symm]
  · simp [h1.symm, h2.symm, h4.symm]

lemma fourth : ∀ i0 i1 i2 : Fin 4, ∃ i3, i3 ≠ i0 ∧ i3 ≠ i1 ∧ i3 ≠ i2 := by decide

lemma sg_vals : ∀ j k, sg j k = 1 ∨ sg j k = -1 := by decide

/-- coefficients of the linear relation -/
def cf : Fin 4 → ℝ := ![2, 2, 2, -1]

lemma cf_abs (i : Fin 4) : |cf i| = if i = 3 then 1 else 2 := by
  fin_cases i <;> simp [cf]

lemma cf_ge (i : Fin 4) : 1 ≤ |cf i| := by rw [cf_abs]; split_ifs <;> norm_num

lemma cf_le (i : Fin 4) : |cf i| ≤ 2 := by rw [cf_abs]; split_ifs <;> norm_num

lemma cf_ne (i : Fin 4) : cf i ≠ 0 := by
  intro h; have := cf_ge i; rw [h] at this; norm_num at this

lemma harm {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) (h : P + Q = 3 * P * Q) : 1 / P + 1 / Q = 3 := by
  field_simp; linarith

lemma harm4 {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) (h : P + Q = 1) : 4 ≤ 1 / P + 1 / Q := by
  have : 1 / P + 1 / Q = 1 / (P * Q) := by field_simp; linarith
  rw [this, le_div_iff₀ (mul_pos hP hQ)]
  nlinarith [sq_nonneg (P - Q)]

/-- There are no four points `g i` of the octahedron, tied by the relation
`g 3 = 2 (g 0 + g 1 + g 2)`, whose symmetric hull contains the centres of all facets. -/
theorem core (g : Fin 4 → Fin 3 → ℝ) (a : Fin 4 → Fin 4 → ℝ)
    (h1 : ∀ i, ∑ k, |g i k| ≤ 1) (h2 : ∀ j, ∑ i, |a j i| ≤ 1)
    (h3 : ∀ j k, ∑ i, a j i * g i k = (sg j k : ℝ) / 3)
    (hc : ∀ k, ∑ i, cf i * g i k = 0) : False := by
  have sgsq : ∀ j k, (sg j k : ℝ) * sg j k = 1 := by
    intro j k; rcases sg_vals j k with h | h <;> rw [h] <;> norm_num
  have sgabs : ∀ j k, |(sg j k : ℝ)| = 1 := by
    intro j k; rcases sg_vals j k with h | h <;> rw [h] <;> norm_num
  have tn : ∀ j i k, a j i * sg j k * g i k ≤ |a j i| * |g i k| := by
    intro j i k
    calc a j i * sg j k * g i k ≤ |a j i * sg j k * g i k| := le_abs_self _
      _ = _ := by rw [abs_mul, abs_mul, sgabs, mul_one]
  have tot : ∀ j, ∑ i, ∑ k, a j i * sg j k * g i k = 1 := by
    intro j
    rw [Finset.sum_comm]
    have : ∀ k, ∑ i, a j i * sg j k * g i k = 1 / 3 := by
      intro k
      calc ∑ i, a j i * sg j k * g i k = sg j k * ∑ i, a j i * g i k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
        _ = 1 / 3 := by rw [h3]; linear_combination (1/3) * sgsq j k
    simp [this]
  have key : ∀ j, (∑ i, |a j i| * (1 - ∑ k, |g i k|)) +
      (∑ i, ∑ k, (|a j i| * |g i k| - a j i * sg j k * g i k)) + (1 - ∑ i, |a j i|) = 0 := by
    intro j
    have := tot j
    simp only [Finset.sum_sub_distrib, mul_sub, mul_one, Finset.mul_sum] at this ⊢
    linarith
  have p1 : ∀ j i, 0 ≤ |a j i| * (1 - ∑ k, |g i k|) := fun j i =>
    mul_nonneg (abs_nonneg _) (by linarith [h1 i])
  have p2 : ∀ j i, 0 ≤ ∑ k, (|a j i| * |g i k| - a j i * sg j k * g i k) := fun j i =>
    Finset.sum_nonneg (fun k _ => by linarith [tn j i k])
  have f1 : ∀ j, ∑ i, |a j i| = 1 := by
    intro j
    have A := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => p1 j i)
    have B := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => p2 j i)
    linarith [key j, h2 j]
  have f3 : ∀ j i, |a j i| * (1 - ∑ k, |g i k|) = 0 := by
    intro j i
    have A := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => p1 j i)
    have B := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => p2 j i)
    have C : ∑ i, |a j i| * (1 - ∑ k, |g i k|) = 0 := by linarith [key j, h2 j]
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => p1 j i)).1 C i (Finset.mem_univ _)
  have f2 : ∀ j i k, a j i * sg j k * g i k = |a j i| * |g i k| := by
    intro j i k
    have A := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => p1 j i)
    have B := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => p2 j i)
    have C : ∑ i, ∑ k, (|a j i| * |g i k| - a j i * sg j k * g i k) = 0 := by
      linarith [key j, h2 j]
    have E := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => p2 j i)).1 C i (Finset.mem_univ _)
    have F := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => by linarith [tn j i k])).1 E k (Finset.mem_univ _)
    linarith
  have f4 : ∀ j k, ∑ i, |a j i| * |g i k| = 1 / 3 := by
    intro j k
    calc ∑ i, |a j i| * |g i k| = sg j k * ∑ i, a j i * g i k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by rw [← f2]; ring)
      _ = 1 / 3 := by rw [h3]; linear_combination (1/3) * sgsq j k
  have hr : ∀ i, ∃ r : Fin 14, (r = 0 → ∑ k, |g i k| ≠ 1) ∧ (r ≠ 0 → ∑ k, |g i k| = 1 ∧
      (∀ k, T r k = 0 ↔ g i k = 0) ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ k, g i k = s * (T r k : ℝ) * |g i k|) := by
    intro i
    by_cases hu : ∑ k, |g i k| = 1
    · obtain ⟨r, s, hs, hs1, hs2⟩ := patt (g i)
      refine ⟨r, fun h0 => ?_, fun _ => ⟨hu, hs2, s, hs, hs1⟩⟩
      exfalso
      have : ∀ k, g i k = 0 := fun k => (hs2 k).1 (by rw [h0]; revert k; decide)
      simp [this] at hu
    · exact ⟨0, fun _ => hu, fun h => absurd rfl h⟩
  choose r r0 r1 using hr
  have act_of : ∀ j i, a j i ≠ 0 → act (r i) j = true := by
    intro j i ha
    have hu : ∑ k, |g i k| = 1 := by
      rcases mul_eq_zero.1 (f3 j i) with h | h
      · exact absurd (abs_eq_zero.1 h) ha
      · linarith
    have hne : r i ≠ 0 := fun h => r0 i h hu
    obtain ⟨-, hz, s, hs, hsk⟩ := r1 i hne
    have hq : ∀ k, 0 ≤ (a j i * s) * ((sg j k : ℝ) * T (r i) k) := by
      intro k
      by_cases hg : g i k = 0
      · have := (hz k).2 hg; simp [this]
      · have hp : 0 < |g i k| := abs_pos.2 hg
        have e1 : (a j i * s) * ((sg j k : ℝ) * T (r i) k) * |g i k| = |a j i| * |g i k| := by
          rw [← f2 j i k]; conv_rhs => rw [hsk k]
          ring
        have := mul_right_cancel₀ hp.ne' e1
        rw [this]; exact abs_nonneg _
    have hs0 : s ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
    rw [act_spec]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne (mul_ne_zero ha hs0) with h | h
    · right; intro k
      have := nonpos_of_mul_nonneg_right (hq k) h
      exact_mod_cast this
    · left; intro k
      have := nonneg_of_mul_nonneg_right (hq k) h
      exact_mod_cast this
  have act_ne : ∀ j i, act (r i) j = true → r i ≠ 0 := by
    intro j i h; rw [act_spec] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
  have zero_of : ∀ j i k, cv (r i) j k = false → |a j i| * |g i k| = 0 := by
    intro j i k h
    by_cases ha : a j i = 0
    · simp [ha]
    · have h5 := act_of j i ha
      rw [cv_spec, h5] at h
      simp only [Bool.true_and, decide_eq_false_iff_not, not_not] at h
      rw [((r1 i (act_ne j i h5)).2.1 k).1 h]; simp
  have hcover : Cover r := by
    intro j k
    by_contra hcon
    push Not at hcon
    have : ∑ i, |a j i| * |g i k| = 0 := Finset.sum_eq_zero (fun i _ =>
      zero_of j i k (by simpa using hcon i))
    rw [f4] at this; norm_num at this
  have only_eq : ∀ j k i, Only r j k i → |a j i| * |g i k| = 1 / 3 := by
    intro j k i h
    rw [← f4 j k]; symm
    exact Finset.sum_eq_single i (fun i' _ hi' => zero_of j i' k (h i' hi'))
      (fun h => absurd (Finset.mem_univ _) h)
  have ne_of : ∀ j i k, |a j i| * |g i k| = 1 / 3 → a j i ≠ 0 ∧ 0 < |g i k| := by
    intro j i k h
    constructor
    · intro h0; rw [h0] at h; norm_num at h
    · rcases (abs_nonneg (g i k)).eq_or_lt with h0 | h0
      · rw [← h0] at h; norm_num at h
      · exact h0
  have single_eq : ∀ i l m, Single r i l m → |g i l| = |g i m| ∧ 0 < |g i l| ∧ r i ≠ 0 := by
    rintro i l m ⟨j, hl, hm⟩
    have el := only_eq j l i hl
    have em := only_eq j m i hm
    obtain ⟨ha, hp⟩ := ne_of j i l el
    exact ⟨mul_left_cancel₀ (abs_ne_zero.2 ha) (el.trans em.symm), hp,
      act_ne j i (act_of j i ha)⟩
  have single_sgn : ∀ i l m, Single r i l m →
      g i m = ((T (r i) l * T (r i) m : ℤ) : ℝ) * g i l ∧
      ((T (r i) l * T (r i) m : ℤ) : ℝ) * ((T (r i) l * T (r i) m : ℤ) : ℝ) = 1 := by
    intro i l m h
    obtain ⟨e, hp, hne⟩ := single_eq i l m h
    obtain ⟨-, hz, s, hs, hsk⟩ := r1 i hne
    have hTl : ((T (r i) l : ℤ) : ℝ) * (T (r i) l : ℤ) = 1 := by
      rcases T_sq (r i) l with h | h
      · exact absurd ((hz l).1 h) (abs_pos.1 hp)
      · exact_mod_cast h
    have hTm : ((T (r i) m : ℤ) : ℝ) * (T (r i) m : ℤ) = 1 := by
      rcases T_sq (r i) m with h | h
      · exact absurd ((hz m).1 h) (abs_pos.1 (e ▸ hp))
      · exact_mod_cast h
    push_cast
    constructor
    · have hl := hsk l
      have hm := hsk m
      rw [← e] at hm
      calc g i m = s * (T (r i) m : ℝ) * |g i l| := hm
        _ = ((T (r i) l : ℝ) * T (r i) m) * (s * (T (r i) l : ℝ) * |g i l|) := by
            linear_combination (-(s * (T (r i) m : ℝ) * |g i l|)) * hTl
        _ = _ := by rw [← hl]
    · linear_combination (T (r i) m : ℝ) * (T (r i) m : ℝ) * hTl + hTm
  have dbl_eq : ∀ i l q k, q ≠ i → Dbl r i l q k →
      0 < |g i l| ∧ 0 < |g q k| ∧ 1 / |g i l| + 1 / |g q k| = 3 := by
    rintro i l q k hq ⟨j, hl, hk, ho⟩
    have el := only_eq j l i hl
    have ek := only_eq j k q hk
    have s2 : ∑ i', |a j i'| = |a j i| + |a j q| :=
      Finset.sum_eq_add i q hq.symm (fun i' _ hi' => by
        by_contra h0
        have := act_of j i' (abs_ne_zero.1 h0)
        rw [ho i' hi'.1 hi'.2] at this; exact absurd this (by simp))
        (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)
    rw [f1] at s2
    have pl := (ne_of j i l el).2
    have pk := (ne_of j q k ek).2
    refine ⟨pl, pk, ?_⟩
    have e1 : 1 / |g i l| = 3 * |a j i| := by field_simp; linarith
    have e2 : 1 / |g q k| = 3 * |a j q| := by field_simp; linarith
    rw [e1, e2]; linarith
  have zer : ∀ i k, Zer r i k → g i k = 0 := fun i k h => ((r1 i h.1).2.1 k).1 h.2
  have one : ∀ i, r i ≠ 0 → |g i 0| + |g i 1| + |g i 2| = 1 := by
    intro i h; have := (r1 i h).1; rwa [Fin.sum_univ_three] at this
  have vert : ∀ i k, Vert r i k → |g i k| = 1 ∧ ∀ q, q ≠ k → g i q = 0 := by
    intro i k h
    have hz : ∀ q, q ≠ k → g i q = 0 := fun q hq => ((r1 i h.1).2.1 q).1 (h.2 q hq)
    refine ⟨?_, hz⟩
    have := (r1 i h.1).1
    rwa [Finset.sum_eq_single k (fun q _ hq => by rw [hz q hq]; simp)
      (fun h => absurd (Finset.mem_univ _) h)] at this
  have h1' : ∀ i, |g i 0| + |g i 1| + |g i 2| ≤ 1 := by
    intro i; have := h1 i; rwa [Fin.sum_univ_three] at this
  -- two-term relations
  have two : ∀ i i' k, cf i * g i k + cf i' * g i' k = 0 → |cf i| * |g i k| = |cf i'| * |g i' k| := by
    intro i i' k h
    rw [← abs_mul, ← abs_mul, eq_neg_of_add_eq_zero_left h, abs_neg]
  rcases combi r hcover with h | h | h | h | h | h | h
  · -- dependent
    obtain ⟨i4, k, h⟩ := h
    have hz : ∀ i, i ≠ i4 → g i k = 0 := fun i hi => zer i k (h i hi)
    have e := hc k
    rw [Finset.sum_eq_single i4 (fun i _ hi => by rw [hz i hi, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)] at e
    have h4 : g i4 k = 0 := (mul_eq_zero.1 e).resolve_left (cf_ne i4)
    have hall : ∀ i, g i k = 0 := fun i => by
      by_cases hi : i = i4
      · rw [hi]; exact h4
      · exact hz i hi
    have := f4 0 k
    simp [hall] at this
  · -- three vertices of the octahedron
    obtain ⟨i0, i1, n1, i2, n2, n3, v0, v1, v2⟩ := h
    obtain ⟨i3, m0, m1, m2⟩ := fourth i0 i1 i2
    have w0 := vert _ _ v0
    have w1 := vert _ _ v1
    have w2 := vert _ _ v2
    have e : ∀ k, cf i0 * g i0 k + cf i1 * g i1 k + cf i2 * g i2 k + cf i3 * g i3 k = 0 := by
      intro k; rw [← hc k]; exact (sum4 (fun i => cf i * g i k) i0 i1 i2 i3 n1 n2 n3 m0 m1 m2).symm
    have e0 := two i0 i3 0 (by
      have := e 0; rw [w1.2 0 (by decide), w2.2 0 (by decide)] at this; linarith)
    have e1 := two i1 i3 1 (by
      have := e 1; rw [w0.2 1 (by decide), w2.2 1 (by decide)] at this; linarith)
    have e2 := two i2 i3 2 (by
      have := e 2; rw [w0.2 2 (by decide), w1.2 2 (by decide)] at this; linarith)
    rw [w0.1] at e0; rw [w1.1] at e1; rw [w2.1] at e2
    nlinarith [cf_ge i0, cf_ge i1, cf_ge i2, cf_le i3, h1' i3, abs_nonneg (cf i3)]
  · -- all four points are facet centres
    have q : ∀ i, |g i 0| = 1 / 3 := by
      intro i
      obtain ⟨a1, -, a3⟩ := single_eq _ _ _ (h i).1
      obtain ⟨b1, -, -⟩ := single_eq _ _ _ (h i).2
      linarith [one i a3]
    have e := hc 0
    rw [Fin.sum_univ_four] at e
    simp only [cf, Matrix.cons_val] at e
    rcases eq_or_eq_neg_of_abs_eq (q 0) with h0 | h0 <;>
    rcases eq_or_eq_neg_of_abs_eq (q 1) with h1 | h1 <;>
    rcases eq_or_eq_neg_of_abs_eq (q 2) with h2 | h2 <;>
    rcases eq_or_eq_neg_of_abs_eq (q 3) with h3 | h3 <;>
    rw [h0, h1, h2, h3] at e <;> norm_num at e
  · -- one point off a plane
    obtain ⟨l, m, -, i1, hs1, ho⟩ := h
    obtain ⟨u1, u2⟩ := single_sgn i1 l m hs1
    set ε : ℝ := ((T (r i1) l * T (r i1) m : ℤ) : ℝ) with hε
    have e : ∑ i, cf i * (g i l + ε * g i m) = 0 := by
      have e1 := hc l
      have e2 := hc m
      calc ∑ i, cf i * (g i l + ε * g i m)
          = ∑ i, cf i * g i l + ε * ∑ i, cf i * g i m := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun i _ => by ring)
        _ = 0 := by rw [e1, e2]; ring
    rw [Finset.sum_eq_single i1 (fun i _ hi => by
      rcases ho i hi with ⟨z1, z2⟩ | ⟨s1, s2⟩
      · rw [zer _ _ z1, zer _ _ z2]; ring
      · have v := (single_sgn i l m s1).1
        rw [s2] at v; push_cast at v hε
        rw [v, hε]
        have u3 : ((T (r i1) l : ℝ) * T (r i1) m) * ((T (r i1) l : ℝ) * T (r i1) m) = 1 := by
          rw [hε] at u2; exact u2
        linear_combination (-(cf i * g i l)) * u3)
      (fun h => absurd (Finset.mem_univ _) h)] at e
    have e3 := (mul_eq_zero.1 e).resolve_left (cf_ne i1)
    have e4 : g i1 l = 0 := by rw [u1] at e3; linear_combination e3 / 2 - g i1 l / 2 * u2
    exact absurd e4 (abs_pos.1 (single_eq _ _ _ hs1).2.1)
  · -- vertex and two edge midpoints
    obtain ⟨k, l, m, hlm, hkl, hkm, i0, v0, i1, n1, z1, s1, i2, n2, n3, z2, s2, hT⟩ := h
    obtain ⟨i3, m0, m1, m2⟩ := fourth i0 i1 i2
    have w0 := vert _ _ v0
    have klm : ∀ f : Fin 3 → ℝ, f 0 + f 1 + f 2 = f k + f l + f m := by
      intro f
      fin_cases k <;> fin_cases l <;> fin_cases m <;> simp at hlm hkl hkm ⊢ <;> ring
    have half : ∀ i, Zer r i k → Single r i l m → |g i l| = 1 / 2 := by
      intro i hz hs
      obtain ⟨a1, -, a3⟩ := single_eq _ _ _ hs
      have := one i a3
      rw [klm (fun q => |g i q|)] at this
      simp only [zer _ _ hz, abs_zero] at this
      linarith
    have e : ∀ k, cf i0 * g i0 k + cf i1 * g i1 k + cf i2 * g i2 k + cf i3 * g i3 k = 0 := by
      intro k; rw [← hc k]; exact (sum4 (fun i => cf i * g i k) i0 i1 i2 i3 n1 n2 n3 m0 m1 m2).symm
    have ek := two i0 i3 k (by
      have := e k; rw [zer _ _ z1, zer _ _ z2] at this; linarith)
    rw [w0.1, mul_one] at ek
    have el := e l
    have em := e m
    rw [w0.2 l hkl.symm] at el
    rw [w0.2 m hkm.symm] at em
    obtain ⟨u1, u1'⟩ := single_sgn _ _ _ s1
    obtain ⟨u2, -⟩ := single_sgn _ _ _ s2
    rw [hT] at u1 u1'
    push_cast at u1 u1' u2
    set δ : ℝ := (T (r i2) l : ℝ) * T (r i2) m with hδ
    have hδ1 : δ = 1 ∨ δ = -1 := by
      have : (δ - 1) * (δ + 1) = 0 := by linear_combination u1'
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    have hδa : ∀ z, |δ * z| = |z| := by
      intro z; rw [abs_mul]; rcases hδ1 with h | h <;> rw [h] <;> simp
    rw [u1, u2] at em
    have H := h1' i3
    rw [klm (fun q => |g i3 q|)] at H
    have hb1 : |cf i1| ≤ |cf i3| * (|g i3 l| + |g i3 m|) := by
      have t : cf i1 * g i1 l * 2 = - (cf i3 * g i3 l) + δ * (cf i3 * g i3 m) := by
        rcases hδ1 with h | h <;> rw [h] at em ⊢ <;> linarith
      have t2 : |cf i1 * g i1 l * 2| ≤ |cf i3| * |g i3 l| + |cf i3| * |g i3 m| := by
        rw [t]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, hδa, abs_mul, abs_mul]
      rw [abs_mul, abs_mul, half i1 z1 s1] at t2
      norm_num at t2; linarith
    have hb2 : |cf i2| ≤ |cf i3| * (|g i3 l| + |g i3 m|) := by
      have t : cf i2 * g i2 l * 2 = - (cf i3 * g i3 l) - δ * (cf i3 * g i3 m) := by
        rcases hδ1 with h | h <;> rw [h] at em ⊢ <;> linarith
      have t2 : |cf i2 * g i2 l * 2| ≤ |cf i3| * |g i3 l| + |cf i3| * |g i3 m| := by
        rw [t]
        refine (abs_sub _ _).trans ?_
        rw [abs_neg, hδa, abs_mul, abs_mul]
      rw [abs_mul, abs_mul, half i2 z2 s2] at t2
      norm_num at t2; linarith
    have hmax : (2 : ℝ) ≤ |cf i3| * (|g i3 l| + |g i3 m|) := by
      by_cases h : i1 = 3
      · have : i2 ≠ 3 := fun h' => n3 (h'.trans h.symm)
        have c := cf_abs i2; rw [ite_eq_right this] at c; linarith
      · have c := cf_abs i1; rw [ite_eq_right h] at c; linarith
    nlinarith [cf_ge i0, cf_le i3, abs_nonneg (cf i3)]
  · -- 4-cycle of edge points
    obtain ⟨k, l, hkl, i1, z1, i2, n2, z2, i3, n31, n32, z3, i4, n41, n42, n43, z4, d1, d2, d3⟩ := h
    have q1 := dbl_eq _ _ _ _ n31 d1
    have q2 := dbl_eq _ _ _ _ n32 d2
    have q3 := dbl_eq _ _ _ _ n41 d3
    have E1 : |g i1 l| = |g i2 l| := by
      have : 1 / |g i1 l| = 1 / |g i2 l| := by linarith [q1.2.2, q2.2.2]
      exact inv_injective (by simpa [one_div] using this)
    have E2 : |g i3 k| = |g i4 k| := by
      have : 1 / |g i3 k| = 1 / |g i4 k| := by linarith [q1.2.2, q3.2.2]
      exact inv_injective (by simpa [one_div] using this)
    have e : ∀ k, cf i1 * g i1 k + cf i2 * g i2 k + cf i3 * g i3 k + cf i4 * g i4 k = 0 := by
      intro k; rw [← hc k]
      exact (sum4 (fun i => cf i * g i k) i1 i2 i3 i4 n2 n31 n32 n41 n42 n43).symm
    have A1 := two i1 i2 l (by
      have := e l; rw [zer _ _ z3, zer _ _ z4] at this; linarith)
    have A2 := two i3 i4 k (by
      have := e k; rw [zer _ _ z1, zer _ _ z2] at this; linarith)
    rw [E1] at A1; rw [E2] at A2
    have B1 := mul_right_cancel₀ q2.1.ne' A1
    have B2 := mul_right_cancel₀ q3.2.1.ne' A2
    have hd : ∀ i1 i2 i3 i4 : Fin 4, i2 ≠ i1 → i3 ≠ i1 → i3 ≠ i2 → i4 ≠ i1 → i4 ≠ i2 → i4 ≠ i3 →
      (i1 = 3 ∧ i2 ≠ 3) ∨ (i1 ≠ 3 ∧ i2 = 3) ∨ (i3 = 3 ∧ i4 ≠ 3) ∨ (i3 ≠ 3 ∧ i4 = 3) := by decide
    rw [cf_abs, cf_abs] at B1 B2
    rcases hd i1 i2 i3 i4 n2 n31 n32 n41 n42 n43 with h | h | h | h
    · rw [ite_eq_left h.1, ite_eq_right h.2] at B1; norm_num at B1
    · rw [ite_eq_right h.1, ite_eq_left h.2] at B1; norm_num at B1
    · rw [ite_eq_left h.1, ite_eq_right h.2] at B2; norm_num at B2
    · rw [ite_eq_right h.1, ite_eq_left h.2] at B2; norm_num at B2
  · -- triangle of edge points
    obtain ⟨i1, z1, i2, n2, z2, i3, n31, n32, z3, d1, d2, d3⟩ := h
    obtain ⟨a1, a2, a3⟩ := dbl_eq _ _ _ _ n2 d1
    obtain ⟨b1, b2, b3⟩ := dbl_eq _ _ _ _ n31 d2
    obtain ⟨c1, c2, c3⟩ := dbl_eq _ _ _ _ n32 d3
    have o1 := one i1 z1.1
    have o2 := one i2 z2.1
    have o3 := one i3 z3.1
    rw [zer _ _ z1, abs_zero] at o1
    rw [zer _ _ z2, abs_zero] at o2
    rw [zer _ _ z3, abs_zero] at o3
    have t1 := harm4 a1 b1 (by linarith)
    have t2 := harm4 a2 c1 (by linarith)
    have t3 := harm4 b2 c2 (by linarith)
    linarith

/-! ### From a simplex sandwich to the core -/

/-- The points `e₁, e₂, e₃, (2,2,2)`. -/
def G0 : Fin 4 → Fin 3 → ℝ := ![![1,0,0], ![0,1,0], ![0,0,1], ![2,2,2]]

/-- Finite data expressing `M ⊆ T ⊆ λ M` for the simplex with vertices `λ ∑ m, a j m • G0 m`. -/
def Data (lam : ℝ) (p q a : Fin 4 → Fin 4 → ℝ) : Prop :=
  (∀ i j, 0 ≤ p i j) ∧ (∀ i j, 0 ≤ q i j) ∧ (∀ i, ∑ j, p i j = 1) ∧ (∀ i, ∑ j, q i j = 1) ∧
  (∀ j, ∑ m, |a j m| ≤ 1) ∧
  (∀ i k, ∑ j, p i j * (lam * ∑ m, a j m * G0 m k) = G0 i k) ∧
  (∀ i k, ∑ j, q i j * (lam * ∑ m, a j m * G0 m k) = - G0 i k)

theorem data_false (lam : ℝ) (p q a : Fin 4 → Fin 4 → ℝ) (h0 : 0 ≤ lam) (h3 : lam ≤ 3)
    (h : Data lam p q a) : False := by
  obtain ⟨hp, hq, sp, sq, ha, ep, eq⟩ := h
  set v : Fin 4 → Fin 3 → ℝ := fun j k => lam * ∑ m, a j m * G0 m k with hv
  have ep' : ∀ i k, ∑ j, p i j * v j k = G0 i k := ep
  have eq' : ∀ i k, ∑ j, q i j * v j k = - G0 i k := eq
  let V : Matrix (Fin 4) (Fin 4) ℝ := fun j => Fin.cons 1 (v j)
  let L : Matrix (Fin 4) (Fin 4) ℝ := Fin.cons (fun j => (p 0 j + q 0 j) / 2)
    (fun i : Fin 3 => fun j => (p i.castSucc j - q i.castSucc j) / 2)
  have hLV : L * V = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp only [L, V, Fin.cons_zero, mul_one, ← Finset.sum_div, Finset.sum_add_distrib, sp, sq]
      norm_num
    · simp only [L, V, Fin.cons_zero, Fin.cons_succ]
      calc ∑ x, (p 0 x + q 0 x) / 2 * v x j
          = (∑ x, p 0 x * v x j + ∑ x, q 0 x * v x j) / 2 := by
            rw [← Finset.sum_add_distrib, Finset.sum_div]
            exact Finset.sum_congr rfl (fun x _ => by ring)
        _ = _ := by rw [ep', eq', Matrix.one_apply_ne (Fin.succ_ne_zero j).symm]; ring
    · simp only [L, V, Fin.cons_zero, Fin.cons_succ, mul_one, ← Finset.sum_div,
        Finset.sum_sub_distrib, sp, sq]
      rw [Matrix.one_apply_ne (Fin.succ_ne_zero i)]; ring
    · simp only [L, V, Fin.cons_succ]
      calc ∑ x, (p i.castSucc x - q i.castSucc x) / 2 * v x j
          = (∑ x, p i.castSucc x * v x j - ∑ x, q i.castSucc x * v x j) / 2 := by
            rw [← Finset.sum_sub_distrib, Finset.sum_div]
            exact Finset.sum_congr rfl (fun x _ => by ring)
        _ = G0 i.castSucc j := by rw [ep', eq']; ring
        _ = _ := by
            fin_cases i <;> fin_cases j <;> simp [G0, Fin.ext_iff]
  have hVL : V * L = 1 := mul_eq_one_comm.1 hLV
  set c : Fin 4 → ℝ := L 0 with hcdef
  set y : Fin 3 → Fin 4 → ℝ := fun k => L k.succ with hy
  have hvl : ∀ j j', c j' + ∑ k, v j k * y k j' = if j = j' then 1 else 0 := by
    intro j j'
    have := congrFun (congrFun hVL j) j'
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at this
    simp only [V, Fin.cons_zero, Fin.cons_succ, one_mul] at this
    rw [Matrix.one_apply] at this
    exact this
  set Y : Fin 4 → Fin 4 → ℝ := fun i j => ∑ k, G0 i k * y k j with hY
  have gen : ∀ (w : Fin 4 → ℝ) (x : Fin 3 → ℝ), ∑ j, w j = 1 → (∀ k, ∑ j, w j * v j k = x k) →
      ∀ j', w j' = c j' + ∑ k, x k * y k j' := by
    intro w x hw hx j'
    calc w j' = ∑ j, w j * (if j = j' then 1 else 0) := by simp
      _ = ∑ j, w j * (c j' + ∑ k, v j k * y k j') := by simp only [hvl]
      _ = (∑ j, w j) * c j' + ∑ k, (∑ j, w j * v j k) * y k j' := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => by ring))
      _ = _ := by rw [hw]; simp only [hx, one_mul]
  have pY : ∀ i j, p i j = c j + Y i j := fun i j => gen (p i) (G0 i) (sp i) (ep' i) j
  have qY : ∀ i j, q i j = c j - Y i j := by
    intro i j
    have := gen (q i) (fun k => - G0 i k) (sq i) (eq' i) j
    rw [this, hY]; simp [Finset.sum_neg_distrib, sub_eq_add_neg]
  have absY : ∀ i j, |Y i j| ≤ c j := by
    intro i j
    rw [abs_le]
    have h1 := hp i j; have h2 := hq i j
    rw [pY] at h1; rw [qY] at h2
    constructor <;> linarith
  have c0 : ∀ j, 0 ≤ c j := fun j => (abs_nonneg _).trans (absY 0 j)
  have sc : ∑ j, c j = 1 := by
    have h1 := sp 0; have h2 := sq 0
    simp only [pY, qY, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1 h2
    linarith
  have sY : ∀ i, ∑ j, Y i j = 0 := by
    intro i
    have h1 := sp i
    simp only [pY, Finset.sum_add_distrib] at h1
    linarith
  have vY : ∀ j j', ∑ k, v j k * y k j' = lam * ∑ m, a j m * Y m j' := by
    intro j j'
    simp only [hv, hY, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => by ring))
  have cq : ∀ j, 1 / 4 ≤ c j := by
    intro j
    have h1 := hvl j j
    rw [vY, ite_eq_left rfl] at h1
    have h2 : ∑ m, a j m * Y m j ≤ c j := by
      calc ∑ m, a j m * Y m j ≤ ∑ m, |a j m| * c j := by
            refine Finset.sum_le_sum (fun m _ => ?_)
            calc a j m * Y m j ≤ |a j m * Y m j| := le_abs_self _
              _ = |a j m| * |Y m j| := abs_mul _ _
              _ ≤ _ := mul_le_mul_of_nonneg_left (absY m j) (abs_nonneg _)
        _ = (∑ m, |a j m|) * c j := by rw [Finset.sum_mul]
        _ ≤ 1 * c j := mul_le_mul_of_nonneg_right (ha j) (c0 j)
        _ = c j := one_mul _
    nlinarith [mul_le_mul_of_nonneg_left h2 h0, mul_le_mul_of_nonneg_right h3 (c0 j)]
  have ceq : ∀ j, c j = 1 / 4 := by
    rw [Fin.sum_univ_four] at sc
    have := cq 0; have := cq 1; have := cq 2; have := cq 3
    intro j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  have off : ∀ j j', lam * ∑ m, a j m * Y m j' = (if j = j' then 1 else 0) - 1 / 4 := by
    intro j j'; rw [← vY, ← hvl j j', ceq]; ring
  refine core (fun i k => ∑ j, Y i j * sg j k) (fun j m => lam / 3 * a j m) ?_ ?_ ?_ ?_
  · intro i
    have s := sY i
    have A : ∀ j, |Y i j| ≤ 1 / 4 := fun j => by rw [← ceq j]; exact absY i j
    have A0 := abs_le.1 (A 0); have A1 := abs_le.1 (A 1)
    have A2 := abs_le.1 (A 2); have A3 := abs_le.1 (A 3)
    rw [Fin.sum_univ_four] at s
    simp only [Fin.sum_univ_three, Fin.sum_univ_four, sg, Matrix.cons_val]
    push_cast
    rcases abs_cases (Y i 0 * 1 + Y i 1 * 1 + Y i 2 * -1 + Y i 3 * -1) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
    rcases abs_cases (Y i 0 * 1 + Y i 1 * -1 + Y i 2 * 1 + Y i 3 * -1) with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
    rcases abs_cases (Y i 0 * 1 + Y i 1 * -1 + Y i 2 * -1 + Y i 3 * 1) with ⟨h3, -⟩ | ⟨h3, -⟩ <;>
    rw [h1, h2, h3] <;> linarith [A0.1, A0.2, A1.1, A1.2, A2.1, A2.2, A3.1, A3.2]
  · intro j
    calc ∑ m, |lam / 3 * a j m| = lam / 3 * ∑ m, |a j m| := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun m _ => by rw [abs_mul, abs_of_nonneg (by positivity)])
      _ ≤ lam / 3 * 1 := mul_le_mul_of_nonneg_left (ha j) (by positivity)
      _ ≤ 1 := by linarith
  · intro j k
    calc ∑ m, lam / 3 * a j m * ∑ j', Y m j' * (sg j' k : ℝ)
        = ∑ j', (lam * ∑ m, a j m * Y m j') * sg j' k / 3 := by
          simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => by ring))
      _ = _ := by
          simp_rw [off]
          rw [Fin.sum_univ_four]
          fin_cases j <;> fin_cases k <;> simp [sg] <;> norm_num
  · intro k
    have : ∀ j, 2 * Y 0 j + 2 * Y 1 j + 2 * Y 2 j - Y 3 j = 0 := by
      intro j
      simp only [hY, Fin.sum_univ_three, G0, Matrix.cons_val]
      ring
    simp only [Fin.sum_univ_four, cf, Matrix.cons_val]
    linear_combination (sg 0 k : ℝ) * this 0 + (sg 1 k : ℝ) * this 1 + (sg 2 k : ℝ) * this 2 +
      (sg 3 k : ℝ) * this 3

/-- By compactness, the ratios that occur cannot approach `3`. -/
theorem data_gap : ∃ ε : ℝ, 0 < ε ∧ ∀ lam p q a, 0 ≤ lam → Data lam p q a → 3 + ε ≤ lam := by
  by_contra hcon
  push Not at hcon
  let S : Set (ℝ × (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)) :=
    {x | x.1 ∈ Set.Icc (0 : ℝ) 4 ∧ Data x.1 x.2.1 x.2.2.1 x.2.2.2}
  have hcl : IsClosed S := by
    apply IsClosed.and
    · exact isClosed_Icc.preimage continuous_fst
    · unfold Data
      refine IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_ (IsClosed.and ?_
        (IsClosed.and ?_ ?_)))))
      all_goals simp only [Set.ofPred_forall]
      · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)
      · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)
      · exact isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)
      · exact isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)
      · exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)
      · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (by fun_prop) (by fun_prop)
      · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (by fun_prop) (by fun_prop)
  let B : Set (Fin 4 → Fin 4 → ℝ) := Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-1) 1
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : S ⊆ Set.Icc (0 : ℝ) 4 ×ˢ (B ×ˢ (B ×ˢ B)) := by
    rintro ⟨l, p, q, a⟩ ⟨hl, hp, hq, sp, sq, ha, -, -⟩
    refine ⟨hl, ?_, ?_, ?_⟩
    · intro i _ j _
      have := Finset.single_le_sum (fun j _ => hp i j) (Finset.mem_univ j)
      exact ⟨by linarith [hp i j], by linarith [sp i]⟩
    · intro i _ j _
      have := Finset.single_le_sum (fun j _ => hq i j) (Finset.mem_univ j)
      exact ⟨by linarith [hq i j], by linarith [sq i]⟩
    · intro i _ j _
      have := Finset.single_le_sum (fun j _ => abs_nonneg (a i j)) (Finset.mem_univ j)
      exact abs_le.1 (this.trans (ha i))
  have hcomp : IsCompact S := (isCompact_Icc.prod (hB.prod (hB.prod hB))).of_isClosed_subset hcl hsub
  obtain ⟨l1, p1, q1, a1, hl1, hd1, hlt1⟩ := hcon 1 one_pos
  have hne : S.Nonempty := ⟨(l1, p1, q1, a1), ⟨hl1, by linarith⟩, hd1⟩
  obtain ⟨x, hx, hmin⟩ := hcomp.exists_isMinOn hne continuous_fst.continuousOn
  have hx3 : x.1 ≤ 3 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨l, p, q, a, hl, hd, hlt⟩ := hcon (min ε 1) (lt_min hε one_pos)
    have hm : (l, p, q, a) ∈ S := ⟨⟨hl, by linarith [min_le_right ε 1]⟩, hd⟩
    have : x.1 ≤ l := hmin hm
    linarith [min_le_left ε 1]
  exact data_false _ _ _ _ hx.1.1 hx3 hx.2

/-! ### The statement -/

/-! ### The counterexample -/

/-- `M = conv(± e₁, ± e₂, ± e₃, ± (2,2,2))`. -/
def M0 : Set (E 3) := {x | ∃ a : Fin 4 → ℝ, ∑ i, |a i| ≤ 1 ∧ ∀ k, x k = ∑ i, a i * G0 i k}

/-- The simplex with vertices `0, e₁, e₂, e₃`. -/
def T0 : Set (E 3) := {x | (∀ k, 0 ≤ x k) ∧ ∑ k, x k ≤ 1}

lemma body_T0 : IsBody T0 := by
  have hT : T0 = (⋂ k, {x : E 3 | 0 ≤ x k}) ∩ {x : E 3 | ∑ k, x k ≤ 1} := by
    ext x; simp [T0]
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨hx, sx⟩ y ⟨hy, sy⟩ s t hs ht hst
    refine ⟨fun k => ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hs (hx k)) (mul_nonneg ht (hy k))
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left sx hs, mul_le_mul_of_nonneg_left sy ht]
  · have hcl : IsClosed T0 := by
      rw [hT]
      exact (isClosed_iInter fun k => isClosed_le (by fun_prop) (by fun_prop)).inter
        (isClosed_le (by fun_prop) (by fun_prop))
    refine Metric.isCompact_of_isClosed_isBounded hcl ?_
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨2, fun x hx => ?_⟩
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    obtain ⟨h1, h2⟩ := hx
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    rw [Fin.sum_univ_three] at h2 ⊢
    simp only [Real.norm_eq_abs, sq_abs]
    have a0 := h1 0; have a1 := h1 1; have a2 := h1 2
    nlinarith [mul_nonneg a0 a1, mul_nonneg a0 a2, mul_nonneg a1 a2]
  · have ho : IsOpen ((⋂ k, {x : E 3 | 0 < x k}) ∩ {x : E 3 | ∑ k, x k < 1}) :=
      (isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) (by fun_prop)).inter
        (isOpen_lt (by fun_prop) (by fun_prop))
    refine ⟨WithLp.toLp 2 (fun _ => 1 / 4), mem_interior.2 ⟨_, ?_, ho, ?_⟩⟩
    · rintro x ⟨h1, h2⟩
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at h1 h2
      exact ⟨fun k => (h1 k).le, h2.le⟩
    · simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      norm_num

lemma body_M0 : IsBody M0 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨a, ha, hx⟩ y ⟨b, hb, hy⟩ s t hs ht hst
    refine ⟨fun i => s * a i + t * b i, ?_, fun k => ?_⟩
    · calc ∑ i, |s * a i + t * b i| ≤ ∑ i, (s * |a i| + t * |b i|) := by
            refine Finset.sum_le_sum (fun i _ => (abs_add_le _ _).trans ?_)
            rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
        _ = s * ∑ i, |a i| + t * ∑ i, |b i| := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left ha hs, mul_le_mul_of_nonneg_left hb ht]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx, hy, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
  · let A : Set (Fin 4 → ℝ) := {a | ∑ i, |a i| ≤ 1}
    have hA : IsCompact A := by
      refine (isCompact_univ_pi (fun _ : Fin 4 => isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset
        (isClosed_le (by fun_prop) (by fun_prop)) (fun a ha i _ => ?_)
      have := Finset.single_le_sum (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i)
      exact abs_le.1 (this.trans ha)
    have hM : M0 = (fun a : Fin 4 → ℝ => (WithLp.toLp 2 (fun k => ∑ i, a i * G0 i k) : E 3)) '' A := by
      ext x
      constructor
      · rintro ⟨a, ha, hx⟩
        exact ⟨a, ha, by ext k; exact (hx k).symm⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, ha, fun k => rfl⟩
    rw [hM]
    exact hA.image (by fun_prop)
  · have ho : IsOpen {x : E 3 | ∑ k, |x k| < 1} := isOpen_lt (by fun_prop) (by fun_prop)
    refine ⟨0, mem_interior.2 ⟨_, fun x hx => ?_, ho, by simp⟩⟩
    refine ⟨![x 0, x 1, x 2, 0], ?_, fun k => ?_⟩
    · have hx' : ∑ k, |x k| < 1 := hx
      rw [Fin.sum_univ_three] at hx'
      simp [Fin.sum_univ_four]; linarith
    · fin_cases k <;> simp [Fin.sum_univ_four, G0]

lemma neg_M0 {x : E 3} (h : x ∈ M0) : -x ∈ M0 := by
  obtain ⟨a, ha, hx⟩ := h
  exact ⟨fun i => - a i, by simpa using ha, fun k => by simp [hx]⟩

lemma center_zero {z : E 3} (h : IsCenter z M0) : z = 0 := by
  have h0 : (0 : E 3) ∈ M0 := ⟨0, by simp, by simp⟩
  have hs : ∀ n : ℕ, (n : ℝ) • ((2 : ℝ) • z) ∈ M0 := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have := h _ (neg_M0 ih)
      convert this using 1
      push_cast; module
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 body_M0.2.1.isBounded
  by_contra hz
  have hp : 0 < ‖(2 : ℝ) • z‖ := norm_pos_iff.2 (smul_ne_zero two_ne_zero hz)
  obtain ⟨n, hn⟩ := exists_nat_gt (R / ‖(2 : ℝ) • z‖)
  have := hR (hs n)
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_natCast] at this
  rw [div_lt_iff₀ hp] at hn
  linarith

lemma G0_mem (i : Fin 4) : (WithLp.toLp 2 (G0 i) : E 3) ∈ M0 := by
  refine ⟨fun j => if j = i then 1 else 0, ?_, fun k => by simp⟩
  have : ∀ j, |(if j = i then (1 : ℝ) else 0)| = if j = i then 1 else 0 := by
    intro j; split_ifs <;> simp
  simp [this]

/-- Standard basis vector. -/
noncomputable def bas (k : Fin 3) : E 3 := WithLp.toLp 2 (fun l => if l = k then 1 else 0)

lemma bas_apply (k l : Fin 3) : bas k l = if l = k then 1 else 0 := rfl

/-- Vertices of `T0`. -/
noncomputable def ver : Fin 4 → E 3 := Fin.cons 0 bas

lemma ver_zero : ver 0 = 0 := rfl

lemma ver_succ (k : Fin 3) : ver k.succ = bas k := rfl

lemma ver_mem (j : Fin 4) : ver j ∈ T0 := by
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [ver_zero]; exact ⟨fun k => by simp, by simp⟩
  · rw [ver_succ]
    refine ⟨fun l => ?_, ?_⟩
    · rw [bas_apply]; split_ifs <;> norm_num
    · simp [bas_apply]

lemma affine_ver (f : E 3 →ᵃ[ℝ] E 3) (x : E 3) (k : Fin 3) :
    f x k = ∑ j, (Fin.cons (1 - ∑ l, x l) (fun l => x l) : Fin 4 → ℝ) j * f (ver j) k := by
  have hf : ∀ y : E 3, f y = f.linear y + f 0 := by
    intro y; simpa using f.map_vadd 0 y
  have hx : x = ∑ l, x l • bas l := by
    ext m; simp [bas_apply]
  have h1 : f x k = ∑ l, x l * f.linear (bas l) k + f 0 k := by
    rw [hf x]
    conv_lhs => rw [hx]
    simp [map_sum]
  rw [h1]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, ver_zero, ver_succ]
  have h2 : ∑ l, x l * f (bas l) k = ∑ l, x l * f.linear (bas l) k + (∑ l, x l) * f 0 k := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hf (bas l)]; simp only [PiLp.add_apply]; ring
  rw [h2]; ring

lemma data_of_admissible {lam : ℝ} (h : Admissible T0 M0 lam) : ∃ p q a, Data lam p q a := by
  obtain ⟨-, f, z, hz, h1, h2⟩ := h
  obtain rfl := center_zero hz
  have hv : ∀ j, ∃ a : Fin 4 → ℝ, ∑ m, |a m| ≤ 1 ∧ ∀ k, f (ver j) k = lam * ∑ m, a m * G0 m k := by
    intro j
    obtain ⟨m, ⟨a, ha, hm⟩, e⟩ := h2 ⟨ver j, ver_mem j, rfl⟩
    refine ⟨a, ha, fun k => ?_⟩
    rw [← hm k, ← e]
    simp [AffineMap.homothety_apply]
  choose a ha hva using hv
  have hw : ∀ y ∈ M0, ∃ w : Fin 4 → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
      ∀ k, ∑ j, w j * (lam * ∑ m, a j m * G0 m k) = y k := by
    intro y hy
    obtain ⟨x, ⟨x1, x2⟩, rfl⟩ := h1 hy
    refine ⟨Fin.cons (1 - ∑ l, x l) (fun l => x l), fun j => ?_, ?_, fun k => ?_⟩
    · refine Fin.cases ?_ (fun l => ?_) j
      · simpa using x2
      · simpa using x1 l
    · rw [Fin.sum_univ_succ]; simp
    · have := affine_ver (f : E 3 →ᵃ[ℝ] E 3) x k
      simp only [AffineEquiv.coe_toAffineMap] at this
      rw [this]
      exact Finset.sum_congr rfl (fun j _ => by rw [hva])
  choose p p1 p2 p3 using fun i => hw _ (G0_mem i)
  choose q q1 q2 q3 using fun i => hw _ (neg_M0 (G0_mem i))
  exact ⟨p, q, a, p1, q1, p2, q2, ha, p3, fun i k => by rw [q3]; rfl⟩

/-- Lassak's conjecture is false: `ξ_M > 3` for `M = conv(± e₁, ± e₂, ± e₃, ± (2,2,2))`. -/
theorem solution : ¬ statement := by
  intro hS
  have h3 := hS M0 body_M0 ⟨0, fun x hx => by simpa using neg_M0 hx⟩
  obtain ⟨ε, hε, hgap⟩ := data_gap
  have h1 : ENNReal.ofReal (3 + ε) ≤ ctrDist T0 M0 := by
    refine le_sInf ?_
    rintro d ⟨lam, hl, rfl⟩
    obtain ⟨p, q, a, hd⟩ := data_of_admissible hl
    exact ENNReal.ofReal_le_ofReal (hgap lam p q a hl.1.le hd)
  have h2 : ctrDist T0 M0 ≤ capability M0 := le_sSup ⟨T0, body_T0, rfl⟩
  have h4 := h1.trans h2
  rw [h3, show (3 : ENNReal) = ENNReal.ofReal 3 by norm_num,
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h4
  linarith

end Problems.A2611_21947_15
