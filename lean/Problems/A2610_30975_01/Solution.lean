import Problems.A2610_30975_01.Statement

namespace Problems.A2610_30975_01

/-- Type of a value: `M` right-to-left maximum, `D` other descent top, `U` the rest. -/
inductive Ty | M | D | U
deriving DecidableEq

abbrev Fn := List ℕ → ℤ

def opM (φ : Fn) : Fn := fun s => if s = [] then 0 else φ s + φ s.tail

def dA : Fn → Fn
  | _, [] => 0
  | φ, b :: t => (if b ≠ 0 ∧ t ≠ [] then φ (1 :: t) + φ t else 0) + dA (fun x => φ (0 :: x)) t
termination_by _ s => s.length

def uA (φ : Fn) : Fn := fun s =>
  if s = [] then 0 else φ (1 :: s) + φ s + dA (fun x => φ (0 :: x)) s

def inc (x : List ℕ) : List ℕ := (x.headD 0 + 1) :: x

def dBa : Fn → ℕ → List ℕ → ℤ
  | _, 0, _ => 0
  | _, _ + 1, [] => 0
  | φ, d + 1, a :: t => φ (1 :: a :: t) + φ (0 :: t) + dBa (fun x => φ (inc x)) d t

def dB (φ : Fn) : Fn := fun s => dBa φ (s.headD 0) s.tail

def uB (φ : Fn) : Fn := fun s =>
  if s = [] then 0 else φ (1 :: s) + φ (0 :: s.tail) + dB (fun x => φ (inc x)) s

lemma dA_add (φ ψ : Fn) (s : List ℕ) : dA (fun x => φ x + ψ x) s = dA φ s + dA ψ s := by
  induction s generalizing φ ψ with
  | nil => simp [dA]
  | cons b t ih => simp only [dA]; rw [ih]; split_ifs <;> ring

lemma dBa_add (φ ψ : Fn) (d : ℕ) (s : List ℕ) :
    dBa (fun x => φ x + ψ x) d s = dBa φ d s + dBa ψ d s := by
  induction d generalizing φ ψ s with
  | zero => simp [dBa]
  | succ d ih => cases s with
    | nil => simp [dBa]
    | cons a t => simp only [dBa]; rw [ih]; ring

lemma dB_add (φ ψ : Fn) (s : List ℕ) : dB (fun x => φ x + ψ x) s = dB φ s + dB ψ s :=
  dBa_add _ _ _ _

@[simp] lemma dA_nil (φ : Fn) : dA φ [] = 0 := by simp [dA]

@[simp] lemma dB_nil (φ : Fn) : dB φ [] = 0 := by simp [dB, dBa]

@[simp] lemma uA_nil (φ : Fn) : uA φ [] = 0 := by simp [uA]

@[simp] lemma uB_nil (φ : Fn) : uB φ [] = 0 := by simp [uB]

@[simp] lemma opM_nil (φ : Fn) : opM φ [] = 0 := by simp [opM]

lemma dA_zero (φ : Fn) (s : List ℕ) : dA φ (0 :: s) = dA (fun x => φ (0 :: x)) s := by
  simp [dA]

lemma dA_one (φ : Fn) (s : List ℕ) : dA φ (1 :: s) = uA φ s := by
  by_cases h : s = [] <;> simp [dA, uA, h]

lemma dB_zero (φ : Fn) (s : List ℕ) : dB φ (0 :: s) = 0 := by simp [dB, dBa]

lemma dB_one (φ : Fn) (s : List ℕ) (h : s ≠ []) :
    dB φ (1 :: s) = φ (1 :: s) + φ (0 :: s.tail) := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil h
  simp [dB, dBa]

lemma dB_inc (φ : Fn) (s : List ℕ) : dB φ (inc s) = uB φ s := by
  cases s with
  | nil => simp [dB, inc, dBa]
  | cons a t => simp [dB, inc, dBa, uB]

/-- Relations shared by both systems. -/
structure Rel (d u : Fn → Fn) : Prop where
  r1 : ∀ φ, u (opM φ) = fun s => u φ s + d φ s + opM φ s
  r2 : ∀ φ, u (d (opM φ)) = fun s => u (d φ) s + d (d φ) s + d (opM φ) s + opM φ s
  r3 : ∀ φ, u (d (d φ)) = fun s => d (u (d φ)) s + u (d φ) s - d (u φ) s

lemma uA_opM (φ : Fn) : uA (opM φ) = fun s => uA φ s + dA φ s + opM φ s := by
  funext s
  by_cases h : s = []
  · simp [h]
  · have : (fun x => opM φ (0 :: x)) = fun x => φ (0 :: x) + φ x := by funext x; simp [opM]
    simp only [uA, h, ite_false, this, dA_add]
    simp [opM, h]; ring

lemma uA_dA (φ : Fn) : uA (dA φ) = fun s => uA φ s + dA φ s + dA (dA (fun x => φ (0 :: x))) s := by
  funext s
  by_cases h : s = []
  · simp [h]
  · have : (fun x => dA φ (0 :: x)) = dA (fun x => φ (0 :: x)) := by funext x; rw [dA_zero]
    conv_lhs => simp only [uA, h, ite_false, this, dA_one]
    simp [uA, h]

lemma relA : Rel dA uA where
  r1 := uA_opM
  r2 φ := by
    have h1 : (fun x => opM φ (0 :: x)) = fun x => φ (0 :: x) + φ x := by funext x; simp [opM]
    have h2 : dA (fun x => φ (0 :: x) + φ x) = fun s => dA (fun x => φ (0 :: x)) s + dA φ s := by
      funext s; rw [dA_add]
    rw [uA_dA, uA_dA, uA_opM, h1, h2]
    funext s; rw [dA_add]; ring
  r3 φ := by
    have h1 : (fun x => dA φ (0 :: x)) = dA (fun x => φ (0 :: x)) := by funext x; rw [dA_zero]
    rw [uA_dA (dA φ), h1, uA_dA φ]
    funext s; rw [dA_add, dA_add]; ring

lemma uB_opM (φ : Fn) : uB (opM φ) = fun s => uB φ s + dB φ s + opM φ s := by
  funext s
  by_cases h : s = []
  · simp [h]
  · have : (fun x => opM φ (inc x)) = fun x => φ (inc x) + φ x := by funext x; simp [opM, inc]
    simp only [uB, h, ite_false, this, dB_add]
    simp [opM, h]; ring

lemma uB_dB (φ : Fn) :
    uB (dB φ) = fun s => (if s = [] then 0 else φ (1 :: s) + φ (0 :: s.tail)) + dB (uB φ) s := by
  funext s
  by_cases h : s = []
  · simp [h]
  · have : (fun x => dB φ (inc x)) = uB φ := by funext x; rw [dB_inc]
    simp only [uB, h, ite_false, this, dB_one _ _ h, dB_zero]
    ring

lemma relB : Rel dB uB where
  r1 := uB_opM
  r2 φ := by
    rw [uB_dB, uB_dB, uB_opM]
    funext s; rw [dB_add, dB_add]
    by_cases h : s = [] <;> simp [h, opM]; ring
  r3 φ := by
    rw [uB_dB (dB φ), uB_dB φ]
    funext s
    by_cases h : s = []
    · simp [h]
    · simp only [h, ite_false, dB_one _ _ h, dB_zero]; 
      ring

def φ0 : Fn := fun s => if s = [] then 1 else 0

def ev (d u : Fn → Fn) : List Ty → Fn
  | [] => φ0
  | .M :: w => opM (ev d u w)
  | .D :: w => d (ev d u w)
  | .U :: w => u (ev d u w)

structure Lin (d : Fn → Fn) : Prop where
  add : ∀ φ ψ, d (fun x => φ x + ψ x) = fun s => d φ s + d ψ s

lemma Lin.sub {d} (h : Lin d) (φ ψ : Fn) : d (fun x => φ x - ψ x) = fun s => d φ s - d ψ s := by
  have := h.add (fun x => φ x - ψ x) ψ
  simp only [sub_add_cancel] at this
  funext s; have := congrFun this s; linarith

lemma linA : Lin dA := ⟨fun φ ψ => by funext s; exact dA_add φ ψ s⟩

lemma linB : Lin dB := ⟨fun φ ψ => by funext s; exact dB_add φ ψ s⟩

lemma linuA : Lin uA := ⟨fun φ ψ => by
  funext s; by_cases h : s = [] <;> simp [uA, h]; rw [dA_add]; ring⟩

lemma linuB : Lin uB := ⟨fun φ ψ => by
  funext s; by_cases h : s = [] <;> simp [uB, h]; rw [dB_add]; ring⟩

lemma linM : Lin opM := ⟨fun φ ψ => by
  funext s; by_cases h : s = [] <;> simp [opM, h]; ring⟩

section

variable {d u : Fn → Fn} (hd : Lin d) (hu : Lin u) (hr : Rel d u)
include hd hu hr

lemma ev_r1 (x y : List Ty) : ev d u (x ++ .U :: .M :: y) = fun s =>
    ev d u (x ++ .U :: y) s + ev d u (x ++ .D :: y) s + ev d u (x ++ .M :: y) s := by
  induction x with
  | nil => simp only [List.nil_append, ev]; exact hr.r1 _
  | cons t x ih =>
    cases t <;> simp only [List.cons_append, ev, ih]
    · rw [linM.add, linM.add]
    · rw [hd.add, hd.add]
    · rw [hu.add, hu.add]

lemma ev_r2 (x y : List Ty) : ev d u (x ++ .U :: .D :: .M :: y) = fun s =>
    ev d u (x ++ .U :: .D :: y) s + ev d u (x ++ .D :: .D :: y) s
     + ev d u (x ++ .D :: .M :: y) s + ev d u (x ++ .M :: y) s := by
  induction x with
  | nil => simp only [List.nil_append, ev]; exact hr.r2 _
  | cons t x ih =>
    cases t <;> simp only [List.cons_append, ev, ih]
    · rw [linM.add, linM.add, linM.add]
    · rw [hd.add, hd.add, hd.add]
    · rw [hu.add, hu.add, hu.add]

lemma ev_r3 (x y : List Ty) : ev d u (x ++ .U :: .D :: .D :: y) = fun s =>
    ev d u (x ++ .D :: .U :: .D :: y) s + ev d u (x ++ .U :: .D :: y) s
     - ev d u (x ++ .D :: .U :: y) s := by
  induction x with
  | nil => simp only [List.nil_append, ev]; exact hr.r3 _
  | cons t x ih =>
    cases t <;> simp only [List.cons_append, ev, ih]
    · rw [linM.sub, linM.add]
    · rw [hd.sub, hd.add]
    · rw [hu.sub, hu.add]

end

lemma ev_nil_state {d u : Fn → Fn} (h1 : ∀ φ, d φ [] = 0) (h2 : ∀ φ, u φ [] = 0) (w : List Ty) :
    ev d u w [] = if w = [] then 1 else 0 := by
  cases w with
  | nil => simp [ev, φ0]
  | cons t w => cases t <;> simp [ev, h1, h2]

/-- words without `U` -/
lemma ev_noU (w : List Ty) (hw : Ty.U ∉ w) : ev dA uA w [0] = ev dB uB w [0] := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    simp only [List.mem_cons, not_or] at hw
    cases t
    · simp only [ev, opM]
      simp [ih hw.2, ev_nil_state dA_nil uA_nil, ev_nil_state dB_nil uB_nil]
    · simp [ev, dA, dB, dBa]
    · exact absurd rfl hw.1

lemma uA_φ0 : uA φ0 = fun _ => 0 := by
  have h0 : ∀ s, dA (fun _ => 0) s = 0 := by
    intro s; induction s with
    | nil => simp
    | cons b t ih => simp [dA, ih]
  funext s; by_cases h : s = [] <;> simp [uA, φ0, h, h0]

lemma dA_φ0 : dA φ0 = fun _ => 0 := by
  have h0 : ∀ s, dA (fun _ => 0) s = 0 := by
    intro s; induction s with
    | nil => simp
    | cons b t ih => simp [dA, ih]
  funext s; cases s with
  | nil => simp
  | cons b t => by_cases h : t = [] <;> simp [dA, φ0, h, h0]

lemma dBa_zero (d : ℕ) (s : List ℕ) : dBa (fun _ => 0) d s = 0 := by
  induction d generalizing s with
  | zero => simp [dBa]
  | succ d ih => cases s <;> simp [dBa, ih]

lemma uB_φ0 : uB φ0 = fun _ => 0 := by
  funext s; by_cases h : s = [] <;> simp [uB, φ0, h, dB, inc, dBa_zero]

lemma dB_φ0 : dB φ0 = fun _ => 0 := by
  funext s; simp only [dB]
  cases s.headD 0 with
  | zero => simp [dBa]
  | succ d => cases s.tail <;> simp [dBa, φ0, inc, dBa_zero]

lemma lin_zero {d : Fn → Fn} (h : Lin d) : d (fun _ => 0) = fun _ => 0 := by
  have := h.sub (fun _ => 0) (fun _ => 0)
  simpa using this

lemma ev_last {d u : Fn → Fn} (hd : Lin d) (hu : Lin u) (h1 : d φ0 = fun _ => 0)
    (h2 : u φ0 = fun _ => 0) (x : List Ty) (t : Ty) (ht : t ≠ .M) :
    ev d u (x ++ [t]) = fun _ => 0 := by
  induction x with
  | nil => cases t <;> simp_all [ev]
  | cons a x ih => cases a <;> simp [ev, ih, lin_zero hd, lin_zero hu, lin_zero linM]

lemma split_last_U (w : List Ty) (h : Ty.U ∈ w) : ∃ x z, w = x ++ .U :: z ∧ Ty.U ∉ z := by
  induction w with
  | nil => simp at h
  | cons t w ih =>
    by_cases h' : Ty.U ∈ w
    · obtain ⟨x, z, rfl, hz⟩ := ih h'; exact ⟨t :: x, z, rfl, hz⟩
    · have : t = .U := by simpa [h', eq_comm] using h
      exact ⟨[], w, by simp [this], h'⟩

lemma split_D (z : List Ty) (h : Ty.U ∉ z) :
    (∃ i, z = List.replicate i .D) ∨ ∃ i y, z = List.replicate i .D ++ .M :: y := by
  induction z with
  | nil => exact .inl ⟨0, rfl⟩
  | cons t z ih =>
    simp only [List.mem_cons, not_or] at h
    cases t
    · exact .inr ⟨0, z, rfl⟩
    · rcases ih h.2 with ⟨i, rfl⟩ | ⟨i, y, rfl⟩
      · exact .inl ⟨i + 1, rfl⟩
      · exact .inr ⟨i + 1, y, rfl⟩
    · exact absurd rfl h.1

theorem ev_eq (w : List Ty) : ev dA uA w [0] = ev dB uB w [0] := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n IH =>
  subst hn
  by_cases hU : Ty.U ∈ w
  swap
  · exact ev_noU w hU
  obtain ⟨x, z, rfl, hz⟩ := split_last_U w hU
  rcases split_D z hz with ⟨i, rfl⟩ | ⟨i, y, rfl⟩
  · cases i with
    | zero =>
      simp only [List.replicate_zero]
      rw [ev_last linA linuA dA_φ0 uA_φ0 x .U (by simp), ev_last linB linuB dB_φ0 uB_φ0 x .U (by simp)]
    | succ i =>
      have : x ++ Ty.U :: List.replicate (i+1) Ty.D = (x ++ .U :: List.replicate i .D) ++ [.D] := by
        simp [List.replicate_succ']
      rw [this, ev_last linA linuA dA_φ0 uA_φ0 _ .D (by simp),
        ev_last linB linuB dB_φ0 uB_φ0 _ .D (by simp)]
  · clear hU hz
    -- induct on i two at a time, same length allowed
    have key : ∀ i : ℕ, ∀ x' : List Ty,
        (∀ w' : List Ty, w'.length < (x' ++ .U :: (List.replicate i Ty.D ++ .M :: y)).length →
          ev dA uA w' [0] = ev dB uB w' [0]) →
        ev dA uA (x' ++ .U :: (List.replicate i Ty.D ++ .M :: y)) [0] =
        ev dB uB (x' ++ .U :: (List.replicate i Ty.D ++ .M :: y)) [0] := by
      intro i
      induction i with
      | zero =>
        intro x' H
        simp only [List.replicate_zero, List.nil_append] at H ⊢
        rw [ev_r1 linA linuA relA, ev_r1 linB linuB relB]
        simp only
        rw [H _ (by simp), H _ (by simp), H _ (by simp)]
      | succ i ih =>
        intro x' H
        cases i with
        | zero =>
          simp only [zero_add, List.replicate_one, List.cons_append, List.nil_append] at H ⊢
          rw [ev_r2 linA linuA relA, ev_r2 linB linuB relB]
          simp only
          rw [H _ (by simp), H _ (by simp), H _ (by simp), H _ (by simp)]
        | succ i =>
          have ih' := ih (x' ++ [.D]) (by
            intro w' hw'; exact H w' (by simp at hw' ⊢; omega))
          simp only [List.replicate_succ, List.cons_append, List.append_assoc, List.nil_append]
            at H ih' ⊢
          rw [ev_r3 linA linuA relA, ev_r3 linB linuB relB]
          simp only
          rw [ih', H _ (by simp), H _ (by simp)]
    exact key i x (fun w' h => IH _ h w' rfl)

/-! ### Slots: the combinatorial transfer systems -/

abbrev Tup := List (List ℕ)

def pos (T : Tup) (x : ℕ) : ℕ := T.flatten.idxOf x

def slot (T : Tup) (x : ℕ) : ℕ := T.findIdx (fun L => decide (x ∈ L))

/-- how the picture changes when the least letter `v` is removed -/
structure Geo (F F' : ℕ → Prop) (v i N kx ky : ℕ) (p q p' q' : ℕ → ℕ) : Prop where
  mem : ∀ x, F x ↔ x = v ∨ F' x
  pv : p v = N
  qv : q v = i
  lt : ∀ x, F' x → v < x
  cls : ∀ x, F' x →
    (p x < N ∧ p' x = p x ∧ q x ≤ i ∧ q' x = q x ∧ (q x = i → kx = 1)) ∨
    (p x = p' x + 1 ∧ N ≤ p' x ∧ q x = i ∧ q' x = i + kx ∧ ky = 1) ∨
    (p x = p' x + 1 ∧ N ≤ p' x ∧ i < q x ∧ q' x + 1 = q x + kx + ky)
  occ : ∀ m, m < i → ∃ d, F' d ∧ q d = m
  occX : kx = 1 → ∃ y, F' y ∧ q y = i ∧ p y + 1 = N
  kx1 : kx ≤ 1
  ky1 : ky ≤ 1

/-- avoiding `4132` (the reverse of `2314`) with slot data `s` -/
def QA (s : List ℕ) (F : ℕ → Prop) (p q : ℕ → ℕ) : Prop :=
  (∀ d a c b, F d → F a → F c → F b → p d < p a → p a < p c → p c < p b →
    a < b → b < c → c < d → False) ∧
  (∀ d c b, F d → F c → F b → q d < q c → p c < p b → b < c → c < d → False) ∧
  (∀ d c, F d → F c → q d < q c → c < d → s.getD (q c - 1) 0 ≠ 0)

/-- avoiding `4213` (the reverse of `3124`) with slot data `s` -/
def QB (s : List ℕ) (F : ℕ → Prop) (p q : ℕ → ℕ) : Prop :=
  (∀ d b a c, F d → F b → F a → F c → p d < p b → p b < p a → p a < p c →
    a < b → b < c → c < d → False) ∧
  (∀ d b c, F d → F b → F c → p d < p b → q b < q c → b < c → c < d → False) ∧
  (∀ d c, F d → F c → q d < q c → c < d → q c ≤ s.getD (q d) 0 + q d)

def alA (s : List ℕ) (i : ℕ) : Prop := i = 0 ∨ s.getD (i - 1) 0 ≠ 0

def alB (s : List ℕ) (i : ℕ) : Prop := ∀ m, m < i → i ≤ s.getD m 0 + m

lemma stepA_abs {F F' v i N kx ky p q p' q'} (g : Geo F F' v i N kx ky p q p' q')
    (s s' : List ℕ)
    (hs : ∀ j, s'.getD j 0 = if j + (1 - kx) < i then 0 else if ky = 1 ∧ j + (1 - kx) = i then 1
      else s.getD (j + (1 - kx) - ky) 0) :
    QA s F p q ↔ alA s i ∧ QA s' F' p' q' := by
  obtain ⟨mem, pv, qv, lt, cls, occ, occX, kx1, ky1⟩ := g
  have memv : F v := (mem v).2 (.inl rfl)
  have sub : ∀ x, F' x → F x := fun x h => (mem x).2 (.inr h)
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hal : alA s i := by
      by_cases hi : i = 0
      · exact .inl hi
      · obtain ⟨d, hd, hq⟩ := occ 0 (by omega)
        have := h3 d v (sub d hd) memv (by omega) (lt d hd)
        rw [qv] at this; exact .inr this
    refine ⟨hal, ?_, ?_, ?_⟩
    · intro d a c b hd ha hc hb e1 e2 e3 l1 l2 l3
      have := cls d hd; have := cls a ha; have := cls c hc; have := cls b hb
      exact h1 d a c b (sub _ hd) (sub _ ha) (sub _ hc) (sub _ hb) (by omega) (by omega) (by omega)
        l1 l2 l3
    · intro d c b hd hc hb e1 e2 l1 l2
      have := cls d hd; have := cls c hc; have := cls b hb
      by_cases h : q d < q c
      · exact h2 d c b (sub _ hd) (sub _ hc) (sub _ hb) h (by omega) l1 l2
      · exact h1 d v c b (sub _ hd) memv (sub _ hc) (sub _ hb) (by omega) (by omega) (by omega)
          (lt b hb) l1 l2
    · intro d c hd hc e1 l1
      have cd := cls d hd; have cc := cls c hc
      have hvc := lt c hc
      rw [hs]
      rcases cc with cc | cc | cc
      · exact (h2 d c v (sub _ hd) (sub _ hc) memv (by omega) (by omega) hvc l1).elim
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
      · have := h3 d c (sub _ hd) (sub _ hc) (by omega) l1
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        have e : q' c - 1 + (1 - kx) - ky = q c - 1 := by omega
        rw [e]; exact this
  · rintro ⟨hal, h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro d a c b hd ha hc hb e1 e2 e3 l1 l2 l3
      rcases (mem d).1 hd with rfl | hd
      · rcases (mem a).1 ha with rfl | ha
        · omega
        · have := lt a ha; omega
      rcases (mem c).1 hc with rfl | hc
      · rcases (mem a).1 ha with rfl | ha
        · omega
        · have := lt a ha; omega
      rcases (mem b).1 hb with rfl | hb
      · rcases (mem a).1 ha with rfl | ha
        · omega
        · have := lt a ha; omega
      have cd := cls d hd; have cc := cls c hc; have cb := cls b hb
      rcases (mem a).1 ha with rfl | ha
      · exact h2 d c b hd hc hb (by omega) (by omega) l2 l3
      · have ca := cls a ha
        exact h1 d a c b hd ha hc hb (by omega) (by omega) (by omega) l1 l2 l3
    · intro d c b hd hc hb e1 e2 l1 l2
      rcases (mem c).1 hc with rfl | hc
      · rcases (mem b).1 hb with rfl | hb
        · omega
        · have := lt b hb; omega
      rcases (mem d).1 hd with rfl | hd
      · have := lt c hc; omega
      have cd := cls d hd; have cc := cls c hc
      rcases (mem b).1 hb with rfl | hb
      · have := h3 d c hd hc (by omega) l2
        rw [hs, ite_eq_left (by omega)] at this; exact this rfl
      · have cb := cls b hb
        exact h2 d c b hd hc hb (by omega) (by omega) l1 l2
    · intro d c hd hc e1 l1
      rcases (mem d).1 hd with rfl | hd
      · rcases (mem c).1 hc with rfl | hc
        · omega
        · have := lt c hc; omega
      have cd := cls d hd
      rcases (mem c).1 hc with rfl | hc
      · rcases hal with hal | hal
        · omega
        · rw [qv]; exact hal
      have cc := cls c hc
      have h := h3 d c hd hc (by omega) l1
      rw [hs] at h
      rcases cc with cc | cc | cc
      · rw [ite_eq_left (by omega)] at h; exact absurd rfl h
      · rcases hal with hal | hal
        · omega
        · rw [cc.2.2.1]; exact hal
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h
        have e : q' c - 1 + (1 - kx) - ky = q c - 1 := by omega
        rw [e] at h; exact h

lemma stepB_abs {F F' v i N kx ky p q p' q'} (g : Geo F F' v i N kx ky p q p' q')
    (s s' : List ℕ)
    (hs : ∀ j, s'.getD j 0 = if j + (1 - kx) ≤ i then i + ky - (j + (1 - kx))
      else s.getD (j + (1 - kx) - ky) 0) :
    QB s F p q ↔ alB s i ∧ QB s' F' p' q' := by
  obtain ⟨mem, pv, qv, lt, cls, occ, occX, kx1, ky1⟩ := g
  have memv : F v := (mem v).2 (.inl rfl)
  have sub : ∀ x, F' x → F x := fun x h => (mem x).2 (.inr h)
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro m hm
      obtain ⟨d, hd, hq⟩ := occ m hm
      have := h3 d v (sub d hd) memv (by omega) (lt d hd)
      rwa [qv, hq] at this
    · intro d b a c hd hb ha hc e1 e2 e3 l1 l2 l3
      have := cls d hd; have := cls a ha; have := cls c hc; have := cls b hb
      exact h1 d b a c (sub _ hd) (sub _ hb) (sub _ ha) (sub _ hc) (by omega) (by omega) (by omega)
        l1 l2 l3
    · intro d b c hd hb hc e1 e2 l1 l2
      have := cls d hd; have := cls c hc; have := cls b hb
      by_cases h : q b < q c
      · exact h2 d b c (sub _ hd) (sub _ hb) (sub _ hc) (by omega) h l1 l2
      · exact h1 d b v c (sub _ hd) (sub _ hb) memv (sub _ hc) (by omega) (by omega) (by omega)
          (lt b hb) l1 l2
    · intro d c hd hc e1 l1
      have cd := cls d hd; have cc := cls c hc
      have hvc := lt c hc
      rw [hs]
      rcases cd with cd | cd | cd
      · rw [ite_eq_left (by omega)]
        by_contra hcon
        exact h2 d v c (sub _ hd) memv (sub _ hc) (by omega) (by omega) hvc l1
      · have := h3 d c (sub _ hd) (sub _ hc) (by omega) l1
        rw [ite_eq_right (by omega)]
        have e : q' d + (1 - kx) - ky = q d := by omega
        rw [e]; omega
      · have := h3 d c (sub _ hd) (sub _ hc) (by omega) l1
        rw [ite_eq_right (by omega)]
        have e : q' d + (1 - kx) - ky = q d := by omega
        rw [e]; omega
  · rintro ⟨hal, h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro d b a c hd hb ha hc e1 e2 e3 l1 l2 l3
      have hva : v ≤ a := by
        rcases (mem a).1 ha with rfl | ha
        · omega
        · have := lt a ha; omega
      rcases (mem d).1 hd with rfl | hd
      · omega
      rcases (mem c).1 hc with rfl | hc
      · omega
      rcases (mem b).1 hb with rfl | hb
      · omega
      have cd := cls d hd; have cc := cls c hc; have cb := cls b hb
      rcases (mem a).1 ha with rfl | ha
      · exact h2 d b c hd hb hc (by omega) (by omega) l2 l3
      · have ca := cls a ha
        exact h1 d b a c hd hb ha hc (by omega) (by omega) (by omega) l1 l2 l3
    · intro d b c hd hb hc e1 e2 l1 l2
      have hvb : v ≤ b := by
        rcases (mem b).1 hb with rfl | hb
        · omega
        · have := lt b hb; omega
      rcases (mem c).1 hc with rfl | hc
      · omega
      rcases (mem d).1 hd with rfl | hd
      · omega
      have cd := cls d hd; have cc := cls c hc
      rcases (mem b).1 hb with rfl | hb
      · have := h3 d c hd hc (by omega) l2
        rw [hs, ite_eq_left (by omega)] at this; omega
      · have cb := cls b hb
        exact h2 d b c hd hb hc (by omega) (by omega) l1 l2
    · intro d c hd hc e1 l1
      rcases (mem d).1 hd with rfl | hd
      · rcases (mem c).1 hc with rfl | hc
        · omega
        · have := lt c hc; omega
      have cd := cls d hd
      rcases (mem c).1 hc with rfl | hc
      · rw [qv] at e1 ⊢; exact hal _ e1
      have cc := cls c hc
      rcases cd with cd | cd | cd
      · by_cases hq : q c ≤ i
        · have := hal (q d) (by omega); omega
        · have h := h3 d c hd hc (by omega) l1
          rw [hs, ite_eq_left (by omega)] at h; omega
      all_goals
        have h := h3 d c hd hc (by omega) l1
        rw [hs, ite_eq_right (by omega)] at h
        have e : q' d + (1 - kx) - ky = q d := by omega
        rw [e] at h; omega

/-- type of the letter `x` -/
def IsM (F : ℕ → Prop) (p : ℕ → ℕ) (x : ℕ) : Prop := ∀ y, F y → p y < p x → y < x

def IsU (F : ℕ → Prop) (p q : ℕ → ℕ) (x : ℕ) : Prop := ∃ y, F y ∧ q y = q x ∧ p x = p y + 1 ∧ x < y

open Classical in
noncomputable def tyF (F : ℕ → Prop) (p q : ℕ → ℕ) (x : ℕ) : Ty :=
  if IsM F p x then .M else if IsU F p q x then .U else .D

lemma ty_step {F F' v i N kx ky p q p' q'} (g : Geo F F' v i N kx ky p q p' q') (x : ℕ)
    (hx : F' x) : tyF F p q x = tyF F' p' q' x := by
  obtain ⟨mem, pv, qv, lt, cls, occ, occX, kx1, ky1⟩ := g
  have cx := cls x hx
  have h1 : IsM F p x ↔ IsM F' p' x := by
    constructor
    · intro h y hy hp
      have := cls y hy
      exact h y ((mem y).2 (.inr hy)) (by omega)
    · intro h y hy hp
      rcases (mem y).1 hy with rfl | hy
      · exact lt x hx
      · have := cls y hy
        exact h y hy (by omega)
  have h2 : IsU F p q x ↔ IsU F' p' q' x := by
    constructor
    · rintro ⟨y, hy, a, b, c⟩
      rcases (mem y).1 hy with rfl | hy
      · have := lt x hx; omega
      · have := cls y hy
        exact ⟨y, hy, by omega, by omega, c⟩
    · rintro ⟨y, hy, a, b, c⟩
      have := cls y hy
      exact ⟨y, (mem y).2 (.inr hy), by omega, by omega, c⟩
  simp only [tyF]; rw [propext h1, propext h2]

def okT : Ty → ℕ → ℕ → Prop
  | .U, _, kx => kx = 1
  | .M, i, kx => i = 0 ∧ kx = 0
  | .D, i, kx => i ≠ 0 ∧ kx = 0

lemma ty_v {F F' v i N kx ky p q p' q'} (g : Geo F F' v i N kx ky p q p' q') (t : Ty) :
    tyF F p q v = t ↔ okT t i kx := by
  obtain ⟨mem, pv, qv, lt, cls, occ, occX, kx1, ky1⟩ := g
  have h1 : IsM F p v ↔ i = 0 ∧ kx = 0 := by
    constructor
    · intro h
      by_contra hcon
      by_cases hi : i = 0
      · obtain ⟨y, hy, a, b⟩ := occX (by omega)
        have := h y ((mem y).2 (.inr hy)) (by omega)
        have := lt y hy; omega
      · obtain ⟨y, hy, a⟩ := occ 0 (by omega)
        have c := cls y hy
        have := h y ((mem y).2 (.inr hy)) (by omega)
        have := lt y hy; omega
    · rintro ⟨rfl, rfl⟩ y hy hp
      rcases (mem y).1 hy with rfl | hy
      · omega
      · have := cls y hy; omega
  have h2 : IsU F p q v ↔ kx = 1 := by
    constructor
    · rintro ⟨y, hy, a, b, c⟩
      rcases (mem y).1 hy with rfl | hy
      · omega
      · have := cls y hy; omega
    · intro h
      obtain ⟨y, hy, a, b⟩ := occX h
      exact ⟨y, (mem y).2 (.inr hy), by omega, by omega, lt y hy⟩
  simp only [tyF]; rw [propext h1, propext h2]
  cases t <;> simp only [okT] <;> split_ifs <;> simp <;> omega

def ne (X : List ℕ) : Tup := if X = [] then [] else [X]

def nz (X : List ℕ) : ℕ := if X = [] then 0 else 1

lemma flatten_ne (X : List ℕ) : (ne X).flatten = X := by unfold ne; split_ifs with h <;> simp [h]

lemma length_ne (X : List ℕ) : (ne X).length = nz X := by unfold ne nz; split_ifs <;> simp

lemma slot_append_left {A B : Tup} {x : ℕ} (h : x ∈ A.flatten) :
    slot (A ++ B) x = slot A x ∧ slot A x < A.length := by
  have h' : slot A x < A.length := by
    obtain ⟨L, hL, hx⟩ := List.mem_flatten.1 h
    exact List.findIdx_lt_length_of_exists ⟨L, hL, by simpa using hx⟩
  refine ⟨?_, h'⟩
  unfold slot at *
  rw [List.findIdx_append, ite_eq_left h']

lemma slot_append_right {A B : Tup} {x : ℕ} (h : x ∉ A.flatten) :
    slot (A ++ B) x = A.length + slot B x := by
  have : A.findIdx (fun L => decide (x ∈ L)) = A.length := by
    rw [List.findIdx_eq_length]
    intro L hL
    have : x ∉ L := fun hx => h (List.mem_flatten.2 ⟨L, hL, hx⟩)
    simp [this]
  unfold slot
  rw [List.findIdx_append, this, ite_eq_right (lt_irrefl _)]; omega

lemma slot_cons_self {L : List ℕ} {B : Tup} {x : ℕ} (h : x ∈ L) : slot (L :: B) x = 0 := by
  simp [slot, List.findIdx_cons, h]

lemma slot_cons_ne {L : List ℕ} {B : Tup} {x : ℕ} (h : x ∉ L) :
    slot (L :: B) x = slot B x + 1 := by
  simp [slot, List.findIdx_cons, h]

lemma geo_of (pre post : Tup) (X Y : List ℕ) (v : ℕ) (hne : ∀ L ∈ pre, L ≠ [])
    (hnd : (pre ++ (X ++ v :: Y) :: post).flatten.Nodup)
    (hlt : ∀ x ∈ (pre ++ ne X ++ ne Y ++ post).flatten, v < x) :
    Geo (· ∈ (pre ++ (X ++ v :: Y) :: post).flatten) (· ∈ (pre ++ ne X ++ ne Y ++ post).flatten)
      v pre.length (pre.flatten ++ X).length (nz X) (nz Y)
      (pos (pre ++ (X ++ v :: Y) :: post)) (slot (pre ++ (X ++ v :: Y) :: post))
      (pos (pre ++ ne X ++ ne Y ++ post)) (slot (pre ++ ne X ++ ne Y ++ post)) := by
  have hF : (pre ++ (X ++ v :: Y) :: post).flatten = (pre.flatten ++ X) ++ v :: (Y ++ post.flatten) := by
    simp
  have hF' : (pre ++ ne X ++ ne Y ++ post).flatten = (pre.flatten ++ X) ++ (Y ++ post.flatten) := by
    simp [flatten_ne]
  rw [hF] at hnd
  have hnd' := hnd
  rw [List.nodup_append] at hnd
  obtain ⟨n1, n2, n3⟩ := hnd
  rw [List.nodup_append] at n1
  obtain ⟨n4, n5, n6⟩ := n1
  have n7 := (List.nodup_cons.1 n2)
  obtain ⟨n8, n9⟩ := n7
  rw [List.nodup_append] at n9
  obtain ⟨n10, n11, n12⟩ := n9
  have vA : v ∉ pre.flatten ++ X := fun h => n3 v h v (by simp) rfl
  have vpre : v ∉ pre.flatten := fun h => vA (by simp only [List.mem_append]; exact .inl h)
  constructor
  · intro x; simp only [hF, hF', List.mem_append, List.mem_cons]; tauto
  · simp only [pos, hF]; rw [List.idxOf_append_of_notMem vA]; simp
  · rw [slot_append_right vpre, slot_cons_self (by simp)]; rfl
  · intro x hx; exact hlt x hx
  · intro x hx
    simp only [hF', List.mem_append] at hx
    have hxv : x ≠ v := by
      rintro rfl; exact lt_irrefl _ (hlt x (by simp only [hF', List.mem_append]; exact hx))
    by_cases hA : x ∈ pre.flatten ++ X
    · have hp : pos (pre ++ (X ++ v :: Y) :: post) x = (pre.flatten ++ X).idxOf x := by
        simp only [pos, hF]; rw [List.idxOf_append_of_mem hA]
      have hp' : pos (pre ++ ne X ++ ne Y ++ post) x = (pre.flatten ++ X).idxOf x := by
        simp only [pos, hF']; rw [List.idxOf_append_of_mem hA]
      refine .inl ⟨by rw [hp]; exact List.idxOf_lt_length_iff.2 hA, by rw [hp, hp'], ?_⟩
      by_cases hpre : x ∈ pre.flatten
      · have a := slot_append_left (B := (X ++ v :: Y) :: post) hpre
        have b := slot_append_left (B := ne X ++ (ne Y ++ post)) hpre
        simp only [List.append_assoc]
        refine ⟨by omega, by omega, fun h => by omega⟩
      · have hX : x ∈ X := by simpa [hpre] using hA
        have hX0 : X ≠ [] := List.ne_nil_of_mem hX
        have a := slot_append_right (B := (X ++ v :: Y) :: post) hpre
        have b := slot_append_right (B := ne X ++ (ne Y ++ post)) hpre
        rw [slot_cons_self (by simp [hX])] at a
        simp only [ne, hX0, ite_false, List.cons_append, List.nil_append] at b
        rw [slot_cons_self hX] at b
        simp only [List.append_assoc, ne, hX0, ite_false, List.cons_append, List.nil_append]
          at b ⊢
        refine ⟨by omega, by omega, fun _ => by simp [nz, hX0]⟩
    · have hB : x ∈ Y ∨ x ∈ post.flatten := by simp only [List.mem_append] at hA; tauto
      have hpre : x ∉ pre.flatten := fun h => hA (List.mem_append.2 (.inl h))
      have hX : x ∉ X := fun h => hA (List.mem_append.2 (.inr h))
      have hp : pos (pre ++ (X ++ v :: Y) :: post) x
          = (pre.flatten ++ X).length + ((Y ++ post.flatten).idxOf x + 1) := by
        simp only [pos, hF]; rw [List.idxOf_append_of_notMem hA, List.idxOf_cons_ne _ (Ne.symm hxv)]
      have hp' : pos (pre ++ ne X ++ ne Y ++ post) x
          = (pre.flatten ++ X).length + (Y ++ post.flatten).idxOf x := by
        simp only [pos, hF']; rw [List.idxOf_append_of_notMem hA]
      have a := slot_append_right (B := (X ++ v :: Y) :: post) hpre
      have hpX : x ∉ (pre ++ ne X).flatten := by simpa [flatten_ne] using ⟨by simpa using hpre, hX⟩
      by_cases hY : x ∈ Y
      · have hY0 : Y ≠ [] := List.ne_nil_of_mem hY
        rw [slot_cons_self (by simp [hY])] at a
        have b := slot_append_right (B := ne Y ++ post) hpX
        have c : slot (ne Y ++ post) x = 0 := by
          simp only [ne, hY0, ite_false, List.cons_append, List.nil_append]; exact slot_cons_self hY
        rw [c, List.length_append, length_ne] at b
        refine .inr (.inl ⟨by omega, by omega, by omega, ?_, by simp [nz, hY0]⟩)
        rw [List.append_assoc (pre ++ ne X)]; omega
      · have hpost : x ∈ post.flatten := by tauto
        rw [slot_cons_ne (by simp [hX, hxv, hY])] at a
        have hpY : x ∉ (pre ++ ne X ++ ne Y).flatten := by
          intro h; rw [List.flatten_append, List.mem_append, flatten_ne] at h; tauto
        have b := slot_append_right (B := post) hpY
        rw [List.length_append, List.length_append, length_ne, length_ne] at b
        exact .inr (.inr ⟨by omega, by omega, by omega, by omega⟩)
  · intro m hm
    have hL := hne _ (List.getElem_mem hm)
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hL
    have e : pre = pre.take m ++ pre[m] :: pre.drop (m+1) := by simp
    have hdp : d ∈ pre.flatten := List.mem_flatten.2 ⟨_, List.getElem_mem hm, hd⟩
    refine ⟨d, by simp only [hF', List.mem_append]; exact .inl (.inl hdp), ?_⟩
    rw [(slot_append_left hdp).1]
    have hn : d ∉ (pre.take m).flatten := by
      intro h
      have n4' := n4
      rw [e, List.flatten_append, List.nodup_append] at n4'
      exact n4'.2.2 d h d (List.mem_flatten.2 ⟨pre[m], List.mem_cons_self, hd⟩) rfl
    rw [e, slot_append_right hn, slot_cons_self hd]; simp; omega
  · intro h
    have hX0 : X ≠ [] := by rintro rfl; simp [nz] at h
    have hl := List.getLast_mem hX0
    have hpre : X.getLast hX0 ∉ pre.flatten := fun h => n6 _ h _ hl rfl
    refine ⟨X.getLast hX0, by simp only [hF', List.mem_append]; exact .inl (.inr hl), ?_, ?_⟩
    · rw [slot_append_right hpre, slot_cons_self (by simp [hl])]; rfl
    · simp only [pos, hF]
      rw [List.idxOf_append_of_mem (List.mem_append.2 (.inr hl)), List.idxOf_append_of_notMem hpre,
        List.length_append]
      have hlen := List.length_pos_of_ne_nil hX0
      have : X.idxOf (X.getLast hX0) = X.length - 1 := by
        rw [List.getLast_eq_getElem]; exact n5.idxOf_getElem _ _
      omega
  · unfold nz; split_ifs <;> omega
  · unfold nz; split_ifs <;> omega

/-- child states; `kx`, `ky` say which of the two new slots are kept -/
def up : ℕ → List ℕ
  | 0 => []
  | n + 1 => (n + 1) :: up n

def dn : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => (n + 1) :: dn n

def chA (s : List ℕ) (i kx ky : ℕ) : List ℕ :=
  (List.replicate i 0 ++ (if ky = 1 then 1 :: s.drop i else s.drop i)).drop (1 - kx)

def chB (s : List ℕ) (i kx ky : ℕ) : List ℕ :=
  (if ky = 1 then up (i + 1) ++ s.drop i else dn i ++ s.drop (i + 1)).drop (1 - kx)

lemma up_length (n : ℕ) : (up n).length = n := by induction n <;> simp [up, *]

lemma dn_length (n : ℕ) : (dn n).length = n + 1 := by induction n <;> simp [dn, *]

lemma getD_up (n j : ℕ) (h : j < n) : (up n).getD j 0 = n - j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih => cases j with
    | zero => simp [up]
    | succ j => simp only [up, List.getD_cons_succ]; rw [ih _ (by omega)]; omega

lemma getD_dn (n j : ℕ) (h : j ≤ n) : (dn n).getD j 0 = n - j := by
  induction n generalizing j with
  | zero => obtain rfl : j = 0 := by omega
            simp [dn]
  | succ n ih => cases j with
    | zero => simp [dn]
    | succ j => simp only [dn, List.getD_cons_succ]; rw [ih _ (by omega)]; omega

lemma getD_drop' (l : List ℕ) (n j : ℕ) : (l.drop n).getD j 0 = l.getD (n + j) 0 := by
  simp [List.getD_eq_getElem?_getD]

lemma chA_getD (s : List ℕ) (i kx ky j : ℕ) (hy : ky ≤ 1) :
    (chA s i kx ky).getD j 0 = if j + (1 - kx) < i then 0 else if ky = 1 ∧ j + (1 - kx) = i then 1
      else s.getD (j + (1 - kx) - ky) 0 := by
  unfold chA
  rw [getD_drop', Nat.add_comm (1 - kx) j]
  generalize j + (1 - kx) = m
  by_cases h : m < i
  · rw [ite_eq_left h, List.getD_append _ _ _ _ (by simpa using h)]; simp [List.getD_eq_getElem?_getD, h]
  · rw [ite_eq_right h, List.getD_append_right _ _ _ _ (by simpa using h), List.length_replicate]
    by_cases hk : ky = 1
    · subst hk
      by_cases hm : m = i
      · simp [hm]
      · obtain ⟨r, rfl⟩ : ∃ r, m = i + r + 1 := ⟨m - i - 1, by omega⟩
        have : i + r + 1 - i = r + 1 := by omega
        simp only [this, ite_true, List.getD_cons_succ, getD_drop', hm, and_false, ite_false]
        congr 1
    · obtain rfl : ky = 0 := by omega
      simp only [Nat.zero_ne_one, ite_false, false_and, getD_drop']
      congr 1; omega

lemma chB_getD (s : List ℕ) (i kx ky j : ℕ) (hy : ky ≤ 1) :
    (chB s i kx ky).getD j 0 = if j + (1 - kx) ≤ i then i + ky - (j + (1 - kx))
      else s.getD (j + (1 - kx) - ky) 0 := by
  unfold chB
  rw [getD_drop', Nat.add_comm (1 - kx) j]
  generalize j + (1 - kx) = m
  by_cases hk : ky = 1
  · subst hk
    rw [ite_eq_left rfl]
    by_cases h : m ≤ i
    · rw [ite_eq_left h, List.getD_append _ _ _ _ (by rw [up_length]; omega), getD_up _ _ (by omega)]
    · rw [ite_eq_right h, List.getD_append_right _ _ _ _ (by rw [up_length]; omega), up_length,
        getD_drop']
      congr 1; omega
  · obtain rfl : ky = 0 := by omega
    rw [ite_eq_right (by omega)]
    by_cases h : m ≤ i
    · rw [ite_eq_left h, List.getD_append _ _ _ _ (by rw [dn_length]; omega), getD_dn _ _ h]; rfl
    · rw [ite_eq_right h, List.getD_append_right _ _ _ _ (by rw [dn_length]; omega), dn_length,
        getD_drop']
      congr 1; omega

lemma chA_length (s : List ℕ) (i kx ky : ℕ) (hi : i < s.length) (hx : kx ≤ 1) (hy : ky ≤ 1) :
    (chA s i kx ky).length + 1 = s.length + kx + ky := by
  unfold chA; split_ifs <;> simp <;> omega

lemma chB_length (s : List ℕ) (i kx ky : ℕ) (hi : i < s.length) (hx : kx ≤ 1) (hy : ky ≤ 1) :
    (chB s i kx ky).length + 1 = s.length + kx + ky := by
  unfold chB; split_ifs <;> simp [up_length, dn_length] <;> omega

/-- data of a slot system -/
structure Sys where
  al : List ℕ → ℕ → Prop
  ch : List ℕ → ℕ → ℕ → ℕ → List ℕ
  Q : List ℕ → (ℕ → Prop) → (ℕ → ℕ) → (ℕ → ℕ) → Prop
  len : ∀ s i kx ky, i < s.length → kx ≤ 1 → ky ≤ 1 → (ch s i kx ky).length + 1 = s.length + kx + ky
  step : ∀ {F F' v i N kx ky p q p' q'}, Geo F F' v i N kx ky p q p' q' → ∀ s,
    (Q s F p q ↔ al s i ∧ Q (ch s i kx ky) F' p' q')
  nil : ∀ F p q, (∀ x, ¬ F x) → Q [] F p q

def sysA : Sys where
  al := alA
  ch := chA
  Q := QA
  len := chA_length
  step g s := stepA_abs g s _ (fun j => chA_getD s _ _ _ j g.ky1)
  nil _ _ _ h := ⟨fun d _ _ _ hd => (h d hd).elim, fun d _ _ hd => (h d hd).elim,
    fun d _ hd => (h d hd).elim⟩

def sysB : Sys where
  al := alB
  ch := chB
  Q := QB
  len := chB_length
  step g s := stepB_abs g s _ (fun j => chB_getD s _ _ _ j g.ky1)
  nil _ _ _ h := ⟨fun d _ _ _ hd => (h d hd).elim, fun d _ _ hd => (h d hd).elim,
    fun d _ hd => (h d hd).elim⟩

/-- `T` is a filling of the slots by the values `v, v+1, ...` with type word `w` -/
def InS (S : Sys) (w : List Ty) (v : ℕ) (s : List ℕ) (T : Tup) : Prop :=
  T.length = s.length ∧ (∀ L ∈ T, L ≠ []) ∧ T.flatten.Perm (List.range' v w.length) ∧
  S.Q s (· ∈ T.flatten) (pos T) (slot T) ∧
  (List.range' v w.length).map (tyF (· ∈ T.flatten) (pos T) (slot T)) = w

lemma nz_le (X : List ℕ) : nz X ≤ 1 := by unfold nz; split_ifs <;> omega

lemma inS_step (S : Sys) (t : Ty) (w : List Ty) (v : ℕ) (s : List ℕ) (pre post : Tup)
    (X Y : List ℕ) (hne : ∀ L ∈ pre ++ post, L ≠ []) :
    InS S (t :: w) v s (pre ++ (X ++ v :: Y) :: post) ↔
      pre.length < s.length ∧ okT t pre.length (nz X) ∧ S.al s pre.length ∧
      InS S w (v + 1) (S.ch s pre.length (nz X) (nz Y)) (pre ++ ne X ++ ne Y ++ post) := by
  have hF : (pre ++ (X ++ v :: Y) :: post).flatten = (pre.flatten ++ X) ++ v :: (Y ++ post.flatten) := by
    simp
  have hF' : (pre ++ ne X ++ ne Y ++ post).flatten = (pre.flatten ++ X) ++ (Y ++ post.flatten) := by
    simp [flatten_ne]
  have hperm : (pre ++ (X ++ v :: Y) :: post).flatten.Perm (List.range' v (t :: w).length) ↔
      (pre ++ ne X ++ ne Y ++ post).flatten.Perm (List.range' (v+1) w.length) := by
    rw [hF, hF', List.length_cons, List.range'_succ]
    exact ⟨fun h => List.Perm.cons_inv (List.perm_middle.symm.trans h),
      fun h => List.perm_middle.trans (h.cons v)⟩
  have hnemp : (∀ L ∈ pre ++ (X ++ v :: Y) :: post, L ≠ []) ↔
      ∀ L ∈ pre ++ ne X ++ ne Y ++ post, L ≠ [] := by
    constructor
    · intro _ L hL
      simp only [List.mem_append] at hL
      have hz : ∀ Z : List ℕ, L ∈ ne Z → L ≠ [] := by
        intro Z hZ; unfold ne at hZ; split_ifs at hZ with h
        · simp at hZ
        · simp at hZ; rw [hZ]; exact h
      rcases hL with ((h | h) | h) | h
      · exact hne L (by simp [h])
      · exact hz _ h
      · exact hz _ h
      · exact hne L (by simp [h])
    · intro _ L hL
      simp only [List.mem_append, List.mem_cons] at hL
      rcases hL with h | h | h
      · exact hne L (by simp [h])
      · rw [h]; simp
      · exact hne L (by simp [h])
  have main : (pre ++ ne X ++ ne Y ++ post).flatten.Perm (List.range' (v+1) w.length) →
      Geo (· ∈ (pre ++ (X ++ v :: Y) :: post).flatten) (· ∈ (pre ++ ne X ++ ne Y ++ post).flatten)
      v pre.length (pre.flatten ++ X).length (nz X) (nz Y)
      (pos (pre ++ (X ++ v :: Y) :: post)) (slot (pre ++ (X ++ v :: Y) :: post))
      (pos (pre ++ ne X ++ ne Y ++ post)) (slot (pre ++ ne X ++ ne Y ++ post)) := by
    intro h
    refine geo_of pre post X Y v (fun L hL => hne L (by simp [hL])) ?_ ?_
    · exact (hperm.2 h).nodup_iff.2 List.nodup_range'
    · intro x hx
      have := (h.mem_iff).1 hx
      simp only [List.mem_range'_1] at this; omega
  have hty : ∀ (h : (pre ++ ne X ++ ne Y ++ post).flatten.Perm (List.range' (v+1) w.length)),
      ((List.range' v (t :: w).length).map (tyF (· ∈ (pre ++ (X ++ v :: Y) :: post).flatten)
        (pos (pre ++ (X ++ v :: Y) :: post)) (slot (pre ++ (X ++ v :: Y) :: post))) = t :: w ↔
      okT t pre.length (nz X) ∧ (List.range' (v+1) w.length).map
        (tyF (· ∈ (pre ++ ne X ++ ne Y ++ post).flatten)
        (pos (pre ++ ne X ++ ne Y ++ post)) (slot (pre ++ ne X ++ ne Y ++ post))) = w) := by
    intro h
    have g := main h
    rw [List.length_cons, List.range'_succ, List.map_cons, List.cons.injEq, ty_v g]
    have : (List.range' (v+1) w.length).map (tyF (· ∈ (pre ++ (X ++ v :: Y) :: post).flatten)
        (pos (pre ++ (X ++ v :: Y) :: post)) (slot (pre ++ (X ++ v :: Y) :: post))) =
        (List.range' (v+1) w.length).map (tyF (· ∈ (pre ++ ne X ++ ne Y ++ post).flatten)
        (pos (pre ++ ne X ++ ne Y ++ post)) (slot (pre ++ ne X ++ ne Y ++ post))) := by
      apply List.map_congr_left
      intro x hx
      exact ty_step g x (h.mem_iff.2 hx)
    rw [this]
  have hlen : (pre ++ (X ++ v :: Y) :: post).length = s.length ↔ pre.length < s.length ∧
      (pre ++ ne X ++ ne Y ++ post).length = (S.ch s pre.length (nz X) (nz Y)).length := by
    simp only [List.length_append, List.length_cons, length_ne]
    constructor
    · intro h
      have hi : pre.length < s.length := by omega
      have := S.len s pre.length _ _ hi (nz_le X) (nz_le Y)
      exact ⟨hi, by omega⟩
    · rintro ⟨hi, h⟩
      have := S.len s pre.length _ _ hi (nz_le X) (nz_le Y)
      omega
  unfold InS
  constructor
  · rintro ⟨a, b, c, d, e⟩
    have c' := hperm.1 c
    obtain ⟨d1, d2⟩ := (S.step (main c') s).1 d
    obtain ⟨e1, e2⟩ := (hty c').1 e
    obtain ⟨a1, a2⟩ := hlen.1 a
    exact ⟨a1, e1, d1, a2, hnemp.1 b, c', d2, e2⟩
  · rintro ⟨a1, e1, d1, a2, b, c', d2, e2⟩
    exact ⟨hlen.2 ⟨a1, a2⟩, hnemp.2 b, hperm.2 c', (S.step (main c') s).2 ⟨d1, d2⟩,
      (hty c').2 ⟨e1, e2⟩⟩

def glue (v i kx ky : ℕ) (T : Tup) : Tup :=
  T.take i ++ ((if kx = 1 then (T.drop i).headD [] else []) ++ v ::
    (if ky = 1 then (T.drop (i + kx)).headD [] else [])) :: T.drop (i + kx + ky)

lemma glue_eq (v : ℕ) (pre post : Tup) (X Y : List ℕ) :
    glue v pre.length (nz X) (nz Y) (pre ++ ne X ++ ne Y ++ post) = pre ++ (X ++ v :: Y) :: post := by
  unfold glue
  by_cases hX : X = [] <;> by_cases hY : Y = [] <;>
    simp [ne, nz, hX, hY, List.drop_append]
  have h1 : pre.length + 1 + 1 - pre.length = 2 := by omega
  rw [List.drop_eq_nil_of_le (by omega), h1]; simp

lemma exists_form (T : Tup) (i kx ky : ℕ) (hx : kx ≤ 1) (hy : ky ≤ 1) (h : i + kx + ky ≤ T.length)
    (hne : ∀ L ∈ T, L ≠ []) : ∃ pre X Y post, pre.length = i ∧ nz X = kx ∧ nz Y = ky ∧
      T = pre ++ ne X ++ ne Y ++ post := by
  have key : ∀ (R : Tup) (k : ℕ), k ≤ 1 → k ≤ R.length → (∀ L ∈ R, L ≠ []) →
      ∃ Z R', nz Z = k ∧ R = ne Z ++ R' := by
    intro R k hk hl hR
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    · exact ⟨[], R, by simp [nz], by simp [ne]⟩
    · cases R with
      | nil => simp at hl
      | cons L R =>
        have := hR L (by simp)
        exact ⟨L, R, by simp [nz, this], by simp [ne, this]⟩
  obtain ⟨X, R, h1, h2⟩ := key (T.drop i) kx hx (by simp; omega)
    (fun L hL => hne L (List.mem_of_mem_drop hL))
  have hl : R.length + kx = T.length - i := by
    have := congrArg List.length h2; simp [length_ne, h1] at this; omega
  obtain ⟨Y, R', h3, h4⟩ := key R ky hy (by omega)
    (fun L hL => hne L (List.mem_of_mem_drop (by rw [h2]; simp [hL])))
  refine ⟨T.take i, X, Y, R', by simp; omega, h1, h3, ?_⟩
  rw [List.append_assoc, List.append_assoc, ← h4, ← h2, List.take_append_drop]

lemma split_v (T : Tup) (v : ℕ) (h : v ∈ T.flatten) :
    ∃ pre X Y post, T = pre ++ (X ++ v :: Y) :: post := by
  obtain ⟨L, hL, hv⟩ := List.mem_flatten.1 h
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hL
  obtain ⟨X, Y, rfl⟩ := List.append_of_mem hv
  exact ⟨pre, X, Y, post, rfl⟩

lemma uniq_mid {α : Type*} {v : α} {A B C D : List α} (hA : v ∉ A) (hC : v ∉ C)
    (h : A ++ v :: B = C ++ v :: D) : A = C ∧ B = D := by
  induction A generalizing C with
  | nil => cases C with
    | nil => simpa using h
    | cons c C => simp at h; simp [h.1] at hC
  | cons a A ih => cases C with
    | nil => simp at h; simp [h.1] at hA
    | cons c C =>
      simp only [List.cons_append, List.cons.injEq] at h
      simp only [List.mem_cons, not_or] at hA hC
      obtain ⟨r1, r2⟩ := ih hA.2 hC.2 h.2
      exact ⟨by rw [h.1, r1], r2⟩

lemma uniq_form {v : ℕ} {pre post pre' post' : Tup} {X Y X' Y' : List ℕ}
    (hn : (pre ++ (X ++ v :: Y) :: post).flatten.Nodup)
    (h : pre ++ (X ++ v :: Y) :: post = pre' ++ (X' ++ v :: Y') :: post') :
    pre = pre' ∧ X = X' ∧ Y = Y' ∧ post = post' := by
  have aux : ∀ {pre post : Tup} {X Y : List ℕ}, (pre ++ (X ++ v :: Y) :: post).flatten.Nodup →
      v ∉ pre.flatten ∧ v ∉ X := by
    intro pre post X Y hn
    have : (pre ++ (X ++ v :: Y) :: post).flatten = (pre.flatten ++ X) ++ v :: (Y ++ post.flatten) := by
      simp
    rw [this, List.nodup_append] at hn
    constructor
    · intro hv; exact hn.2.2 v (List.mem_append.2 (.inl hv)) v (by simp) rfl
    · intro hv; exact hn.2.2 v (List.mem_append.2 (.inr hv)) v (by simp) rfl
  obtain ⟨a1, a2⟩ := aux hn
  obtain ⟨b1, b2⟩ := aux (h ▸ hn)
  have main : pre = pre' ∧ X ++ v :: Y = X' ++ v :: Y' ∧ post = post' := by
    clear hn a2 b2
    induction pre generalizing pre' with
    | nil => cases pre' with
      | nil => simpa using h
      | cons c C =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact absurd (by rw [List.flatten_cons, ← h.1]; simp) b1
    | cons a A ih => cases pre' with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact absurd (by rw [List.flatten_cons, h.1]; simp) a1
      | cons c C =>
        simp only [List.cons_append, List.cons.injEq] at h
        simp only [List.flatten_cons, List.mem_append, not_or] at a1 b1
        obtain ⟨r1, r2⟩ := ih h.2 a1.2 b1.2
        exact ⟨by rw [h.1, r1], r2⟩
  obtain ⟨c1, c2⟩ := uniq_mid a2 b2 main.2.1
  exact ⟨main.1, c1, c2, main.2.2⟩

open Classical in
/-- number of paths -/
noncomputable def V (S : Sys) : List Ty → Fn
  | [] => φ0
  | t :: w => fun s => ∑ q ∈ (Finset.range s.length ×ˢ Finset.range 2 ×ˢ Finset.range 2).filter
      (fun q => okT t q.1 q.2.1 ∧ S.al s q.1), V S w (S.ch s q.1 q.2.1 q.2.2)

open Classical in
theorem count (S : Sys) (w : List Ty) (v : ℕ) (s : List ℕ) :
    ∃ F : Finset Tup, (∀ T, T ∈ F ↔ InS S w v s T) ∧ (F.card : ℤ) = V S w s := by
  induction w generalizing v s with
  | nil =>
    have hT : ∀ T, InS S [] v s T ↔ T = [] ∧ s = [] := by
      intro T
      constructor
      · rintro ⟨a, b, c, -, -⟩
        have : T = [] := by
          cases T with
          | nil => rfl
          | cons L T =>
            have hL := b L (by simp)
            simp at c; exact absurd c.1 hL
        subst this
        exact ⟨rfl, List.length_eq_zero_iff.1 (by simpa using a.symm)⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, by simp, by simp, S.nil _ _ _ (by simp), by simp⟩
    by_cases hs : s = []
    · exact ⟨{[]}, fun T => by rw [hT]; simp [hs], by simp [V, φ0, hs]⟩
    · exact ⟨∅, fun T => by rw [hT]; simp [hs], by simp [V, φ0, hs]⟩
  | cons t w ih =>
    choose G hG1 hG2 using ih
    let I := (Finset.range s.length ×ˢ Finset.range 2 ×ˢ Finset.range 2).filter
      (fun q => okT t q.1 q.2.1 ∧ S.al s q.1)
    have hform : ∀ q ∈ I, ∀ T' ∈ G (v+1) (S.ch s q.1 q.2.1 q.2.2), ∃ pre X Y post,
        q = (pre.length, nz X, nz Y) ∧ T' = pre ++ ne X ++ ne Y ++ post ∧
        glue v q.1 q.2.1 q.2.2 T' = pre ++ (X ++ v :: Y) :: post ∧
        InS S (t :: w) v s (pre ++ (X ++ v :: Y) :: post) := by
      intro q hq T' hT'
      simp only [I, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
      obtain ⟨⟨q1, q2, q3⟩, q4, q5⟩ := hq
      have hI := (hG1 _ _ _).1 hT'
      have hl := S.len s q.1 q.2.1 q.2.2 q1 (by omega) (by omega)
      obtain ⟨pre, X, Y, post, e1, e2, e3, e4⟩ := exists_form T' q.1 q.2.1 q.2.2 (by omega)
        (by omega) (by rw [hI.1]; omega) hI.2.1
      refine ⟨pre, X, Y, post, by rw [e1, e2, e3], e4, ?_, ?_⟩
      · rw [← e1, ← e2, ← e3, e4]; exact glue_eq v pre post X Y
      · rw [inS_step]
        · rw [e1, e2, e3, ← e4]; exact ⟨q1, q4, q5, hI⟩
        · intro L hL
          apply hI.2.1 L; rw [e4]; simp only [List.mem_append] at hL ⊢; tauto
    refine ⟨I.biUnion (fun q => (G (v+1) (S.ch s q.1 q.2.1 q.2.2)).image
      (glue v q.1 q.2.1 q.2.2)), ?_, ?_⟩
    · intro T
      simp only [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨q, hq, T', hT', rfl⟩
        obtain ⟨pre, X, Y, post, -, -, h3, h4⟩ := hform q hq T' hT'
        rw [h3]; exact h4
      · intro hT
        have hv : v ∈ T.flatten := hT.2.2.1.mem_iff.2 (by simp [List.mem_range'_1])
        obtain ⟨pre, X, Y, post, rfl⟩ := split_v T v hv
        have := (inS_step S t w v s pre post X Y (fun L hL => hT.2.1 L (by
          simp only [List.mem_append, List.mem_cons] at hL ⊢; tauto))).1 hT
        refine ⟨(pre.length, nz X, nz Y), ?_, _, (hG1 _ _ _).2 this.2.2.2, glue_eq v pre post X Y⟩
        simp only [I, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        have := nz_le X; have := nz_le Y
        exact ⟨⟨by tauto, by omega, by omega⟩, by tauto, by tauto⟩
    · have huniq : ∀ q ∈ I, ∀ T' ∈ G (v+1) (S.ch s q.1 q.2.1 q.2.2), ∀ q' ∈ I,
          ∀ T'' ∈ G (v+1) (S.ch s q'.1 q'.2.1 q'.2.2),
          glue v q.1 q.2.1 q.2.2 T' = glue v q'.1 q'.2.1 q'.2.2 T'' → q = q' ∧ T' = T'' := by
        intro q hq T' hT' q' hq' T'' hT'' h
        obtain ⟨pre, X, Y, post, h1, h2, h3, h4⟩ := hform q hq T' hT'
        obtain ⟨pre', X', Y', post', h1', h2', h3', h4'⟩ := hform q' hq' T'' hT''
        rw [h3, h3'] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := uniq_form
          (h4.2.2.1.nodup_iff.2 List.nodup_range') h
        exact ⟨by rw [h1, h1'], by rw [h2, h2']⟩
      rw [Finset.card_biUnion, V, Nat.cast_sum]
      · apply Finset.sum_congr rfl
        intro q hq
        rw [Finset.card_image_of_injOn, hG2]
        intro a ha b hb hab
        exact (huniq q hq a ha q hq b hb hab).2
      · intro q hq q' hq' hqq
        rw [Function.onFun, Finset.disjoint_left]
        intro T h1 h2
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 h2
        exact hqq (huniq q' hq' b hb q hq a ha hab).1.symm

/-! ### The transfer systems compute the abstract words -/

open Classical in
lemma sum_U (n : ℕ) (al : ℕ → Prop) (f : ℕ → ℕ → ℕ → ℤ) :
    ∑ q ∈ (Finset.range n ×ˢ Finset.range 2 ×ˢ Finset.range 2).filter
      (fun q => okT .U q.1 q.2.1 ∧ al q.1), f q.1 q.2.1 q.2.2 =
    ∑ i ∈ Finset.range n, if al i then f i 1 1 + f i 1 0 else 0 := by
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_product]
  by_cases h : al i <;> simp [Finset.sum_range_succ, okT, h, add_comm]

open Classical in
lemma sum_M (n : ℕ) (al : ℕ → Prop) (f : ℕ → ℕ → ℕ → ℤ) (h0 : al 0) :
    ∑ q ∈ (Finset.range n ×ˢ Finset.range 2 ×ˢ Finset.range 2).filter
      (fun q => okT .M q.1 q.2.1 ∧ al q.1), f q.1 q.2.1 q.2.2 =
    if n = 0 then 0 else f 0 0 1 + f 0 0 0 := by
  rw [Finset.sum_filter, Finset.sum_product]
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ', Finset.sum_eq_zero]
    · rw [Finset.sum_product]; simp [Finset.sum_range_succ, okT, h0, add_comm]
    · intro i _; rw [Finset.sum_product]; simp [Finset.sum_range_succ, okT]

open Classical in
lemma sum_D (n : ℕ) (al : ℕ → Prop) (f : ℕ → ℕ → ℕ → ℤ) :
    ∑ q ∈ (Finset.range n ×ˢ Finset.range 2 ×ˢ Finset.range 2).filter
      (fun q => okT .D q.1 q.2.1 ∧ al q.1), f q.1 q.2.1 q.2.2 =
    ∑ i ∈ Finset.range (n - 1), if al (i + 1) then f (i + 1) 0 1 + f (i + 1) 0 0 else 0 := by
  rw [Finset.sum_filter, Finset.sum_product]
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ', Nat.add_sub_cancel]
    have : (∑ y ∈ Finset.range 2 ×ˢ Finset.range 2,
        if okT .D (0, y).1 (0, y).2.1 ∧ al (0, y).1 then f (0, y).1 (0, y).2.1 (0, y).2.2 else 0) = 0 := by
      simp [okT]
    rw [this, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_product]
    by_cases h : al (i+1) <;> simp [Finset.sum_range_succ, okT, h, add_comm]

open Classical in
lemma dA_sum (φ : Fn) (s : List ℕ) : dA φ s = ∑ i ∈ Finset.range (s.length - 1),
    if alA s (i + 1) then φ (List.replicate i 0 ++ 1 :: s.drop (i+1)) +
      φ (List.replicate i 0 ++ s.drop (i+1)) else 0 := by
  induction s generalizing φ with
  | nil => simp
  | cons b t ih =>
    by_cases ht : t = []
    · subst ht; simp [dA]
    · obtain ⟨m, hm⟩ : ∃ m, t.length = m + 1 :=
        ⟨t.length - 1, by have := List.length_pos_of_ne_nil ht; omega⟩
      rw [dA, ih, List.length_cons, Nat.add_sub_cancel, hm, Finset.sum_range_succ',
        Nat.add_sub_cancel, add_comm]
      congr 1
      · simp [alA, ht, List.replicate_succ]
      · simp [alA, ht, List.replicate_succ]

open Classical in
lemma V_A (w : List Ty) (s : List ℕ) : V sysA w s = ev dA uA w s := by
  induction w generalizing s with
  | nil => rfl
  | cons t w ih =>
    have e : V sysA w = ev dA uA w := funext ih
    simp only [V, e]
    cases t with
    | M =>
      rw [sum_M s.length (sysA.al s) (fun a b c => ev dA uA w (sysA.ch s a b c)) (.inl rfl)]
      by_cases h : s = [] <;> simp [ev, opM, h, sysA, chA]
    | D =>
      rw [sum_D s.length (sysA.al s) (fun a b c => ev dA uA w (sysA.ch s a b c))]
      change _ = dA (ev dA uA w) s
      rw [dA_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [sysA, chA, List.replicate_succ]
    | U =>
      rw [sum_U s.length (sysA.al s) (fun a b c => ev dA uA w (sysA.ch s a b c))]
      change _ = uA (ev dA uA w) s
      cases s with
      | nil => simp
      | cons b t =>
        rw [uA, ite_eq_right (by simp), dA_sum, List.length_cons, Nat.add_sub_cancel,
          Finset.sum_range_succ', add_comm]
        congr 1
        · simp [sysA, alA, chA]
          try rfl
        try (refine Finset.sum_congr rfl fun i _ => ?_
             simp [sysA, chA, List.replicate_succ])

def Good (s : List ℕ) : Prop := ∀ m, m + 1 < s.length → s.getD m 0 ≤ s.getD (m + 1) 0 + 1

lemma good_al {s : List ℕ} (h : Good s) (i : ℕ) (hi : i < s.length) :
    alB s i ↔ i ≤ s.getD 0 0 := by
  constructor
  · intro ha
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · omega
    · have := ha 0 hp; omega
  · intro ha m hm
    have : ∀ m, m < s.length → s.getD 0 0 ≤ s.getD m 0 + m := by
      intro m; induction m with
      | zero => intro _; omega
      | succ m ihm => intro h'; have := ihm (by omega); have := h m h'; omega
    have := this m (by omega); omega

lemma good_ch {s : List ℕ} (h : Good s) (i kx ky : ℕ) (hi : i < s.length) (hx : kx ≤ 1)
    (hy : ky ≤ 1) : Good (chB s i kx ky) := by
  intro m hm
  have hl := chB_length s i kx ky hi hx hy
  rw [chB_getD _ _ _ _ _ hy, chB_getD _ _ _ _ _ hy]
  split_ifs with h1 h2 h2
  · omega
  · omega
  · omega
  · have := h (m + (1 - kx) - ky) (by omega)
    have e : m + 1 + (1 - kx) - ky = m + (1 - kx) - ky + 1 := by omega
    rw [e]; exact this

lemma dBa_sum (φ : Fn) (d : ℕ) (t : List ℕ) : dBa φ d t = ∑ i ∈ Finset.range (min d t.length),
    (φ (up (i+1) ++ t.drop i) + φ (dn i ++ t.drop (i+1))) := by
  induction d generalizing φ t with
  | zero => simp [dBa]
  | succ d ih => cases t with
    | nil => simp [dBa]
    | cons a t =>
      rw [dBa, ih, List.length_cons, Nat.add_min_add_right, Finset.sum_range_succ', add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      cases i <;> simp [dn, inc]

open Classical in
lemma dB_sum (φ : Fn) (s : List ℕ) (h : Good s) : dB φ s = ∑ i ∈ Finset.range (s.length - 1),
    if alB s (i + 1) then φ (up (i+1) ++ s.drop (i+1)) + φ (dn i ++ s.drop (i+2)) else 0 := by
  cases s with
  | nil => simp
  | cons d t =>
    simp only [dB, List.headD_cons, List.tail_cons, List.length_cons, Nat.add_sub_cancel,
      List.drop_succ_cons]
    rw [dBa_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [Finset.mem_range, Finset.mem_filter, lt_min_iff]
    constructor
    · rintro ⟨a, b⟩
      exact ⟨b, (good_al h (i+1) (by simp; omega)).2 (by simp; omega)⟩
    · rintro ⟨a, b⟩
      have := (good_al h (i+1) (by simp; omega)).1 b
      simp at this; exact ⟨by omega, a⟩

open Classical in
lemma V_B (w : List Ty) (s : List ℕ) (hs : Good s) : V sysB w s = ev dB uB w s := by
  induction w generalizing s with
  | nil => rfl
  | cons t w ih =>
    have e : V sysB (t :: w) s = ∑ q ∈ (Finset.range s.length ×ˢ Finset.range 2 ×ˢ
        Finset.range 2).filter (fun q => okT t q.1 q.2.1 ∧ sysB.al s q.1),
        ev dB uB w (sysB.ch s q.1 q.2.1 q.2.2) := by
      simp only [V]
      refine Finset.sum_congr rfl fun q hq => ?_
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
      exact ih _ (good_ch hs _ _ _ hq.1.1 (by omega) (by omega))
    rw [e]
    have al0 : alB s 0 := fun m hm => by omega
    cases t with
    | M =>
      rw [sum_M s.length (sysB.al s) (fun a b c => ev dB uB w (sysB.ch s a b c)) al0]
      by_cases h : s = [] <;> simp [ev, opM, h, sysB, chB, up, dn]
    | D =>
      rw [sum_D s.length (sysB.al s) (fun a b c => ev dB uB w (sysB.ch s a b c))]
      change _ = dB (ev dB uB w) s
      rw [dB_sum _ _ hs]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [sysB, chB, up, dn]
    | U =>
      rw [sum_U s.length (sysB.al s) (fun a b c => ev dB uB w (sysB.ch s a b c))]
      change _ = uB (ev dB uB w) s
      cases s with
      | nil => simp
      | cons b t =>
        rw [uB, ite_eq_right (by simp), dB_sum _ _ hs, List.length_cons, Nat.add_sub_cancel,
          Finset.sum_range_succ', add_comm]
        congr 1
        · simp only [sysB, al0, ite_true]; simp [chB, up, dn]
        · refine Finset.sum_congr rfl fun i _ => ?_
          cases i <;> simp [sysB, chB, up, dn, inc]

theorem V_eq (w : List Ty) : V sysA w [0] = V sysB w [0] := by
  rw [V_A, V_B _ _ (by intro m hm; simp at hm), ev_eq]

/-! ### Back to permutations -/

section perm

variable {n : ℕ}

/-- reversed word of `π`, with values `1, ..., n` -/
def rw' (π : Equiv.Perm (Fin n)) : List ℕ := List.ofFn (fun i : Fin n => (π i.rev : ℕ) + 1)

lemma rw_length (π : Equiv.Perm (Fin n)) : (rw' π).length = n := by simp [rw']

lemma rw_nodup (π : Equiv.Perm (Fin n)) : (rw' π).Nodup := by
  rw [rw', List.nodup_ofFn]
  intro a b h
  have : π a.rev = π b.rev := by ext; simpa using h
  simpa using this

lemma mem_rw (π : Equiv.Perm (Fin n)) (x : ℕ) : x ∈ rw' π ↔ ∃ k : Fin n, x = (π k : ℕ) + 1 := by
  simp only [rw', List.mem_ofFn, Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i.rev, rfl⟩
  · rintro ⟨k, rfl⟩; exact ⟨k.rev, by simp⟩

lemma mem_rw' (π : Equiv.Perm (Fin n)) (x : ℕ) : x ∈ rw' π ↔ 1 ≤ x ∧ x < 1 + n := by
  rw [mem_rw]
  constructor
  · rintro ⟨k, rfl⟩; have := (π k).2; omega
  · rintro ⟨h1, h2⟩; exact ⟨π.symm ⟨x - 1, by omega⟩, by simp; omega⟩

lemma rw_perm (π : Equiv.Perm (Fin n)) : (rw' π).Perm (List.range' 1 n) := by
  rw [List.perm_ext_iff_of_nodup (rw_nodup π) List.nodup_range']
  intro x; rw [mem_rw', List.mem_range'_1]

lemma pos_rw (π : Equiv.Perm (Fin n)) (k : Fin n) : pos [rw' π] ((π k : ℕ) + 1) = n - 1 - k := by
  have h : n - 1 - (k : ℕ) < (rw' π).length := by rw [rw_length]; omega
  have e : (rw' π)[n - 1 - (k : ℕ)] = (π k : ℕ) + 1 := by
    simp only [rw', List.getElem_ofFn]
    congr 3
    ext; simp [Fin.val_rev]; omega
  simp only [pos, List.flatten_singleton]
  rw [← e]; exact (rw_nodup π).idxOf_getElem _ _

lemma slot_rw (π : Equiv.Perm (Fin n)) (k : Fin n) : slot [rw' π] ((π k : ℕ) + 1) = 0 :=
  slot_cons_self ((mem_rw π _).2 ⟨k, rfl⟩)

/-- type function of `π` -/
noncomputable def τ (π : Equiv.Perm (Fin n)) : ℕ → Ty :=
  tyF (· ∈ List.flatten [rw' π]) (pos [rw' π]) (slot [rw' π])

lemma isM_iff (π : Equiv.Perm (Fin n)) (k : Fin n) :
    IsM (· ∈ List.flatten [rw' π]) (pos [rw' π]) ((π k : ℕ) + 1) ↔ ∀ j, k < j → π j < π k := by
  simp only [IsM, List.flatten_singleton]
  constructor
  · intro h j hj
    have := h _ ((mem_rw π _).2 ⟨j, rfl⟩) (by rw [pos_rw, pos_rw]; omega)
    exact Fin.lt_def.2 (by omega)
  · intro h y hy hp
    obtain ⟨j, rfl⟩ := (mem_rw π _).1 hy
    rw [pos_rw, pos_rw] at hp
    have := Fin.lt_def.1 (h j (Fin.lt_def.2 (by omega))); omega

lemma isU_iff (π : Equiv.Perm (Fin n)) (k : Fin n) :
    IsU (· ∈ List.flatten [rw' π]) (pos [rw' π]) (slot [rw' π]) ((π k : ℕ) + 1) ↔
      ∃ j : Fin n, (j : ℕ) = k + 1 ∧ π k < π j := by
  simp only [IsU, List.flatten_singleton]
  constructor
  · rintro ⟨y, hy, -, h1, h2⟩
    obtain ⟨j, rfl⟩ := (mem_rw π _).1 hy
    rw [pos_rw, pos_rw] at h1
    exact ⟨j, by omega, Fin.lt_def.2 (by omega)⟩
  · rintro ⟨j, h1, h2⟩
    have := Fin.lt_def.1 h2
    exact ⟨_, (mem_rw π _).2 ⟨j, rfl⟩, by rw [slot_rw, slot_rw], by rw [pos_rw, pos_rw]; omega,
      by omega⟩

lemma τ_M (π : Equiv.Perm (Fin n)) (k : Fin n) :
    τ π ((π k : ℕ) + 1) = .M ↔ ∀ j, k < j → π j < π k := by
  rw [← isM_iff]; unfold τ tyF
  split_ifs with a b
  · exact ⟨fun _ => a, fun _ => rfl⟩
  · exact ⟨fun h => (by cases h), fun h => absurd h a⟩
  · exact ⟨fun h => (by cases h), fun h => absurd h a⟩

lemma τ_U (π : Equiv.Perm (Fin n)) (k : Fin n) :
    τ π ((π k : ℕ) + 1) = .U ↔ ∃ j : Fin n, (j : ℕ) = k + 1 ∧ π k < π j := by
  have key : IsU (· ∈ List.flatten [rw' π]) (pos [rw' π]) (slot [rw' π]) ((π k : ℕ) + 1) →
      ¬ IsM (· ∈ List.flatten [rw' π]) (pos [rw' π]) ((π k : ℕ) + 1) := by
    rw [isU_iff, isM_iff]
    rintro ⟨j, h1, h2⟩ h
    exact absurd (h j (Fin.lt_def.2 (by omega))) (not_lt.2 h2.le)
  rw [← isU_iff]; unfold τ tyF
  split_ifs with a b
  · exact ⟨fun h => (by cases h), fun h => absurd a (key h)⟩
  · exact ⟨fun _ => b, fun _ => rfl⟩
  · exact ⟨fun h => (by cases h), fun h => absurd h b⟩

/-- type word -/
noncomputable def tw (π : Equiv.Perm (Fin n)) : List Ty := (List.range' 1 n).map (τ π)

lemma tw_eq {π ρ : Equiv.Perm (Fin n)} (h : tw π = tw ρ) (x : ℕ) (h1 : 1 ≤ x) (h2 : x ≤ n) :
    τ π x = τ ρ x := by
  exact (List.map_inj_left.1 h) x (by simp [List.mem_range'_1]; omega)

lemma desc_iff (π : Equiv.Perm (Fin n)) (k : Fin n) :
    (∃ j : Fin n, (j : ℕ) = k + 1 ∧ π j < π k) ↔ τ π ((π k : ℕ) + 1) = .D ∨
      (τ π ((π k : ℕ) + 1) = .M ∧ ∃ y, 1 ≤ y ∧ y ≤ n ∧ y < (π k : ℕ) + 1 ∧ τ π y = .M) := by
  constructor
  · rintro ⟨j, h1, h2⟩
    have hU : τ π ((π k : ℕ) + 1) ≠ .U := by
      rw [Ne, τ_U]
      rintro ⟨j', h3, h4⟩
      obtain rfl : j = j' := Fin.ext (by omega)
      exact absurd h2 (not_lt.2 h4.le)
    by_cases hM : τ π ((π k : ℕ) + 1) = .M
    · refine .inr ⟨hM, (π ⟨n - 1, by omega⟩ : ℕ) + 1, by omega, by omega, ?_, ?_⟩
      · have := (τ_M π k).1 hM ⟨n - 1, by omega⟩ (Fin.lt_def.2 (by simp; omega))
        have := Fin.lt_def.1 this; omega
      · rw [τ_M]; intro j hj; have := Fin.lt_def.1 hj; simp at this; omega
    · left; cases h : τ π ((π k : ℕ) + 1) <;> simp_all
  · have aux : (∃ j, k < j) → τ π ((π k : ℕ) + 1) ≠ .U →
        ∃ j : Fin n, (j : ℕ) = k + 1 ∧ π j < π k := by
      rintro ⟨j, hj⟩ hU
      have hj := Fin.lt_def.1 hj
      refine ⟨⟨k + 1, by omega⟩, rfl, ?_⟩
      rw [Ne, τ_U] at hU
      rcases lt_trichotomy (π ⟨k + 1, by omega⟩) (π k) with h | h | h
      · exact h
      · have := congrArg Fin.val (π.injective h); simp at this
      · exact absurd ⟨_, rfl, h⟩ hU
    rintro (hD | ⟨hM, y, y1, y2, y3, y4⟩)
    · apply aux _ (by simp [hD])
      by_contra hc
      have : τ π ((π k : ℕ) + 1) = .M := (τ_M π k).2 fun j hj => absurd ⟨j, hj⟩ hc
      rw [hD] at this; cases this
    · apply aux _ (by simp [hM])
      obtain ⟨m, rfl⟩ := (mem_rw π y).1 ((mem_rw' π y).2 ⟨y1, by omega⟩)
      refine ⟨m, ?_⟩
      by_contra hc
      rcases lt_or_eq_of_le (not_lt.1 hc) with h | h
      · have := Fin.lt_def.1 ((τ_M π m).1 y4 k h); omega
      · subst h; omega

lemma mem_destop (π : Equiv.Perm (Fin n)) (x : ℕ) : x ∈ Destop π ↔
    ∃ k j : Fin n, (j : ℕ) = k + 1 ∧ π j < π k ∧ x = (π k : ℕ) + 1 := by
  constructor
  · rintro ⟨i, h, h1, h2⟩; exact ⟨⟨i, by omega⟩, ⟨i + 1, h⟩, rfl, h1, h2⟩
  · rintro ⟨k, j, h1, h2, h3⟩
    obtain ⟨j, hj⟩ := j
    simp only at h1; subst h1
    exact ⟨k, hj, h2, h3⟩

lemma destop_sub {π ρ : Equiv.Perm (Fin n)} (h : tw π = tw ρ) : Destop π ⊆ Destop ρ := by
  intro x hx
  rw [mem_destop] at hx ⊢
  obtain ⟨k, j, h1, h2, rfl⟩ := hx
  have hd := (desc_iff π k).1 ⟨j, h1, h2⟩
  obtain ⟨m, hm⟩ := (mem_rw ρ ((π k : ℕ) + 1)).1 ((mem_rw' ρ _).2 ⟨by omega, by omega⟩)
  rw [hm] at hd
  rw [tw_eq h _ (by omega) (by omega)] at hd
  have hd' : τ ρ ((ρ m : ℕ) + 1) = .D ∨
      (τ ρ ((ρ m : ℕ) + 1) = .M ∧ ∃ y, 1 ≤ y ∧ y ≤ n ∧ y < (ρ m : ℕ) + 1 ∧ τ ρ y = .M) := by
    rcases hd with hd | ⟨hd, y, y1, y2, y3, y4⟩
    · exact .inl hd
    · exact .inr ⟨hd, y, y1, y2, y3, by rw [← tw_eq h y y1 y2]; exact y4⟩
  obtain ⟨j', a, b⟩ := (desc_iff ρ m).2 hd'
  exact ⟨m, j', a, b, hm⟩

lemma destop_eq {π ρ : Equiv.Perm (Fin n)} (h : tw π = tw ρ) : Destop π = Destop ρ :=
  Set.Subset.antisymm (destop_sub h) (destop_sub h.symm)

/-- the complement `n + 1 - π_i` -/
def co (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := π.trans Fin.revPerm

lemma co_apply (π : Equiv.Perm (Fin n)) (i : Fin n) : co π i = (π i).rev := rfl

lemma co_co (π : Equiv.Perm (Fin n)) : co (co π) = π := by ext i; simp [co_apply]

lemma co_lt (π : Equiv.Perm (Fin n)) (i j : Fin n) : co π i < co π j ↔ π j < π i := by
  simp [co_apply]

lemma destop_co_sub {π ρ : Equiv.Perm (Fin n)} (h : tw π = tw ρ) :
    Destop (co π) ⊆ Destop (co ρ) := by
  intro x hx
  rw [mem_destop] at hx ⊢
  obtain ⟨k, j, h1, h2, rfl⟩ := hx
  rw [co_lt] at h2
  have hd := (τ_U π k).2 ⟨j, h1, h2⟩
  obtain ⟨m, hm⟩ := (mem_rw ρ ((π k : ℕ) + 1)).1 ((mem_rw' ρ _).2 ⟨by omega, by omega⟩)
  rw [hm, tw_eq h _ (by omega) (by omega)] at hd
  obtain ⟨j', a, b⟩ := (τ_U ρ m).1 hd
  refine ⟨m, j', a, (co_lt _ _ _).2 b, ?_⟩
  have : π k = ρ m := Fin.ext (by omega)
  simp only [co_apply, this]

lemma destop_co_eq {π ρ : Equiv.Perm (Fin n)} (h : tw π = tw ρ) :
    Destop (co π) = Destop (co ρ) :=
  Set.Subset.antisymm (destop_co_sub h) (destop_co_sub h.symm)

def Avd (S : Sys) (π : Equiv.Perm (Fin n)) : Prop :=
  S.Q [0] (· ∈ List.flatten [rw' π]) (pos [rw' π]) (slot [rw' π])

lemma inS_rw (S : Sys) (π : Equiv.Perm (Fin n)) (hn : 0 < n) (w : List Ty) (hw : w.length = n) :
    InS S w 1 [0] [rw' π] ↔ Avd S π ∧ tw π = w := by
  have h1 : rw' π ≠ [] := by
    intro h; have := rw_length π; rw [h] at this; simp at this; omega
  unfold InS Avd tw τ
  rw [hw]
  simp only [List.length_singleton, List.mem_singleton, forall_eq, true_and, h1, ne_eq,
    not_false_eq_true]
  constructor
  · rintro ⟨-, a, b⟩; exact ⟨a, b⟩
  · rintro ⟨a, b⟩; exact ⟨by simpa using rw_perm π, a, b⟩

lemma rw_inj {π ρ : Equiv.Perm (Fin n)} (h : rw' π = rw' ρ) : π = ρ := by
  have := List.ofFn_injective h
  ext k
  have := congrFun this k.rev
  simpa using this

lemma rw_surj (l : List ℕ) (h : l.Perm (List.range' 1 n)) : ∃ π : Equiv.Perm (Fin n), rw' π = l := by
  have hl : l.length = n := by simpa using h.length_eq
  have hnd : l.Nodup := h.nodup_iff.2 List.nodup_range'
  have hb : ∀ i (hi : i < l.length), 1 ≤ l[i] ∧ l[i] < 1 + n := by
    intro i hi
    have := h.mem_iff.1 (List.getElem_mem hi)
    simpa [List.mem_range'_1] using this
  let f : Fin n → Fin n := fun k => ⟨l[(k.rev : ℕ)]'(by omega) - 1, by
    have := hb (k.rev : ℕ) (by omega); omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    have h1 := congrArg Fin.val hab
    simp only [f] at h1
    have ha := hb (a.rev : ℕ) (by omega)
    have hb' := hb (b.rev : ℕ) (by omega)
    have : l[(a.rev : ℕ)]'(by omega) = l[(b.rev : ℕ)]'(by omega) := by omega
    have := (hnd.getElem_inj_iff).1 this
    exact Fin.rev_injective (Fin.ext this)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), ?_⟩
  apply List.ext_getElem
  · rw [rw_length, hl]
  · intro i h1 h2
    have := hb i h2
    simp only [rw', List.getElem_ofFn, Equiv.ofBijective_apply, f, Fin.rev_rev]
    omega

open Classical in
lemma card_word (S : Sys) (hn : 0 < n) (w : List Ty) (hw : w.length = n) :
    (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun π => Avd S π ∧ tw π = w)).card : ℤ) = V S w [0] := by
  obtain ⟨F, h1, h2⟩ := count S w 1 [0]
  rw [← h2]
  congr 1
  refine Finset.card_bij (fun π _ => [rw' π]) ?_ ?_ ?_
  · intro π hπ
    rw [h1, inS_rw S π hn w hw]; simpa using hπ
  · intro a _ b _ h
    exact rw_inj (by simpa using h)
  · intro T hT
    have hI := (h1 T).1 hT
    obtain ⟨l, rfl⟩ := List.length_eq_one_iff.1 (by simpa using hI.1)
    obtain ⟨π, rfl⟩ := rw_surj (n := n) l (by have := hI.2.2.1; rw [hw] at this; simpa using this)
    exact ⟨π, by simpa using (inS_rw S π hn w hw).1 hI, rfl⟩

open Classical in
theorem card_types (g : List Ty → Prop) (hn : 0 < n) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => Avd sysA π ∧ g (tw π))).card =
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => Avd sysB π ∧ g (tw π))).card := by
  have key : ∀ S : Sys,
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => Avd S π ∧ g (tw π))).card =
      ∑ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).image tw,
        if g w then ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun π => Avd S π ∧ tw π = w)).card else 0 := by
    intro S
    rw [Finset.card_eq_sum_card_fiberwise (f := tw)
      (t := (Finset.univ : Finset (Equiv.Perm (Fin n))).image tw)
      (fun π _ => by simp)]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs with hg
    · congr 1; ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, c⟩
      · rintro ⟨a, c⟩; exact ⟨⟨a, by rw [c]; exact hg⟩, c⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro π hπ rfl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      exact hg hπ.2
  rw [key, key]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨π, -, rfl⟩ := Finset.mem_image.1 hw
  have hl : (tw π).length = n := by simp [tw]
  have := (card_word sysA hn (tw π) hl).trans ((V_eq _).trans (card_word sysB hn (tw π) hl).symm)
  split_ifs
  · exact_mod_cast this
  · rfl

lemma avdA (π : Equiv.Perm (Fin n)) : Avd sysA π ↔ ¬ ∃ b c a d : Fin n, b < c ∧ c < a ∧ a < d ∧
    π a < π b ∧ π b < π c ∧ π c < π d := by
  simp only [Avd, sysA, QA, List.flatten_singleton]
  constructor
  · rintro ⟨h, -, -⟩ ⟨b, c, a, d, h1, h2, h3, h4, h5, h6⟩
    simp only [Fin.lt_def] at *
    exact h _ _ _ _ ((mem_rw π _).2 ⟨d, rfl⟩) ((mem_rw π _).2 ⟨a, rfl⟩) ((mem_rw π _).2 ⟨c, rfl⟩)
      ((mem_rw π _).2 ⟨b, rfl⟩) (by rw [pos_rw, pos_rw]; omega) (by rw [pos_rw, pos_rw]; omega)
      (by rw [pos_rw, pos_rw]; omega) (by omega) (by omega) (by omega)
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro d a c b hd ha hc hb h1 h2 h3 h4 h5 h6
      obtain ⟨d, rfl⟩ := (mem_rw π _).1 hd; obtain ⟨a, rfl⟩ := (mem_rw π _).1 ha
      obtain ⟨c, rfl⟩ := (mem_rw π _).1 hc; obtain ⟨b, rfl⟩ := (mem_rw π _).1 hb
      rw [pos_rw, pos_rw] at h1 h2 h3
      exact h ⟨b, c, a, d, by simp only [Fin.lt_def]; omega⟩
    · intro d c b hd hc hb h1
      obtain ⟨d, rfl⟩ := (mem_rw π _).1 hd; obtain ⟨c, rfl⟩ := (mem_rw π _).1 hc
      rw [slot_rw, slot_rw] at h1; omega
    · intro d c hd hc h1
      obtain ⟨d, rfl⟩ := (mem_rw π _).1 hd; obtain ⟨c, rfl⟩ := (mem_rw π _).1 hc
      rw [slot_rw, slot_rw] at h1; omega

lemma avdB (π : Equiv.Perm (Fin n)) : Avd sysB π ↔ ¬ ∃ c a b d : Fin n, c < a ∧ a < b ∧ b < d ∧
    π a < π b ∧ π b < π c ∧ π c < π d := by
  simp only [Avd, sysB, QB, List.flatten_singleton]
  constructor
  · rintro ⟨h, -, -⟩ ⟨c, a, b, d, h1, h2, h3, h4, h5, h6⟩
    simp only [Fin.lt_def] at *
    exact h _ _ _ _ ((mem_rw π _).2 ⟨d, rfl⟩) ((mem_rw π _).2 ⟨b, rfl⟩) ((mem_rw π _).2 ⟨a, rfl⟩)
      ((mem_rw π _).2 ⟨c, rfl⟩) (by rw [pos_rw, pos_rw]; omega) (by rw [pos_rw, pos_rw]; omega)
      (by rw [pos_rw, pos_rw]; omega) (by omega) (by omega) (by omega)
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro d b a c hd hb ha hc h1 h2 h3 h4 h5 h6
      obtain ⟨d, rfl⟩ := (mem_rw π _).1 hd; obtain ⟨a, rfl⟩ := (mem_rw π _).1 ha
      obtain ⟨c, rfl⟩ := (mem_rw π _).1 hc; obtain ⟨b, rfl⟩ := (mem_rw π _).1 hb
      rw [pos_rw, pos_rw] at h1 h2 h3
      exact h ⟨c, a, b, d, by simp only [Fin.lt_def]; omega⟩
    · intro d b c hd hb hc h0 h1
      obtain ⟨b, rfl⟩ := (mem_rw π _).1 hb; obtain ⟨c, rfl⟩ := (mem_rw π _).1 hc
      rw [slot_rw, slot_rw] at h1; omega
    · intro d c hd hc h1
      obtain ⟨d, rfl⟩ := (mem_rw π _).1 hd; obtain ⟨c, rfl⟩ := (mem_rw π _).1 hc
      rw [slot_rw, slot_rw] at h1; omega

lemma contains_iff (σ : Fin 4 → ℕ) (π : Equiv.Perm (Fin n)) : Contains σ π ↔
    ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧
      ∀ x y, σ x < σ y ↔ π (![i, j, k, l] x) < π (![i, j, k, l] y) := by
  constructor
  · rintro ⟨f, hf, h⟩
    refine ⟨f 0, f 1, f 2, f 3, hf (by decide), hf (by decide), hf (by decide), ?_⟩
    have : ![f 0, f 1, f 2, f 3] = f := by ext x; fin_cases x <;> rfl
    rw [this]; exact h
  · rintro ⟨i, j, k, l, h1, h2, h3, h⟩
    refine ⟨_, ?_, h⟩
    rw [Fin.strictMono_iff_lt_succ]
    intro x; fin_cases x <;> simpa

lemma c2314 (π : Equiv.Perm (Fin n)) : ¬ Contains ![2, 3, 1, 4] π ↔ Avd sysA π := by
  rw [avdA, contains_iff]
  apply not_congr
  refine exists_congr fun i => exists_congr fun j => exists_congr fun k => exists_congr fun l => ?_
  simp [Fin.forall_fin_succ]
  simp only [Fin.lt_def]
  omega

lemma c3124 (π : Equiv.Perm (Fin n)) : ¬ Contains ![3, 1, 2, 4] π ↔ Avd sysB π := by
  rw [avdB, contains_iff]
  apply not_congr
  refine exists_congr fun i => exists_congr fun j => exists_congr fun k => exists_congr fun l => ?_
  simp [Fin.forall_fin_succ]
  simp only [Fin.lt_def]
  omega

lemma c2431 (π : Equiv.Perm (Fin n)) : ¬ Contains ![2, 4, 3, 1] π ↔ Avd sysB (co π) := by
  rw [avdB, contains_iff]
  apply not_congr
  refine exists_congr fun i => exists_congr fun j => exists_congr fun k => exists_congr fun l => ?_
  simp only [co_lt]
  simp [Fin.forall_fin_succ]
  simp only [Fin.lt_def]
  omega

lemma c3241 (π : Equiv.Perm (Fin n)) : ¬ Contains ![3, 2, 4, 1] π ↔ Avd sysA (co π) := by
  rw [avdA, contains_iff]
  apply not_congr
  refine exists_congr fun i => exists_congr fun j => exists_congr fun k => exists_congr fun l => ?_
  simp only [co_lt]
  simp [Fin.forall_fin_succ]
  simp only [Fin.lt_def]
  omega

open Classical in
lemma final1 (S : Set ℕ) (hn : 0 < n) :
    Nat.card {π : Equiv.Perm (Fin n) // Avd sysA π ∧ Destop π = S} =
    Nat.card {π : Equiv.Perm (Fin n) // Avd sysB π ∧ Destop π = S} := by
  have hg : ∀ π : Equiv.Perm (Fin n), Destop π = S ↔
      (fun w => ∃ ρ : Equiv.Perm (Fin n), tw ρ = w ∧ Destop ρ = S) (tw π) := by
    intro π
    exact ⟨fun h => ⟨π, rfl, h⟩, fun ⟨ρ, h1, h2⟩ => by rw [← destop_eq h1]; exact h2⟩
  have := card_types (n := n) (fun w => ∃ ρ : Equiv.Perm (Fin n), tw ρ = w ∧ Destop ρ = S) hn
  simp only [← hg] at this
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype]
  exact this

open Classical in
lemma final2 (S : Set ℕ) (hn : 0 < n) :
    Nat.card {π : Equiv.Perm (Fin n) // Avd sysB (co π) ∧ Destop π = S} =
    Nat.card {π : Equiv.Perm (Fin n) // Avd sysA (co π) ∧ Destop π = S} := by
  have hg : ∀ π : Equiv.Perm (Fin n), Destop (co π) = S ↔
      (fun w => ∃ ρ : Equiv.Perm (Fin n), tw ρ = w ∧ Destop (co ρ) = S) (tw π) := by
    intro π
    exact ⟨fun h => ⟨π, rfl, h⟩, fun ⟨ρ, h1, h2⟩ => by rw [← destop_co_eq h1]; exact h2⟩
  have := card_types (n := n) (fun w => ∃ ρ : Equiv.Perm (Fin n), tw ρ = w ∧ Destop (co ρ) = S) hn
  simp only [← hg] at this
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := ⟨co, co, co_co, co_co⟩
  have t : ∀ T : Sys, Nat.card {π : Equiv.Perm (Fin n) // Avd T (co π) ∧ Destop π = S} =
      Nat.card {π : Equiv.Perm (Fin n) // Avd T π ∧ Destop (co π) = S} := by
    intro T
    refine Nat.card_congr (e.subtypeEquiv fun π => ?_)
    change _ ↔ Avd T (co π) ∧ Destop (co (co π)) = S
    rw [co_co]
  rw [t, t, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype]
  exact this.symm

end perm

lemma contains_zero (σ : Fin 4 → ℕ) (π : Equiv.Perm (Fin 0)) : ¬ Contains σ π := by
  rintro ⟨f, -, -⟩; exact (f 0).elim0

/-- Both remaining equivalences hold. -/
theorem solution : statement := by
  constructor
  · intro n S
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [contains_zero, not_false_eq_true, true_and]
    · simp only [c2314, c3124]; exact final1 S hn
  · intro n S
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [contains_zero, not_false_eq_true, true_and]
    · simp only [c2431, c3241]; exact final2 S hn

end Problems.A2610_30975_01
