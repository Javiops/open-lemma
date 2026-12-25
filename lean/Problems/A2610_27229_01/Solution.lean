import Problems.A2610_27229_01.Statement

namespace Problems.A2610_27229_01

open Filter Topology unitInterval

/-- The full tent map on `[0,1]`. -/
noncomputable def tent (t : I) : I :=
  ⟨1 - |2 * (t : ℝ) - 1|, by
    have h0 := t.2.1
    have h1 := t.2.2
    constructor
    · have : |2 * (t : ℝ) - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    · have := abs_nonneg (2 * (t : ℝ) - 1)
      linarith⟩

lemma continuous_tent : Continuous tent := by
  unfold tent
  fun_prop

/-- The one-sided shift on binary sequences. -/
def shift (a : ℕ → Bool) : ℕ → Bool := fun n => a (n + 1)

/-- Binary digits of the point with tent itinerary `a`: partial parities of `a`. -/
def dig (a : ℕ → Bool) : ℕ → Bool
  | 0 => a 0
  | n + 1 => xor (dig a n) (a (n + 1))

/-- A Boolean as a binary digit. -/
def toFin (b : Bool) : Fin 2 := if b then 1 else 0

/-- The real number with binary digits `d`. -/
noncomputable def val (d : ℕ → Bool) : ℝ := Real.ofDigits (fun n => toFin (d n))

lemma val_step (d : ℕ → Bool) :
    val d = (if d 0 then 1 / 2 else 0) + val (fun n => d (n + 1)) / 2 := by
  unfold val
  rw [Real.ofDigits_eq_sum_add_ofDigits _ 1]
  cases h : d 0 <;> simp [Real.ofDigitsTerm, toFin, h] <;> ring

lemma val_not (d : ℕ → Bool) : val (fun n => !(d n)) = 1 - val d := by
  have h1 : val (fun _ => true) = 1 := by
    have h := val_step (fun _ => true)
    simp only [ite_true] at h
    linarith
  rw [← h1, eq_sub_iff_add_eq]
  unfold val Real.ofDigits
  rw [← Summable.tsum_add Real.summable_ofDigitsTerm Real.summable_ofDigitsTerm]
  congr 1
  funext n
  cases h : d n <;> simp [Real.ofDigitsTerm, toFin, h]

lemma dig_succ (a : ℕ → Bool) (n : ℕ) : dig a (n + 1) = xor (a 0) (dig (shift a) n) := by
  induction n with
  | zero => simp [dig, shift]
  | succ n ih =>
    rw [dig, ih]
    simp [dig, shift]

/-- The point of `[0,1]` with tent itinerary `a`. -/
noncomputable def pt (a : ℕ → Bool) : I :=
  ⟨val (dig a), Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

lemma pt_step (a : ℕ → Bool) :
    (pt a : ℝ) = if a 0 then 1 - (pt (shift a) : ℝ) / 2 else (pt (shift a) : ℝ) / 2 := by
  change val (dig a) = if a 0 then 1 - val (dig (shift a)) / 2 else val (dig (shift a)) / 2
  rw [val_step]
  have h : (fun n => dig a (n + 1)) = fun n => xor (a 0) (dig (shift a) n) :=
    funext (dig_succ a)
  rw [h]
  cases h0 : a 0
  · simp [dig, h0]
  · simp only [dig, h0, ite_true, Bool.true_xor]
    rw [val_not]
    ring

lemma tent_pt (a : ℕ → Bool) : tent (pt a) = pt (shift a) := by
  apply Subtype.ext
  change 1 - |2 * (pt a : ℝ) - 1| = pt (shift a)
  have h := pt_step a
  have h0 := (pt (shift a)).2.1
  have h1 := (pt (shift a)).2.2
  cases ha : a 0
  · simp only [ha, Bool.false_eq_true, ite_false] at h
    rw [h, abs_of_nonpos (by linarith)]
    ring
  · simp only [ha, ite_true] at h
    rw [h, abs_of_nonneg (by linarith)]
    ring

lemma continuous_dig (n : ℕ) : Continuous (fun a : ℕ → Bool => dig a n) := by
  induction n with
  | zero => exact continuous_apply 0
  | succ n ih =>
    have h : Continuous (fun p : Bool × Bool => xor p.1 p.2) := continuous_of_discreteTopology
    exact h.comp (ih.prodMk (continuous_apply (n + 1)))

lemma continuous_pt : Continuous pt := by
  apply Continuous.subtype_mk
  apply Real.continuous_ofDigits.comp
  apply continuous_pi
  intro n
  exact (continuous_of_discreteTopology (f := toFin)).comp (continuous_dig n)

lemma pt_surj (t : I) : ∃ a, pt a = t := by
  obtain ⟨d, -, hd⟩ := Real.ofDigits_SurjOn (b := 2) (by norm_num) t.2
  let e : ℕ → Bool := fun n => decide (d n = 1)
  let a : ℕ → Bool := fun n => Nat.casesOn n (e 0) (fun m => xor (e m) (e (m + 1)))
  have hdig : ∀ n, dig a n = e n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [dig, ih]
      change xor (e n) (xor (e n) (e (n + 1))) = _
      simp
  refine ⟨a, Subtype.ext ?_⟩
  change Real.ofDigits (fun n => toFin (dig a n)) = t
  rw [← hd]
  congr 1
  funext n
  rw [hdig]
  have key : ∀ x : Fin 2, toFin (decide (x = 1)) = x := by decide
  exact key (d n)

/-- Bitwise complement. -/
def compl (a : ℕ → Bool) : ℕ → Bool := fun n => !(a n)

/-- The coding map of the Cantor set `A`. -/
noncomputable def code (a : ℕ → Bool) : I × I := (pt a, pt (compl a))

/-- The Cournot map of the counterexample, `F(x,y) = (T(y), x)`. -/
noncomputable def F : I × I → I × I := cournot id tent

lemma continuous_F : Continuous F :=
  (continuous_tent.comp continuous_snd).prodMk continuous_fst

lemma continuous_compl : Continuous compl :=
  continuous_pi fun n => (continuous_of_discreteTopology (f := not)).comp (continuous_apply n)

lemma continuous_code : Continuous code :=
  continuous_pt.prodMk (continuous_pt.comp continuous_compl)

lemma F_two_code (a : ℕ → Bool) : F^[2] (code a) = code (shift a) := by
  change (tent (pt a), tent (pt (compl a))) = _
  rw [tent_pt, tent_pt]
  rfl

lemma F_iter_code (a : ℕ → Bool) (n : ℕ) : (F^[2])^[n] (code a) = code (shift^[n] a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply (F^[2]), F_two_code, ih, Function.iterate_succ_apply shift]

lemma shift_iter (a : ℕ → Bool) (n k : ℕ) : shift^[n] a k = a (n + k) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    change a (n + k + 1) = _
    congr 1
    omega

/-- A binary sequence whose shift orbit accumulates at every binary sequence. -/
def dens (k : ℕ) : Bool := (Nat.unpair (Nat.log 2 k)).1.testBit (k - 2 ^ Nat.log 2 k)

lemma dens_apply (w r j : ℕ) (hj : j < 2 ^ Nat.pair w r) :
    dens (2 ^ Nat.pair w r + j) = w.testBit j := by
  have h : Nat.log 2 (2 ^ Nat.pair w r + j) = Nat.pair w r := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · omega
    · rw [pow_succ]; omega
  unfold dens
  rw [h]
  simp

lemma dens_cluster (b : ℕ → Bool) :
    MapClusterPt b atTop (fun n => shift^[n] dens) := by
  let w : ℕ → ℕ := fun k => Nat.ofBits (fun i : Fin k => b i)
  let N : ℕ → ℕ := fun k => 2 ^ Nat.pair (w k) k
  have hN : ∀ k, k < N k := fun k =>
    lt_of_le_of_lt (Nat.right_le_pair (w k) k) Nat.lt_two_pow_self
  have hNt : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun k => (hN k).le) tendsto_id
  have ht : Tendsto (fun k => shift^[N k] dens) atTop (𝓝 b) := by
    rw [tendsto_pi_nhds]
    intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop j] with k hk
    rw [shift_iter, dens_apply _ _ _ (hk.trans (hN k))]
    simp [w, Nat.testBit_ofBits_lt, hk]
  exact MapClusterPt.of_comp hNt ht.mapClusterPt

/-- The starting point of the counterexample. -/
noncomputable def z0 : I × I := code dens

lemma mem_A (b : ℕ → Bool) : code b ∈ omegaSet (F^[2]) z0 := by
  have h := (dens_cluster b).continuousAt_comp continuous_code.continuousAt
  change MapClusterPt _ _ _
  convert h using 2 with n
  exact F_iter_code dens n

lemma mem_B (b : ℕ → Bool) : F (code b) ∈ omegaSet (F^[2]) (F z0) := by
  have h := (mem_A b : MapClusterPt _ _ _).continuousAt_comp continuous_F.continuousAt
  change MapClusterPt _ _ _
  convert h using 2 with n
  simp only [Function.comp]
  rw [← Function.iterate_mul, ← Function.iterate_succ_apply, Function.iterate_succ_apply']

lemma A_sub (b : ℕ → Bool) : code b ∈ omegaSet F z0 := by
  have h : MapClusterPt _ _ _ := mem_A b
  have ht : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
  apply MapClusterPt.of_comp ht
  convert h using 2 with n
  simp only [Function.comp]
  rw [Function.iterate_mul]

lemma B_sub (b : ℕ → Bool) : F (code b) ∈ omegaSet F z0 := by
  have h : MapClusterPt _ _ _ := mem_B b
  have ht : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
  apply MapClusterPt.of_comp ht
  convert h using 2 with n
  simp only [Function.comp]
  rw [Function.iterate_succ_apply, Function.iterate_mul]

lemma orbit_mem (a : ℕ → Bool) (n : ℕ) :
    F^[n] (code a) ∈ Set.range code ∪ F '' Set.range code := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · left
    rw [Function.iterate_mul, F_iter_code]
    exact ⟨_, rfl⟩
  · right
    rw [Function.iterate_succ_apply', Function.iterate_mul, F_iter_code]
    exact ⟨_, ⟨_, rfl⟩, rfl⟩

lemma omega_sub : omegaSet F z0 ⊆ Set.range code ∪ F '' Set.range code := by
  intro w hw
  have hK : IsClosed (Set.range code ∪ F '' Set.range code) :=
    ((isCompact_range continuous_code).union
      ((isCompact_range continuous_code).image continuous_F)).isClosed
  by_contra hn
  have h1 : ∃ᶠ n in atTop, F^[n] z0 ∈ (Set.range code ∪ F '' Set.range code)ᶜ :=
    (mapClusterPt_iff_frequently.1 hw) _ (hK.isOpen_compl.mem_nhds hn)
  obtain ⟨n, hn⟩ := h1.exists
  exact hn (orbit_mem dens n)

/-- The two open pieces separating `ω_F(z)`. -/
def U : Set (I × I) := {p | (p.1 : ℝ) < 9 / 32 ∧ (p.2 : ℝ) < 13 / 32}

/-- See `U`. -/
def V : Set (I × I) := {p | (9 / 32 : ℝ) < p.1 ∨ (13 / 32 : ℝ) < p.2}

lemma sep_real (a : ℕ → Bool) (x y t : ℝ) (hx : x = pt a) (hy : y = pt (compl a))
    (ht : t = pt (shift (compl a))) :
    ((x < 9/32 ∧ y < 13/32) ∨ (9/32 < x ∨ 13/32 < y)) ∧
    ((t < 9/32 ∧ x < 13/32) ∨ (9/32 < t ∨ 13/32 < x)) := by
  have x0 := pt_step a
  have x1 := pt_step (shift a)
  have x2 := pt_step (shift (shift a))
  have x3 := pt_step (shift (shift (shift a)))
  have y0 := pt_step (compl a)
  have y1 := pt_step (shift (compl a))
  have y2 := pt_step (shift (shift (compl a)))
  have y3 := pt_step (shift (shift (shift (compl a))))
  have bx := (pt (shift (shift (shift (shift a))))).2
  have by' := (pt (shift (shift (shift (shift (compl a)))))).2
  obtain ⟨bx0, bx1⟩ := bx
  obtain ⟨by0, by1⟩ := by'
  rw [← hx] at x0
  rw [← hy] at y0
  rw [← ht] at y0 y1
  simp only [shift, compl] at x0 x1 x2 x3 y0 y1 y2 y3 bx0 bx1 by0 by1
  cases h0 : a 0 <;> cases h1 : a (0 + 1) <;> cases h2 : a (0 + 1 + 1) <;>
    cases h3 : a (0 + 1 + 1 + 1) <;>
    simp only [h0, h1, h2, h3, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
      at x0 x1 x2 x3 y0 y1 y2 y3 <;>
    constructor <;>
    first
      | (left; constructor <;> linarith)
      | (right; left; linarith)
      | (right; right; linarith)

lemma cover : omegaSet F z0 ⊆ U ∪ V := by
  intro w hw
  rcases omega_sub hw with ⟨a, rfl⟩ | ⟨_, ⟨a, rfl⟩, rfl⟩
  · exact (sep_real a _ _ _ rfl rfl rfl).1
  · have h := (sep_real a _ _ _ rfl rfl rfl).2
    rw [← tent_pt] at h
    exact h

lemma isOpen_U : IsOpen U :=
  (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)

lemma isOpen_V : IsOpen V := by
  have h1 : IsOpen {p : I × I | (9 / 32 : ℝ) < p.1} :=
    isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)
  have h2 : IsOpen {p : I × I | (13 / 32 : ℝ) < p.2} :=
    isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
  exact h1.union h2

lemma pt_zero : (pt (fun _ => false) : ℝ) = 0 := by
  have h := pt_step (fun _ => false)
  have e : shift (fun _ => false) = fun _ => false := rfl
  rw [e] at h
  simp only [Bool.false_eq_true, ite_false] at h
  linarith

lemma pt_one : (pt (fun _ => true) : ℝ) = 2 / 3 := by
  have h := pt_step (fun _ => true)
  have e : shift (fun _ => true) = fun _ => true := rfl
  rw [e] at h
  simp only [ite_true] at h
  linarith

lemma common : code (fun _ => true) = F (code (fun _ => false)) := by
  have e : compl (fun _ => true) = fun _ => false := rfl
  have e' : compl (fun _ => false) = fun _ => true := rfl
  change (pt _, pt (compl _)) = (tent (pt (compl _)), pt _)
  rw [e, e', tent_pt]
  rfl

lemma not_connected : ¬ IsConnected (omegaSet F z0) := by
  intro h
  obtain ⟨p, -, hpU, hpV⟩ := h.isPreconnected U V isOpen_U isOpen_V cover
    (by
      let a : ℕ → Bool := fun n => decide (n ≠ 0)
      refine ⟨F (code a), B_sub a, ?_⟩
      have s1 : shift a = fun _ => true := by funext n; simp [shift, a]
      have s2 : shift (compl a) = fun _ => false := by funext n; simp [shift, compl, a]
      have h1 := pt_step a
      rw [s1, pt_one] at h1
      have a0 : a 0 = false := rfl
      simp only [a0, Bool.false_eq_true, ite_false] at h1
      change (tent (pt (compl a)) : ℝ) < 9 / 32 ∧ (pt a : ℝ) < 13 / 32
      rw [tent_pt, s2, pt_zero, h1]
      norm_num)
    ⟨code (fun _ => true), A_sub _, Or.inl (by
      change (9 / 32 : ℝ) < pt (fun _ => true)
      rw [pt_one]; norm_num)⟩
  obtain ⟨h1, h2⟩ := hpU
  rcases hpV with h3 | h3
  · exact lt_asymm h1 h3
  · exact lt_asymm h2 h3

/-- The conjecture is false: `f₁ = id`, `f₂` the tent map, `z = z0`. -/
theorem solution : ¬ statement := by
  intro H
  apply not_connected
  refine (H id tent continuous_id continuous_tent z0).2 ⟨⟨?_, ?_⟩, ?_⟩
  · have : Prod.fst '' omegaSet (cournot id tent) z0 = Set.univ := by
      apply Set.eq_univ_of_forall
      intro t
      obtain ⟨a, rfl⟩ := pt_surj t
      exact ⟨code a, A_sub a, rfl⟩
    rw [this]
    exact isConnected_univ
  · have : Prod.snd '' omegaSet (cournot id tent) z0 = Set.univ := by
      apply Set.eq_univ_of_forall
      intro t
      obtain ⟨a, rfl⟩ := pt_surj t
      exact ⟨F (code a), B_sub a, rfl⟩
    rw [this]
    exact isConnected_univ
  · refine ⟨code (fun _ => true), mem_A _, ?_⟩
    rw [common]
    exact mem_B _

end Problems.A2610_27229_01
