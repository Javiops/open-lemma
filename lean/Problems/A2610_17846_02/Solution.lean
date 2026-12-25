import Problems.A2610_17846_02.Statement

set_option linter.unusedSectionVars false

namespace Problems.A2610_17846_02

universe u v w w'

/-- The universe of the dominating net in `OrderTendsto` does not matter. -/
theorem OrderTendsto.of_any_universe {X : Type u} [Lattice X] [AddCommGroup X] {ι : Type w}
    [Preorder ι] (x : ι → X) (a : X) (κ : Type w') [Preorder κ] [IsDirected κ (· ≤ ·)]
    [Nonempty κ] (z : κ → X) (hz : Antitone z) (h0 : IsGLB (Set.range z) 0)
    (h : ∀ β : κ, ∃ α₀ : ι, ∀ α, α₀ ≤ α → |x α - a| ≤ z β) : OrderTendsto x a := by
  refine ⟨(Set.range z)ᵒᵈ, inferInstance, ⟨?_⟩, ?_, fun p => (OrderDual.ofDual p).1, ?_, ?_, ?_⟩
  · rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
    exact ⟨OrderDual.toDual ⟨z k, k, rfl⟩, hz hi, hz hj⟩
  · exact ⟨OrderDual.toDual ⟨z (Classical.arbitrary κ), _, rfl⟩⟩
  · intro p q hpq
    exact hpq
  · convert h0 using 1
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact (OrderDual.ofDual p).2
    · intro hy
      exact ⟨OrderDual.toDual ⟨y, hy⟩, rfl⟩
  · rintro ⟨_, i, rfl⟩
    exact h i

/-- The product of two directed preorders is directed. -/
theorem isDirected_prod (α : Type w) (β : Type w') [Preorder α] [Preorder β]
    [IsDirected α (· ≤ ·)] [IsDirected β (· ≤ ·)] : IsDirected (α × β) (· ≤ ·) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨c, h1, h2⟩ := exists_ge_ge a.1 b.1
  obtain ⟨d, h3, h4⟩ := exists_ge_ge a.2 b.2
  exact ⟨(c, d), ⟨h1, h3⟩, ⟨h2, h4⟩⟩

section

variable {X : Type u} [Lattice X] [AddCommGroup X] [IsOrderedAddMonoid X]

theorem abs_le_of {a b : X} (h1 : -b ≤ a) (h2 : a ≤ b) : |a| ≤ b :=
  sup_le h2 (neg_le.1 h1)

/-- Uniqueness of order limits. -/
theorem OrderTendsto.unique {ι : Type w} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    {x : ι → X} {a b : X} (ha : OrderTendsto x a) (hb : OrderTendsto x b) : a = b := by
  obtain ⟨κ, _, _, _, z, hz, z0, h⟩ := ha
  obtain ⟨κ', _, _, _, z', hz', z0', h'⟩ := hb
  have key : ∀ i j, |a - b| ≤ z i + z' j := by
    intro i j
    obtain ⟨p, hp⟩ := h i
    obtain ⟨q, hq⟩ := h' j
    obtain ⟨r, hr, hr'⟩ := exists_ge_ge p q
    calc |a - b| = |(x r - b) - (x r - a)| := by congr 1; abel
      _ ≤ |x r - b| + |x r - a| := by
        rw [sub_eq_add_neg]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg]
      _ ≤ z' j + z i := add_le_add (hq r hr') (hp r hr)
      _ = _ := add_comm _ _
  have h1 : ∀ i, |a - b| ≤ z i := by
    intro i
    have : |a - b| - z i ≤ 0 := by
      refine z0'.2 ?_
      rintro _ ⟨j, rfl⟩
      exact sub_le_iff_le_add'.2 (key i j)
    exact sub_nonpos.1 this
  have h2 : |a - b| ≤ 0 := z0.2 (by rintro _ ⟨i, rfl⟩; exact h1 i)
  have h3 : a - b ≤ 0 := (le_abs_self _).trans h2
  have h4 : -(a - b) ≤ 0 := (neg_le_abs _).trans h2
  exact sub_eq_zero.1 (le_antisymm h3 (neg_nonpos.1 h4))

/-- Order limits are additive. -/
theorem OrderTendsto.add {ι : Type w} [Preorder ι] [IsDirected ι (· ≤ ·)]
    {x y : ι → X} {a b : X} (ha : OrderTendsto x a) (hb : OrderTendsto y b) :
    OrderTendsto (fun i => x i + y i) (a + b) := by
  obtain ⟨κ, _, _, _, z, hz, z0, h⟩ := ha
  obtain ⟨κ', _, _, _, z', hz', z0', h'⟩ := hb
  refine ⟨κ × κ', inferInstance, isDirected_prod _ _, inferInstance, fun p => z p.1 + z' p.2,
    fun p q hpq => add_le_add (hz hpq.1) (hz' hpq.2), ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact add_nonneg (z0.1 ⟨_, rfl⟩) (z0'.1 ⟨_, rfl⟩)
  · intro l hl
    refine z0.2 ?_
    rintro _ ⟨i, rfl⟩
    have : l - z i ≤ 0 := by
      refine z0'.2 ?_
      rintro _ ⟨j, rfl⟩
      exact sub_le_iff_le_add'.2 (hl ⟨(i, j), rfl⟩)
    exact sub_nonpos.1 this
  · rintro ⟨i, j⟩
    obtain ⟨p, hp⟩ := h i
    obtain ⟨q, hq⟩ := h' j
    obtain ⟨r, hr, hr'⟩ := exists_ge_ge p q
    refine ⟨r, fun s hs => ?_⟩
    calc |x s + y s - (a + b)| = |(x s - a) + (y s - b)| := by congr 1; abel
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add (hp s (hr.trans hs)) (hq s (hr'.trans hs))

theorem inf_add_le {a b c : X} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b) ⊓ c ≤ a ⊓ c + b ⊓ c := by
  rw [← sub_le_iff_le_add']
  refine le_inf ?_ ?_
  · rw [sub_le_iff_le_add', inf_add]
    exact le_inf inf_le_left (inf_le_right.trans (le_add_of_nonneg_right hb))
  · rw [sub_le_iff_le_add']
    exact inf_le_right.trans (le_add_of_nonneg_left (le_inf ha hc))

theorem inf_add_eq_of_disj {a b c : X} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : b ⊓ c = 0) : (a + b) ⊓ c = a ⊓ c := by
  apply le_antisymm
  · simpa [h] using inf_add_le ha hb hc
  · exact inf_le_inf_right _ (le_add_of_nonneg_right hb)

theorem nsmul_disj {a b : X} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ⊓ b = 0) (n : ℕ) :
    (n • a) ⊓ b = 0 := by
  induction n with
  | zero => simpa using hb
  | succ n ih =>
    rw [succ_nsmul, inf_add_eq_of_disj (nsmul_nonneg ha n) ha hb h, ih]

end

section

variable {X : Type u} [Lattice X] [AddCommGroup X] [IsOrderedAddMonoid X] [Module ℝ X]
  [PosSMulMono ℝ X]

theorem RieszArchimedean.eq_zero (hX : RieszArchimedean X) {q z : X} (hq : 0 ≤ q)
    (hz : 0 ≤ z) (h : ∀ n : ℕ, n • q ≤ z) : q = 0 := by
  refine le_antisymm ((hX z hz).2 ?_) hq
  rintro _ ⟨n, rfl⟩
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 := smul_le_smul_of_nonneg_left (h (n + 1)) (one_div_pos.2 hn).le
  have h2 : (1 / ((n : ℝ) + 1)) • ((n + 1) • q) = q := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    push_cast
    rw [one_div_mul_cancel hn.ne', one_smul]
  rwa [h2] at h1

theorem smul_mono_left {e : X} (he : 0 ≤ e) {s t : ℝ} (h : s ≤ t) : s • e ≤ t • e := by
  have := smul_nonneg (sub_nonneg.2 h) he
  rw [sub_smul] at this
  exact sub_nonneg.1 this

/-- `z` is the order limit of the increasing net `z ∧ np + z ∧ v`, `n ∈ ℕ`, `v ≥ 0`, `v ⊥ p`. -/
theorem split_tendsto (hX : RieszArchimedean X) {p z : X} (hp : 0 ≤ p) (hz : 0 ≤ z) :
    OrderTendsto (fun i : ℕ × {v : X // 0 ≤ v ∧ p ⊓ v = 0} => z ⊓ (i.1 • p) + z ⊓ i.2.1) z := by
  have dir : IsDirected {v : X // 0 ≤ v ∧ p ⊓ v = 0} (· ≤ ·) := by
    refine ⟨fun a b => ⟨⟨a.1 + b.1, add_nonneg a.2.1 b.2.1, ?_⟩, ?_, ?_⟩⟩
    · rw [inf_comm, inf_add_eq_of_disj a.2.1 b.2.1 hp (by rw [inf_comm]; exact b.2.2), inf_comm]
      exact a.2.2
    · exact le_add_of_nonneg_right (a := a.1) b.2.1
    · exact le_add_of_nonneg_left (a := b.1) a.2.1
  have ne : Nonempty {v : X // 0 ≤ v ∧ p ⊓ v = 0} := ⟨⟨0, le_rfl, by simpa using hp⟩⟩
  have mono : Monotone
      (fun i : ℕ × {v : X // 0 ≤ v ∧ p ⊓ v = 0} => z ⊓ (i.1 • p) + z ⊓ i.2.1) := by
    intro i j hij
    exact add_le_add (inf_le_inf_left _ (nsmul_le_nsmul_left hp hij.1))
      (inf_le_inf_left _ hij.2)
  have le : ∀ i : ℕ × {v : X // 0 ≤ v ∧ p ⊓ v = 0}, z ⊓ (i.1 • p) + z ⊓ i.2.1 ≤ z := by
    rintro ⟨n, v, hv, hpv⟩
    have hnp := nsmul_nonneg hp n
    have hd : (z ⊓ (n • p)) ⊓ (z ⊓ v) = 0 := by
      apply le_antisymm
      · rw [← nsmul_disj hp hv hpv n]
        exact inf_le_inf inf_le_right inf_le_right
      · exact le_inf (le_inf hz hnp) (le_inf hz hv)
    have := inf_add_sup (z ⊓ (n • p)) (z ⊓ v)
    rw [hd, zero_add] at this
    show z ⊓ (n • p) + z ⊓ v ≤ z
    rw [← this]
    exact sup_le inf_le_left inf_le_left
  refine ⟨ℕ × {v : X // 0 ≤ v ∧ p ⊓ v = 0}, inferInstance, isDirected_prod _ _, inferInstance,
    fun i => z - (z ⊓ (i.1 • p) + z ⊓ i.2.1), fun i j hij => sub_le_sub_left (mono hij) _,
    ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact sub_nonneg.2 (le i)
  · intro l hl
    -- replace `l` by `h = l⁺`
    set h : X := l ⊔ 0 with hh
    have h0 : 0 ≤ h := le_sup_right
    have hle : ∀ (n : ℕ) (v : X) (hv : 0 ≤ v ∧ p ⊓ v = 0), z ⊓ (n • p) + z ⊓ v ≤ z - h := by
      intro n v hv
      have h1 : h ≤ z - (z ⊓ (n • p) + z ⊓ v) :=
        sup_le (hl ⟨(n, ⟨v, hv⟩), rfl⟩) (sub_nonneg.2 (le (n, ⟨v, hv⟩)))
      exact le_sub_comm.1 h1
    have hq0 : 0 ≤ h ⊓ p := le_inf h0 hp
    have step1 : ∀ n : ℕ, n • (h ⊓ p) ≤ z := by
      intro n
      induction n with
      | zero => simpa using hz
      | succ n ih =>
        have h1 : n • (h ⊓ p) ≤ z ⊓ (n • p) := le_inf ih (nsmul_le_nsmul_right inf_le_right n)
        have h2 := hle n 0 ⟨le_rfl, by simpa using hp⟩
        rw [inf_eq_right.2 hz, add_zero] at h2
        rw [succ_nsmul]
        calc n • (h ⊓ p) + h ⊓ p ≤ (z - h) + h := add_le_add (h1.trans h2) inf_le_left
          _ = z := sub_add_cancel _ _
    have hq : h ⊓ p = 0 := hX.eq_zero hq0 hz step1
    have step2 : ∀ n : ℕ, n • h ≤ z := by
      intro n
      induction n with
      | zero => simpa using hz
      | succ n ih =>
        have h2 := hle 0 (n • h) ⟨nsmul_nonneg h0 n, by
          rw [inf_comm]; exact nsmul_disj h0 hp hq n⟩
        rw [zero_nsmul, inf_eq_right.2 hz, zero_add, inf_eq_right.2 ih] at h2
        rw [succ_nsmul]
        exact le_sub_iff_add_le.1 h2
    have : h = 0 := hX.eq_zero h0 hz step2
    rw [← this]
    exact le_sup_left
  · intro i
    refine ⟨i, fun j hij => ?_⟩
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (le j))]
    exact sub_le_sub_left (mono hij) _

variable {Y : Type v} [Lattice Y] [AddCommGroup Y] [IsOrderedAddMonoid Y]

/-- An order continuous orthogonally additive operator is a valuation on the positive cone. -/
theorem valuation (hX : RieszArchimedean X) {T : X → Y} (hT : OrthogonallyAdditive T)
    (hc : OrderContinuous T) {x y : X} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    T (x ⊔ y) + T (x ⊓ y) = T x + T y := by
  set p : X := x ⊔ y - y with hpdef
  set m : X := x ⊔ y - x with hmdef
  have hp : 0 ≤ p := sub_nonneg.2 le_sup_right
  have hm : 0 ≤ m := sub_nonneg.2 le_sup_left
  have e0 : x ⊓ y + x ⊔ y = x + y := inf_add_sup x y
  have hxp : x ⊓ y + p = x := by
    rw [hpdef, ← add_sub_assoc, e0]; abel
  have hym : x ⊓ y + m = y := by
    rw [hmdef, ← add_sub_assoc, e0]; abel
  have hmp : m ⊓ p = 0 := by
    have h1 : x ⊓ y + m ⊓ p = x ⊓ y := by
      rw [add_inf, hym, hxp, inf_comm]
    simpa using h1
  have hi : 0 ≤ x ⊓ y := le_inf hx hy
  have hs : 0 ≤ x ⊔ y := hx.trans le_sup_left
  let I := ℕ × {v : X // 0 ≤ v ∧ p ⊓ v = 0}
  have dir : IsDirected {v : X // 0 ≤ v ∧ p ⊓ v = 0} (· ≤ ·) := by
    refine ⟨fun a b => ⟨⟨a.1 + b.1, add_nonneg a.2.1 b.2.1, ?_⟩, ?_, ?_⟩⟩
    · rw [inf_comm, inf_add_eq_of_disj a.2.1 b.2.1 hp (by rw [inf_comm]; exact b.2.2), inf_comm]
      exact a.2.2
    · exact le_add_of_nonneg_right (a := a.1) b.2.1
    · exact le_add_of_nonneg_left (a := b.1) a.2.1
  have ne : Nonempty {v : X // 0 ≤ v ∧ p ⊓ v = 0} := ⟨⟨0, le_rfl, by simpa using hp⟩⟩
  have dirI : IsDirected I (· ≤ ·) := isDirected_prod _ _
  have neI : Nonempty I := inferInstance
  have lim : ∀ z : X, 0 ≤ z →
      OrderTendsto (fun i : I => T (z ⊓ (i.1 • p)) + T (z ⊓ i.2.1)) (T z) := by
    intro z hz
    have h1 := hc I _ z (split_tendsto hX hp hz)
    have h2 : (fun i : I => T (z ⊓ (i.1 • p) + z ⊓ i.2.1)) =
        fun i : I => T (z ⊓ (i.1 • p)) + T (z ⊓ i.2.1) := by
      funext i
      obtain ⟨n, v, hv, hpv⟩ := i
      have hnp := nsmul_nonneg hp n
      apply hT
      show |z ⊓ (n • p)| ⊓ |z ⊓ v| = 0
      rw [abs_of_nonneg (le_inf hz hnp), abs_of_nonneg (le_inf hz hv)]
      apply le_antisymm
      · rw [← nsmul_disj hp hv hpv n]
        exact inf_le_inf inf_le_right inf_le_right
      · exact le_inf (le_inf hz hnp) (le_inf hz hv)
    rw [h2] at h1
    exact h1
  have L := (lim _ hs).add (lim _ hi)
  have R := (lim _ hx).add (lim _ hy)
  refine L.unique ?_
  convert R using 1
  funext i
  obtain ⟨n, v, hv, hpv⟩ := i
  have hnp := nsmul_nonneg hp n
  have hmn : m ⊓ (n • p) = 0 := by
    rw [inf_comm]; exact nsmul_disj hp hm (by rw [inf_comm]; exact hmp) n
  have a1 : (x ⊔ y) ⊓ (n • p) = x ⊓ (n • p) := by
    have : x ⊔ y = x + m := by rw [hmdef]; abel
    rw [this, inf_add_eq_of_disj hx hm hnp hmn]
  have a2 : y ⊓ (n • p) = (x ⊓ y) ⊓ (n • p) := by
    conv_lhs => rw [← hym]
    rw [inf_add_eq_of_disj hi hm hnp hmn]
  have a3 : (x ⊔ y) ⊓ v = y ⊓ v := by
    have : x ⊔ y = y + p := by rw [hpdef]; abel
    rw [this, inf_add_eq_of_disj hy hp hv hpv]
  have a4 : x ⊓ v = (x ⊓ y) ⊓ v := by
    conv_lhs => rw [← hxp]
    rw [inf_add_eq_of_disj hi hp hv hpv]
  show T ((x ⊔ y) ⊓ (n • p)) + T ((x ⊔ y) ⊓ v) + (T ((x ⊓ y) ⊓ (n • p)) + T ((x ⊓ y) ⊓ v)) =
    T (x ⊓ (n • p)) + T (x ⊓ v) + (T (y ⊓ (n • p)) + T (y ⊓ v))
  rw [a1, a2, a3, a4]
  abel

/-- Index set for the net of all points near `a`: pairs `(n, z)` with `|z - a| ≤ e / (n + 1)`,
preordered by `n`. -/
structure Near (e a : X) : Type u where
  n : ℕ
  z : X
  h : |z - a| ≤ (1 / ((n : ℝ) + 1)) • e

instance (e a : X) : Preorder (Near e a) := Preorder.lift Near.n

/-- Local order boundedness at a point `a` in the direction `e`. -/
theorem local_bound (hX : RieszArchimedean X) {T : X → Y} (hc : OrderContinuous T)
    {e : X} (he : 0 ≤ e) (a : X) :
    ∃ (n : ℕ) (w : Y), ∀ z : X, |z - a| ≤ (1 / ((n : ℝ) + 1)) • e → |T z| ≤ w := by
  let J := Near e a
  have nn : ∀ n : ℕ, (0 : X) ≤ (1 / ((n : ℝ) + 1)) • e := fun n =>
    smul_nonneg (by positivity) he
  let pt : ℕ → J := fun n => ⟨n, a, by simpa using nn n⟩
  have hdir : IsDirected J (· ≤ ·) :=
    ⟨fun p q => ⟨pt (max p.n q.n), show p.n ≤ max p.n q.n from le_max_left _ _,
      show q.n ≤ max p.n q.n from le_max_right _ _⟩⟩
  have hne : Nonempty J := ⟨pt 0⟩
  have anti : Antitone (fun n : ℕ => (1 / ((n : ℝ) + 1)) • e) := by
    intro n m hnm
    refine smul_mono_left he (one_div_le_one_div_of_le (by positivity) ?_)
    have : (n : ℝ) ≤ m := by exact_mod_cast hnm
    linarith
  have ht : OrderTendsto (fun q : J => q.z) a := by
    refine OrderTendsto.of_any_universe _ a ℕ _ anti (hX e he) fun n => ⟨pt n, fun q hq => ?_⟩
    exact q.h.trans (anti (show n ≤ q.n from hq))
  obtain ⟨κ, _, _, ⟨k⟩, z, -, -, h⟩ := hc J _ a ht
  obtain ⟨q0, h0⟩ := h k
  refine ⟨q0.n, z k + |T a|, fun y hy => ?_⟩
  have h1 : |T y - T a| ≤ z k := h0 ⟨q0.n, y, hy⟩ (le_refl q0.n)
  calc |T y| = |(T y - T a) + T a| := by rw [sub_add_cancel]
    _ ≤ |T y - T a| + |T a| := abs_add_le _ _
    _ ≤ _ := add_le_add_left h1 _

/-- `T` is order bounded on `[0, e]`. -/
theorem bound_pos (hX : RieszArchimedean X) {T : X → Y} (hT : OrthogonallyAdditive T)
    (hc : OrderContinuous T) {e : X} (he : 0 ≤ e) :
    ∃ w : Y, ∀ x : X, 0 ≤ x → x ≤ e → |T x| ≤ w := by
  let S : Set ℝ := {s | 0 ≤ s ∧ s ≤ 1 ∧ ∃ w : Y, ∀ x : X, 0 ≤ x → x ≤ s • e → |T x| ≤ w}
  have h0 : (0 : ℝ) ∈ S := by
    refine ⟨le_rfl, zero_le_one, |T 0|, fun x hx hx' => ?_⟩
    rw [zero_smul] at hx'
    rw [le_antisymm hx' hx]
  have bdd : BddAbove S := ⟨1, fun s hs => hs.2.1⟩
  set c := sSup S with hcdef
  have hc0 : 0 ≤ c := le_csSup bdd h0
  have hc1 : c ≤ 1 := csSup_le ⟨0, h0⟩ fun s hs => hs.2.1
  obtain ⟨n, w, hw⟩ := local_bound hX hc he (c • e)
  set r : ℝ := 1 / ((n : ℝ) + 1) with hr
  have hrpos : 0 < r := by positivity
  obtain ⟨s, hs, hsc⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ (show c - r < sSup S by linarith)
  have hsc' : s ≤ c := le_csSup bdd hs
  obtain ⟨hs0, hs1, w', hw'⟩ := hs
  set t : ℝ := min 1 (c + r) with ht
  have hct : c ≤ t := le_min hc1 (by linarith)
  have htr : t ≤ c + r := min_le_right _ _
  have hse : 0 ≤ s • e := smul_nonneg hs0 he
  have htS : t ∈ S := by
    refine ⟨hc0.trans hct, min_le_left _ _, w + w' + |T (s • e)|, fun x hx hxt => ?_⟩
    have hv := valuation hX hT hc hx hse
    have b1 : |T (x ⊔ s • e)| ≤ w := by
      apply hw
      have u1 : x ⊔ s • e ≤ (c + r) • e :=
        sup_le (hxt.trans (smul_mono_left he htr)) (smul_mono_left he (by linarith))
      have u2 : (c - r) • e ≤ x ⊔ s • e := (smul_mono_left he hsc.le).trans le_sup_right
      rw [add_smul] at u1
      rw [sub_smul] at u2
      apply abs_le_of
      · rw [neg_le_sub_iff_le_add]
        exact sub_le_iff_le_add.1 u2
      · exact sub_le_iff_le_add'.2 u1
    have b2 : |T (x ⊓ s • e)| ≤ w' := hw' _ (le_inf hx hse) inf_le_right
    have : T x = T (x ⊔ s • e) + T (x ⊓ s • e) + -T (s • e) := by rw [hv]; abel
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    exact add_le_add_left ((abs_add_le _ _).trans (add_le_add b1 b2)) _
  have htc : t ≤ c := le_csSup bdd htS
  have ht1 : t = 1 := by
    rcases min_choice (1 : ℝ) (c + r) with h | h
    · exact h
    · exfalso
      rw [← ht] at h
      linarith
  rw [ht1] at htS
  obtain ⟨-, -, W, hW⟩ := htS
  exact ⟨W, fun x hx hx' => hW x hx (by rwa [one_smul])⟩

theorem neg_orthogonallyAdditive {T : X → Y} (hT : OrthogonallyAdditive T) :
    OrthogonallyAdditive (fun x => T (-x)) := by
  intro x y h
  show T (-(x + y)) = T (-x) + T (-y)
  rw [neg_add]
  apply hT
  unfold Disj
  rw [abs_neg, abs_neg]
  exact h

theorem neg_orderContinuous {T : X → Y} (hT : OrderContinuous T) :
    OrderContinuous (fun x => T (-x)) := by
  intro ι _ _ _ x a h
  refine hT ι (fun i => -x i) (-a) ?_
  obtain ⟨κ, i1, i2, i3, z, hz, z0, h⟩ := h
  refine ⟨κ, i1, i2, i3, z, hz, z0, fun b => ?_⟩
  obtain ⟨α, hα⟩ := h b
  refine ⟨α, fun i hi => ?_⟩
  have : -x i - -a = -(x i - a) := by abel
  rw [this, abs_neg]
  exact hα i hi

end

/-- Affirmative answer to Open Problem 3.10. -/
theorem solution_general : generalStatement.{u, v} := by
  intro X Y _ _ _ _ _ _ _ _ _ _ hX _ T hT hc A hA
  obtain ⟨a, b, hab⟩ := hA
  have he : (0 : X) ≤ |a| + |b| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  obtain ⟨w₁, h₁⟩ := bound_pos hX hT hc he
  obtain ⟨w₂, h₂⟩ := bound_pos hX (neg_orthogonallyAdditive hT) (neg_orderContinuous hc) he
  refine ⟨-(w₁ + w₂), w₁ + w₂, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hax, hxb⟩ := hab hx
  have p1 : x⁺ ≤ |a| + |b| :=
    sup_le (hxb.trans ((le_abs_self b).trans (le_add_of_nonneg_left (abs_nonneg a)))) he
  have p2 : x⁻ ≤ |a| + |b| :=
    sup_le ((neg_le_neg hax).trans ((neg_le_abs a).trans
      (le_add_of_nonneg_right (abs_nonneg b)))) he
  have d : T x = T x⁺ + T (-x⁻) := by
    conv_lhs => rw [← posPart_sub_negPart x, sub_eq_add_neg]
    apply hT
    unfold Disj
    rw [abs_neg, abs_of_nonneg (posPart_nonneg x), abs_of_nonneg (negPart_nonneg x)]
    exact posPart_inf_negPart_eq_zero x
  have B : |T x| ≤ w₁ + w₂ := by
    rw [d]
    exact (abs_add_le _ _).trans
      (add_le_add (h₁ _ (posPart_nonneg x) p1) (h₂ _ (negPart_nonneg x) p2))
  exact ⟨neg_le.1 ((neg_le_abs _).trans B), (le_abs_self _).trans B⟩

theorem solution : statement := solution_general

end Problems.A2610_17846_02
