import Problems.A2610_24953_04.Statement

open Real Set intervalIntegral

namespace Problems.A2610_24953_04

/-- slope of the linear arc -/
noncomputable def s0 : ℝ := 100 * sin (9/100)

/-- Properties of the counterexample: odd, periodic with period `2π + 1/5`, linear near `0`,
a shifted sine on the rest of the period. -/
structure Good (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  odd : ∀ x, f (-x) = - f x
  per : ∀ x, f (x + (2 * π + 1/5)) = f x
  arc : ∀ x, |x| ≤ 1/100 → f x = - s0 * x
  sn : ∀ x, 1/100 ≤ x → x ≤ 2 * π + 1/5 - 1/100 → f x = sin (x - 1/10)

/-- primitive -/
noncomputable def G (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, f t

variable {f : ℝ → ℝ}

lemma pi_lo : (3.14:ℝ) < π := pi_gt_d2

lemma pi_hi : π < (3.15:ℝ) := pi_lt_d2

lemma s0_gt : 1 < s0 := by
  have h := Real.mul_le_sin (x := 9/100) (by norm_num) (by linarith [pi_lo])
  have h2 : (1/2:ℝ) ≤ 2 / π := by
    rw [div_le_div_iff₀ (by norm_num) pi_pos]; linarith [pi_hi]
  unfold s0; nlinarith

lemma s0_lt : s0 < 9 := by
  have := Real.sin_lt (x := 9/100) (by norm_num)
  unfold s0; linarith

lemma Good.hG (h : Good f) (x : ℝ) : HasDerivAt (G f) (f x) x :=
  integral_hasDerivAt_right (h.cont.intervalIntegrable _ _)
    h.cont.aestronglyMeasurable.stronglyMeasurableAtFilter h.cont.continuousAt

lemma Good.int (h : Good f) (a b : ℝ) : ∫ t in a..b, f t = G f b - G f a := by
  unfold G
  rw [integral_interval_sub_left (h.cont.intervalIntegrable _ _) (h.cont.intervalIntegrable _ _)]

lemma Good.even (h : Good f) (x : ℝ) : G f (-x) = G f x := by
  have : ∀ x, HasDerivAt (fun x => G f (-x) - G f x) 0 x := by
    intro x
    have h1 := (h.hG (-x)).scomp x (hasDerivAt_neg x)
    have h2 : HasDerivAt (fun x => G f (-x) - G f x) ((-1:ℝ) • f (-x) - f x) x := h1.sub (h.hG x)
    rw [h.odd] at h2; simpa using h2
  have h3 := is_const_of_deriv_eq_zero (fun x => (this x).differentiableAt)
    (fun x => (this x).deriv) x 0
  simp only [neg_zero, sub_self] at h3; linarith

lemma Good.Gper (h : Good f) (x : ℝ) : G f (x + (2 * π + 1/5)) = G f x := by
  have : ∀ x, HasDerivAt (fun x => G f (x + (2 * π + 1/5)) - G f x) 0 x := by
    intro x
    have h1 := (h.hG (x + (2 * π + 1/5))).comp_add_const x (2 * π + 1/5)
    have h2 : HasDerivAt (fun x => G f (x + (2 * π + 1/5)) - G f x)
        (f (x + (2 * π + 1/5)) - f x) x := h1.sub (h.hG x)
    rwa [h.per, sub_self] at h2
  have h3 := is_const_of_deriv_eq_zero (fun x => (this x).differentiableAt)
    (fun x => (this x).deriv) x (-(π + 1/10))
  have h4 := h.even (π + 1/10)
  have h5 : -(π + 1/10) + (2 * π + 1/5) = π + 1/10 := by ring
  simp only [h5] at h3; linarith

lemma Good.S (h : Good f) (x : ℝ) {r : ℝ} (hr : r ≠ 0) :
    avg f x r = (G f (x + r) - G f (x - r)) / (2 * r) := by
  unfold avg; rw [ite_eq_right hr, h.int]; field_simp

/-- monotonicity on an interval from a derivative bound -/
lemma mono_of {E e : ℝ → ℝ} {a b : ℝ} (hE : ∀ x, HasDerivAt E (e x) x)
    (he : ∀ x, a ≤ x → x ≤ b → 0 ≤ e x) {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    E x ≤ E y := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun x _ => (hE x).continuousAt.continuousWithinAt)
    (fun x _ => (hE x).hasDerivWithinAt) (fun x hx => ?_) ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy
  have := interior_subset hx
  exact he x this.1 this.2

/-- explicit primitive on the sine part -/
lemma Good.Gsn (h : Good f) {x y : ℝ} (hx : 1/100 ≤ x) (hx' : x ≤ 2 * π + 1/5 - 1/100)
    (hy : 1/100 ≤ y) (hy' : y ≤ 2 * π + 1/5 - 1/100) :
    G f y - G f x = cos (x - 1/10) - cos (y - 1/10) := by
  rw [← h.int]
  have : ∫ t in x..y, f t = ∫ t in x..y, sin (t - 1/10) := by
    apply integral_congr
    intro t ht
    rcases le_total x y with hh | hh
    · rw [uIcc_of_le hh] at ht; exact h.sn t (by linarith [ht.1]) (by linarith [ht.2])
    · rw [uIcc_of_ge hh] at ht; exact h.sn t (by linarith [ht.1]) (by linarith [ht.2])
  rw [this, integral_comp_sub_right (fun t => sin t), integral_sin]

lemma Good.ge_sin (h : Good f) {x : ℝ} (hx : -(1/100) ≤ x) (hx' : x ≤ 2 * π + 1/5 - 1/100) :
    sin (x - 1/10) ≤ f x := by
  rcases le_total (1/100) x with h1 | h1
  · rw [h.sn x h1 hx']
  · rw [h.arc x (abs_le.2 ⟨hx, h1⟩)]
    have h2 : sin (9/100) ≤ sin (1/10 - x) :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_lo]) (by linarith [pi_lo]) (by linarith)
    have h3 : sin (x - 1/10) = - sin (1/10 - x) := by rw [← sin_neg]; congr 1; ring
    have h4 : 0 < sin (9/100) := sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_lo])
    rw [h3]; unfold s0; nlinarith

/-- `G` grows at least as fast as the primitive of the sine -/
lemma Good.Gge (h : Good f) {x y : ℝ} (hx : -(1/100) ≤ x) (hxy : x ≤ y)
    (hy' : y ≤ 2 * π + 1/5 - 1/100) :
    cos (x - 1/10) - cos (y - 1/10) ≤ G f y - G f x := by
  have := mono_of (E := fun z => G f z + cos (z - 1/10)) (e := fun z => f z + -sin (z - 1/10))
    (a := -(1/100)) (b := 2 * π + 1/5 - 1/100)
    (fun z => (h.hG z).add ((hasDerivAt_cos (z - 1/10)).comp_sub_const z (1/10)))
    (fun z h1 h2 => by linarith [h.ge_sin h1 h2]) hx hxy hy'
  linarith

/-- region formulas -/
lemma Good.regA (h : Good f) {y r : ℝ} (h1 : 1/100 ≤ y - r) (h2 : 1/100 ≤ y + r)
    (h1' : y - r ≤ 2 * π + 1/5 - 1/100) (h2' : y + r ≤ 2 * π + 1/5 - 1/100) :
    G f (y + r) - G f (y - r) = 2 * sin (y - 1/10) * sin r ∧
    f (y + r) + f (y - r) = 2 * sin (y - 1/10) * cos r := by
  rw [h.Gsn h1 h1' h2 h2', h.sn _ h1 h1', h.sn _ h2 h2',
    show y - r - 1/10 = (y - 1/10) - r by ring, show y + r - 1/10 = (y - 1/10) + r by ring,
    cos_sub (y - 1/10), cos_add (y - 1/10), sin_add (y - 1/10), sin_sub (y - 1/10)]
  constructor <;> ring

lemma Good.regB (h : Good f) {y r : ℝ} (h1 : 1/100 ≤ r - y) (h2 : 1/100 ≤ y + r)
    (h1' : r - y ≤ 2 * π + 1/5 - 1/100) (h2' : y + r ≤ 2 * π + 1/5 - 1/100) :
    G f (y + r) - G f (y - r) = 2 * sin y * sin (r - 1/10) ∧
    f (y + r) + f (y - r) = 2 * sin y * cos (r - 1/10) := by
  rw [show y - r = -(r - y) by ring, h.even, h.odd,
    h.Gsn h1 h1' h2 h2', h.sn _ h1 h1', h.sn _ h2 h2',
    show r - y - 1/10 = (r - 1/10) - y by ring, show y + r - 1/10 = (r - 1/10) + y by ring,
    cos_sub (r - 1/10), cos_add (r - 1/10), sin_add (r - 1/10), sin_sub (r - 1/10)]
  constructor <;> ring

lemma Good.regC (h : Good f) {y r : ℝ} (h1 : 1/100 ≤ r - y)
    (h2 : 1/100 ≤ y + r - (2 * π + 1/5))
    (h1' : r - y ≤ 2 * π + 1/5 - 1/100) (h2' : y + r - (2 * π + 1/5) ≤ 2 * π + 1/5 - 1/100) :
    G f (y + r) - G f (y - r) = 2 * sin (y - 1/10) * sin (r - 1/5) ∧
    f (y + r) + f (y - r) = 2 * sin (y - 1/10) * cos (r - 1/5) := by
  have e1 : G f (y + r) = G f (y + r - (2 * π + 1/5)) := by
    rw [← h.Gper (y + r - (2 * π + 1/5))]; congr 1; ring
  have e2 : f (y + r) = f (y + r - (2 * π + 1/5)) := by
    rw [← h.per (y + r - (2 * π + 1/5))]; congr 1; ring
  rw [e1, e2, show y - r = -(r - y) by ring, h.even, h.odd,
    h.Gsn h1 h1' h2 h2', h.sn _ h1 h1', h.sn _ h2 h2',
    show r - y - 1/10 = (r - 1/5) - (y - 1/10) by ring,
    show y + r - (2 * π + 1/5) - 1/10 = ((r - 1/5) + (y - 1/10)) - 2 * π by ring,
    cos_sub_two_pi, sin_sub_two_pi,
    cos_sub (r - 1/5), cos_add (r - 1/5), sin_add (r - 1/5), sin_sub (r - 1/5)]
  constructor <;> ring

/-- the finite set of critical radii -/
def Crit : Set ℝ := {r | 0 < r ∧ r < 2 * π + 1/5 ∧
  (r * cos r = sin r ∨ r * cos (r - 1/10) = sin (r - 1/10) ∨ r * cos (r - 1/5) = sin (r - 1/5))}

lemma crit_fin (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    {r : ℝ | 0 < r ∧ r < 2 * π + 1/5 ∧ r * cos (r - a) = sin (r - a)}.Finite := by
  have inj : ∀ r s : ℝ, 0 < r → r < s → r - arctan r < s - arctan s := by
    intro r s hr hrs
    have hm : StrictMonoOn (fun r : ℝ => r - arctan r) (Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      · exact (continuous_id.sub continuous_arctan).continuousOn
      · intro x hx
        rw [interior_Ici] at hx
        have hx : 0 < x := hx
        have hd := ((hasDerivAt_id x).sub (hasDerivAt_arctan x)).deriv
        have : deriv (fun r : ℝ => r - arctan r) x = 1 - 1 / (1 + x ^ 2) := hd
        rw [this, sub_pos, div_lt_one (by positivity)]
        nlinarith
    exact hm hr.le (hr.trans hrs).le hrs
  refine Set.Finite.subset (Set.Finite.biUnion (Set.finite_Icc (-5:ℤ) 5)
    (t := fun k => {r : ℝ | 0 < r ∧ r - arctan r = a + k * π}) ?_) ?_
  · intro k _
    apply Set.Subsingleton.finite
    intro r hr s hs
    rcases lt_trichotomy r s with h | h | h
    · have := inj r s hr.1 h; rw [hr.2, hs.2] at this; exact absurd this (lt_irrefl _)
    · exact h
    · have := inj s r hs.1 h; rw [hr.2, hs.2] at this; exact absurd this (lt_irrefl _)
  · rintro r ⟨h0, h1, h2⟩
    have hc : cos (r - a) ≠ 0 := by
      intro hc
      have := sin_sq_add_cos_sq (r - a)
      rw [← h2, hc] at this; norm_num at this
    -- shift into the principal branch
    obtain ⟨k, hk⟩ : ∃ k : ℤ, r - a - k * π ∈ Ioo (-(π/2)) (π/2) := by
      have hx := (le_div_iff₀ pi_pos).1 (Int.floor_le ((r - a + π/2) / π))
      have hx' := (div_lt_iff₀ pi_pos).1 (Int.lt_floor_add_one ((r - a + π/2) / π))
      refine ⟨⌊(r - a + π/2) / π⌋, lt_of_le_of_ne (by linarith) ?_, by linarith⟩
      intro he
      apply hc
      rw [show r - a = -(π/2) + (⌊(r - a + π/2) / π⌋ : ℤ) * π by linarith, cos_add_int_mul_pi]
      simp
    have ht : tan (r - a - k * π) = r := by
      rw [tan_sub_int_mul_pi, tan_eq_sin_div_cos, ← h2]; field_simp
    have hat : arctan r = r - a - k * π := by
      rw [← ht, arctan_tan hk.1 hk.2, ht]
    simp only [mem_iUnion, mem_Icc, mem_ofPred_eq, exists_prop]
    have p1 := pi_lo
    have p2 := pi_hi
    refine ⟨k, ⟨?_, ?_⟩, h0, by linarith⟩
    · by_contra hcon
      have : (k:ℝ) ≤ -6 := by exact_mod_cast (by omega : k ≤ -6)
      nlinarith [hk.2]
    · by_contra hcon
      have : (6:ℝ) ≤ k := by exact_mod_cast (by omega : 6 ≤ k)
      nlinarith [hk.1]

lemma crit_finite : Crit.Finite := by
  refine ((crit_fin 0 le_rfl (by norm_num)).union ((crit_fin (1/10) (by norm_num) (by norm_num)).union
    (crit_fin (1/5) (by norm_num) (by norm_num)))).subset ?_
  rintro r ⟨h0, h1, h2 | h2 | h2⟩
  · left; exact ⟨h0, h1, by simpa using h2⟩
  · right; left; exact ⟨h0, h1, h2⟩
  · right; right; exact ⟨h0, h1, h2⟩

/-- no maximum where the derivative is strictly increasing -/
lemma no_max {D e : ℝ → ℝ} {a b r : ℝ} (hab : a < b) (ha : a ≤ r) (hb : r ≤ b)
    (hD : ∀ s, HasDerivAt D (e s) s) (hm : StrictMonoOn e (Icc a b)) (h0 : e r = 0) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ D r < D t := by
  have hc : Continuous D := continuous_iff_continuousAt.2 fun s => (hD s).continuousAt
  rcases lt_or_eq_of_le hb with h | h
  · obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope D e h hc.continuousOn (fun x _ => hD x)
    have := hm ⟨ha, hb⟩ ⟨ha.trans hc1.1.le, hc1.2.le⟩ hc1.1
    rw [h0, hc2, div_pos_iff_of_pos_right (by linarith)] at this
    exact ⟨b, hab.le, le_rfl, by linarith⟩
  · subst h
    obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope D e hab hc.continuousOn (fun x _ => hD x)
    have := hm ⟨hc1.1.le, hc1.2.le⟩ ⟨ha, hb⟩ hc1.2
    rw [h0, hc2, div_neg_iff] at this
    rcases this with h | h
    · linarith [h.2]
    · exact ⟨a, le_rfl, hab.le, by linarith [h.1]⟩

lemma Good.hS (h : Good f) (y s : ℝ) :
    HasDerivAt (fun r => G f (y + r) - G f (y - r)) (f (y + s) + f (y - s)) s := by
  have h1 := (h.hG (y + s)).comp_const_add y s
  have h2 := (h.hG (y - s)).comp_const_sub y s
  convert h1.sub h2 using 1; ring

/-- bound of `f` near `0` -/
lemma Good.bd (h : Good f) {x : ℝ} (hx : |x| ≤ 23/100) : |f x| ≤ 13/100 := by
  have key : ∀ x, 0 ≤ x → x ≤ 23/100 → |f x| ≤ 13/100 := by
    intro x h0 h1
    rcases le_total x (1/100) with h2 | h2
    · rw [h.arc x (abs_le.2 ⟨by linarith, h2⟩), abs_le]
      constructor <;> nlinarith [s0_lt, s0_gt]
    · rw [h.sn x h2 (by linarith [pi_lo])]
      refine (abs_sin_le_abs).trans (abs_le.2 ⟨by linarith, by linarith⟩)
  rcases le_total 0 x with h0 | h0
  · exact key x h0 (by rwa [abs_of_nonneg h0] at hx)
  · have := key (-x) (by linarith) (by rwa [abs_of_nonpos h0] at hx)
    rwa [h.odd, abs_neg] at this

lemma Good.Gbd (h : Good f) {a b : ℝ} (ha : |a| ≤ 23/100) (hb : |b| ≤ 23/100) :
    |G f b - G f a| ≤ 13/100 * |b - a| := by
  rw [← h.int, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  intro x hx
  rw [Real.norm_eq_abs]
  apply h.bd
  have hx := uIoc_subset_uIcc hx
  rw [abs_le] at *
  rcases le_total a b with hh | hh
  · rw [uIcc_of_le hh] at hx; constructor <;> linarith [hx.1, hx.2, ha.1, hb.2]
  · rw [uIcc_of_ge hh] at hx; constructor <;> linarith [hx.1, hx.2, ha.2, hb.1]

/-- away from the arcs a critical radius is in `Crit` -/
lemma Good.crit (h : Good f) {y r : ℝ} (hy0 : 0 < y) (hy1 : y < π + 1/10) (hy2 : y ≠ 1/10)
    (hy3 : y ≠ π) (hr0 : 0 < r) (hr1 : r < 2 * π + 1/5)
    (h1 : 1/100 < |r - y|) (h2 : 1/100 < |r - (2 * π + 1/5 - y)|)
    (hc : G f (y + r) - G f (y - r) = r * (f (y + r) + f (y - r))) : r ∈ Crit := by
  have p1 := pi_lo
  have hs1 : sin (y - 1/10) ≠ 0 := by
    rcases lt_or_gt_of_ne hy2 with hh | hh
    · exact (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)).ne
    · exact (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hs2 : sin y ≠ 0 := by
    rcases lt_or_gt_of_ne hy3 with hh | hh
    · exact (sin_pos_of_pos_of_lt_pi hy0 hh).ne'
    · have : sin y = - sin (y - π) := by rw [sin_sub_pi]; ring
      rw [this]
      exact neg_ne_zero.2 (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  refine ⟨hr0, hr1, ?_⟩
  rcases lt_abs.1 h1 with ha | ha
  · rcases lt_abs.1 h2 with hb | hb
    · right; right
      obtain ⟨e1, e2⟩ := h.regC (y := y) (r := r) (by linarith) (by linarith) (by linarith) (by linarith)
      rw [e1, e2] at hc
      have : 2 * sin (y - 1/10) ≠ 0 := by simpa using hs1
      apply mul_left_cancel₀ this; linarith
    · right; left
      obtain ⟨e1, e2⟩ := h.regB (y := y) (r := r) (by linarith) (by linarith) (by linarith) (by linarith)
      rw [e1, e2] at hc
      have : 2 * sin y ≠ 0 := by simpa using hs2
      apply mul_left_cancel₀ this; linarith
  · left
    obtain ⟨e1, e2⟩ := h.regA (y := y) (r := r) (by linarith) (by linarith) (by linarith) (by linarith)
    rw [e1, e2] at hc
    have : 2 * sin (y - 1/10) ≠ 0 := by simpa using hs1
    apply mul_left_cancel₀ this; linarith

/-- near the half period all averages with an endpoint in an arc are tiny -/
lemma Good.nearL (h : Good f) {y r : ℝ} (hy : π - 1/100 ≤ y) (hy1 : y < π + 1/10)
    (hr : |r - y| ≤ 1/100 ∨ |r - (2 * π + 1/5 - y)| ≤ 1/100) :
    |avg f y r| ≤ (π + 1/10 - y) * (13/300) := by
  have p1 := pi_lo
  have hr3 : 3 ≤ r := by
    rcases hr with hr | hr <;> rw [abs_le] at hr <;> linarith [hr.1]
  have hw : |r - (π + 1/10)| ≤ (π + 1/10 - y) + 1/100 := by
    rcases hr with hr | hr <;> rw [abs_le] at * <;> constructor <;> linarith [hr.1, hr.2]
  rw [abs_le] at hw
  rw [h.S y (by linarith)]
  have e1 : G f (y + r) = G f (y + r - (2 * π + 1/5)) := by
    rw [← h.Gper (y + r - (2 * π + 1/5))]; congr 1; ring
  have e2 : G f (y - r) = G f (r - y) := by rw [← h.even (r - y)]; congr 1; ring
  have hb := h.Gbd (a := r - y) (b := y + r - (2 * π + 1/5))
    (abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩)
    (abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩)
  rw [e1, e2, abs_div, abs_of_pos (show 0 < 2 * r by linarith), div_le_iff₀ (by linarith)]
  rw [show y + r - (2 * π + 1/5) - (r - y) = -(2 * (π + 1/10 - y)) by ring, abs_neg,
    abs_of_pos (show 0 < 2 * (π + 1/10 - y) by linarith)] at hb
  nlinarith

/-- near `0` all averages with an endpoint near the period are tiny -/
lemma Good.near0 (h : Good f) {y r : ℝ} (hy : 0 < y) (hy1 : y ≤ 1/10)
    (hr : |r - (2 * π + 1/5 - y)| ≤ 1/100) : |avg f y r| ≤ y * (13/600) := by
  have p1 := pi_lo
  rw [abs_le] at hr
  have hr3 : 6 ≤ r := by linarith [hr.1]
  rw [h.S y (by linarith)]
  have e1 : G f (y + r) = G f (y + r - (2 * π + 1/5)) := by
    rw [← h.Gper (y + r - (2 * π + 1/5))]; congr 1; ring
  have e2 : G f (y - r) = G f (y - r + (2 * π + 1/5)) := by rw [h.Gper]
  have e3 : G f (y + r - (2 * π + 1/5)) = G f ((2 * π + 1/5) - y - r) := by
    rw [← h.even (y + r - (2 * π + 1/5))]; congr 1; ring
  have hb := h.Gbd (a := y - r + (2 * π + 1/5)) (b := (2 * π + 1/5) - y - r)
    (abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    (abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  rw [e1, e2, e3, abs_div, abs_of_pos (show 0 < 2 * r by linarith), div_le_iff₀ (by linarith)]
  rw [show (2 * π + 1/5) - y - r - (y - r + (2 * π + 1/5)) = -(2 * y) by ring, abs_neg,
    abs_of_pos (show 0 < 2 * y by linarith)] at hb
  nlinarith

lemma sin_ge_half {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 3/2) : x / 2 ≤ sin x := by
  have h := Real.mul_le_sin h0 (by linarith [pi_lo])
  have h2 : (1/2:ℝ) ≤ 2 / π := by
    rw [div_le_div_iff₀ (by norm_num) pi_pos]; linarith [pi_hi]
  nlinarith

/-- values of the competitors in the middle region -/
lemma Good.valB (h : Good f) {y r : ℝ} (h1 : 1/100 ≤ r - y) (h2 : 1/100 ≤ y + r)
    (h1' : r - y ≤ 2 * π + 1/5 - 1/100) (h2' : y + r ≤ 2 * π + 1/5 - 1/100) (hr : 0 < r) :
    avg f y r = sin y * sin (r - 1/10) / r := by
  rw [h.S y hr.ne', (h.regB h1 h2 h1' h2').1]; field_simp

lemma Good.valC (h : Good f) {y r : ℝ} (h1 : 1/100 ≤ r - y)
    (h2 : 1/100 ≤ y + r - (2 * π + 1/5))
    (h1' : r - y ≤ 2 * π + 1/5 - 1/100) (h2' : y + r - (2 * π + 1/5) ≤ 2 * π + 1/5 - 1/100)
    (hr : 0 < r) :
    avg f y r = sin (y - 1/10) * sin (r - 1/5) / r := by
  rw [h.S y hr.ne', (h.regC h1 h2 h1' h2').1]; field_simp

lemma Good.max_small (h : Good f) {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1/10) :
    y / 4 ≤ avg f y (π/2 + 1/10) := by
  have p1 := pi_lo
  have p2 := pi_hi
  rw [h.valB (by linarith) (by linarith) (by linarith) (by linarith) (by linarith),
    show π/2 + 1/10 - 1/10 = π/2 by ring, sin_pi_div_two, le_div_iff₀ (by linarith)]
  nlinarith [sin_ge_half hy.le (by linarith)]

lemma Good.min_small (h : Good f) {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1/10) :
    avg f y (3*π/2 + 1/10) ≤ -(y / 10) := by
  have p1 := pi_lo
  have p2 := pi_hi
  rw [h.valB (by linarith) (by linarith) (by linarith) (by linarith) (by linarith),
    show 3*π/2 + 1/10 - 1/10 = π/2 + π by ring, sin_add_pi, sin_pi_div_two,
    div_le_iff₀ (by linarith)]
  nlinarith [sin_ge_half hy.le (by linarith)]

lemma Good.max_L (h : Good f) {y : ℝ} (hy : π - 1/100 ≤ y) (hy1 : y < π + 1/10) :
    (π + 1/10 - y) / 2 ≤ avg f y 0 := by
  have p1 := pi_lo
  have : avg f y 0 = sin (π + 1/10 - y) := by
    unfold avg
    rw [ite_eq_left rfl, h.sn y (by linarith) (by linarith), ← sin_pi_sub]; congr 1; ring
  rw [this]; exact sin_ge_half (by linarith) (by linarith)

lemma Good.min_L (h : Good f) {y : ℝ} (hy : π - 1/100 ≤ y) (hy1 : y < π + 1/10) :
    avg f y (3*π/2 + 1/5) ≤ -((π + 1/10 - y) / 10) := by
  have p1 := pi_lo
  have p2 := pi_hi
  have := sin_ge_half (x := π + 1/10 - y) (by linarith) (by linarith)
  rw [h.valC (by linarith) (by linarith) (by linarith) (by linarith) (by linarith),
    show 3*π/2 + 1/5 - 1/5 = π/2 + π by ring, sin_add_pi, sin_pi_div_two,
    div_le_iff₀ (by linarith), show y - 1/10 = π - (π + 1/10 - y) by ring, sin_pi_sub]
  nlinarith

lemma Good.min_mid (h : Good f) {y : ℝ} (hy : 1/10 < y) (hy1 : y < π - 1/100) :
    ∃ r, 0 < r ∧ avg f y r < 0 := by
  have p1 := pi_lo
  refine ⟨π + 1/10 + (π + 1/10 - y)/2, by linarith, ?_⟩
  rw [h.valB (by linarith) (by linarith) (by linarith) (by linarith) (by linarith),
    show π + 1/10 + (π + 1/10 - y)/2 - 1/10 = (π + 1/10 - y)/2 + π by ring, sin_add_pi]
  have a1 : 0 < sin y := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have a2 : 0 < sin ((π + 1/10 - y)/2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  apply div_neg_of_neg_of_pos _ (by linarith)
  nlinarith [mul_pos a1 a2]

lemma Good.zero_mid (h : Good f) {y : ℝ} (hy : 1/100 ≤ y) (hy1 : y < π + 1/10) :
    avg f y 0 = sin (y - 1/10) := by
  unfold avg
  rw [ite_eq_left rfl, h.sn y hy (by linarith [pi_lo])]

/-- a radius `r ≥ P` never beats the averages when the extremal value is nonzero -/
lemma Good.lt_P (h : Good f) {y r σ : ℝ} (hr : 0 < r) (hM : 0 < σ * avg f y r)
    (hmax : ∀ s, 0 ≤ s → σ * avg f y s ≤ σ * avg f y r) : r < 2 * π + 1/5 := by
  have p1 := pi_lo
  by_contra hcon
  push Not at hcon
  have e : G f (y + r) - G f (y - r)
      = G f (y + (r - (2 * π + 1/5))) - G f (y - (r - (2 * π + 1/5))) := by
    rw [← h.Gper (y + (r - (2 * π + 1/5))), ← h.Gper (y - r)]
    congr 2 <;> ring
  rcases eq_or_lt_of_le hcon with h1 | h1
  · rw [h.S y hr.ne', e, ← h1] at hM; simp at hM
  · have h2 := hmax (r - (2 * π + 1/5)) (by linarith)
    rw [h.S y hr.ne', e] at h2 hM
    rw [h.S y (by linarith)] at h2
    set A := G f (y + (r - (2 * π + 1/5))) - G f (y - (r - (2 * π + 1/5)))
    rw [← mul_div_assoc] at h2 hM
    rw [← mul_div_assoc] at h2
    have hA : 0 < σ * A := by
      rcases div_pos_iff.1 hM with hh | hh
      · exact hh.1
      · linarith [hh.2]
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at h2
    nlinarith

/-- first order condition at an extremal radius (`σ = 1` max, `σ = -1` min) -/
lemma Good.foc (h : Good f) {y r σ : ℝ} (hσ : σ ≠ 0) (hr : 0 < r)
    (hmax : ∀ s, 0 ≤ s → σ * avg f y s ≤ σ * avg f y r) :
    f (y + r) + f (y - r) = 2 * avg f y r := by
  have hD : HasDerivAt (fun s => σ * ((G f (y + s) - G f (y - s)) - avg f y r * (2 * s)))
      (σ * ((f (y + r) + f (y - r)) - avg f y r * (2 * 1))) r :=
    ((h.hS y r).sub (((hasDerivAt_id r).const_mul 2).const_mul _)).const_mul σ
  have hl : IsLocalMax (fun s => σ * ((G f (y + s) - G f (y - s)) - avg f y r * (2 * s))) r := by
    filter_upwards [lt_mem_nhds hr] with s hs
    have h1 := hmax s hs.le
    have e1 : G f (y + s) - G f (y - s) = avg f y s * (2 * s) := by
      rw [h.S y hs.ne']; field_simp
    have e2 : G f (y + r) - G f (y - r) = avg f y r * (2 * r) := by
      rw [h.S y hr.ne']; field_simp
    rw [e1, e2]; nlinarith
  have := hl.hasDerivAt_eq_zero hD
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hσ
  · linarith

/-- second order exclusion -/
lemma Good.soc (h : Good f) {y r σ a b : ℝ} (hσ : σ ≠ 0) (hr : 0 < r)
    (hmax : ∀ s, 0 ≤ s → σ * avg f y s ≤ σ * avg f y r) (ha0 : 0 < a) (hab : a < b) (ha : a ≤ r)
    (hb : r ≤ b)
    (hm : StrictMonoOn (fun s => σ * (f (y + s) + f (y - s))) (Icc a b)) : False := by
  have hf := h.foc hσ hr hmax
  obtain ⟨t, h1, h2, h3⟩ := no_max
    (D := fun s => σ * ((G f (y + s) - G f (y - s)) - avg f y r * (2 * s)))
    (e := fun s => σ * ((f (y + s) + f (y - s)) - avg f y r * (2 * 1))) hab ha hb
    (fun s => ((h.hS y s).sub (((hasDerivAt_id s).const_mul 2).const_mul _)).const_mul σ)
    (fun s hs t ht hst => by have := hm hs ht hst; linarith)
    (by
      show σ * ((f (y + r) + f (y - r)) - avg f y r * (2 * 1)) = 0
      rw [hf]; ring)
  have ht : 0 < t := by linarith
  have e1 : G f (y + t) - G f (y - t) = avg f y t * (2 * t) := by
    rw [h.S y ht.ne']; field_simp
  have e2 : G f (y + r) - G f (y - r) = avg f y r * (2 * r) := by
    rw [h.S y hr.ne']; field_simp
  rw [e1, e2] at h3
  have := hmax t ht.le
  nlinarith

lemma sin_lip {a b : ℝ} (hab : a < b) : |sin b - sin a| ≤ b - a := by
  have := abs_sin_sub_sin_le b a
  rwa [abs_of_pos (sub_pos.2 hab)] at this

/-- Maximal radii. -/
lemma Good.max (h : Good f) {y r : ℝ} (hy0 : 0 < y) (hy1 : y < π + 1/10) (hy2 : y ≠ 1/10)
    (hy3 : y ≠ π) (hr : 0 < r) (hmax : ∀ s, 0 ≤ s → avg f y s ≤ avg f y r) : r ∈ Crit := by
  have p1 := pi_lo
  have p2 := pi_hi
  have hmax' : ∀ s, 0 ≤ s → 1 * avg f y s ≤ 1 * avg f y r := by simpa using hmax
  have hM : 0 < avg f y r := by
    rcases lt_or_gt_of_ne hy2 with hh | hh
    · have := h.max_small hy0 hh.le
      linarith [hmax (π/2 + 1/10) (by linarith)]
    · have := hmax 0 le_rfl
      rw [h.zero_mid (by linarith) hy1] at this
      linarith [sin_pos_of_pos_of_lt_pi (x := y - 1/10) (by linarith) (by linarith)]
  have hrP := h.lt_P hr (by simpa using hM) hmax'
  have hS := h.S y hr.ne'
  have hfoc := h.foc one_ne_zero hr hmax'
  have harc : ¬ (|r - y| ≤ 1/100 ∨ |r - (2 * π + 1/5 - y)| ≤ 1/100) := by
    intro hr2
    rcases le_or_gt (π - 1/100) y with hyL | hyL
    · have a1 := h.nearL hyL hy1 hr2
      have a2 := h.max_L hyL hy1
      have a3 := hmax 0 le_rfl
      have := (abs_le.1 a1).2
      linarith
    rcases hr2 with hr2 | hr2
    · rw [abs_le] at hr2
      rcases le_or_gt (y + r) (1/10) with hs | hs
      · -- the function is nonpositive on the relevant range
        have hneg : ∀ x, 0 ≤ x → x ≤ 1/10 → 0 ≤ - f x := by
          intro x hx hx'
          rcases le_total x (1/100) with h1 | h1
          · rw [h.arc x (abs_le.2 ⟨by linarith, h1⟩)]; nlinarith [s0_gt]
          · rw [h.sn x h1 (by linarith)]
            linarith [sin_nonpos_of_nonpos_of_neg_pi_le (x := x - 1/10) (by linarith) (by linarith)]
        have key : G f (y + r) ≤ G f (y - r) := by
          have m := fun a b (h1 : 0 ≤ a) (h2 : a ≤ b) (h3 : b ≤ 1/10) =>
            mono_of (E := fun z => - G f z) (e := fun z => - f z)
              (fun z => (h.hG z).neg) hneg h1 h2 h3
          rcases le_total r y with h1 | h1
          · linarith [m (y - r) (y + r) (by linarith) (by linarith) hs]
          · have := m (r - y) (y + r) (by linarith) (by linarith) hs
            rw [← h.even (r - y), show -(r - y) = y - r by ring] at this
            linarith
        rw [hS] at hM
        rcases div_pos_iff.1 hM with hh | hh <;> linarith [hh.1, hh.2]
      · -- strict convexity
        refine h.soc (a := Max.max (y - 1/100) (1/10 - y)) (b := y + 1/100) one_ne_zero hr hmax'
          ?_ (max_lt (by linarith) (by linarith [hr2.2])) (max_le (by linarith [hr2.1]) (by linarith))
          (by linarith [hr2.2]) ?_
        · rcases lt_or_gt_of_ne hy2 with hh | hh
          · exact lt_max_of_lt_right (by linarith)
          · exact lt_max_of_lt_left (by linarith)
        · intro s hs t ht hst
          have s1 := (max_le_iff.1 hs.1)
          have t1 := (max_le_iff.1 ht.1)
          have s2 := hs.2
          have t2 := ht.2
          simp only
          rw [h.arc (y - s) (abs_le.2 ⟨by linarith, by linarith [s1.1]⟩),
            h.arc (y - t) (abs_le.2 ⟨by linarith, by linarith [t1.1]⟩),
            h.sn (y + s) (by linarith [s1.2]) (by linarith),
            h.sn (y + t) (by linarith [t1.2]) (by linarith)]
          have := (abs_le.1 (sin_lip (a := y + s - 1/10) (b := y + t - 1/10) (by linarith))).1
          nlinarith [s0_gt]
    · rcases lt_or_gt_of_ne hy2 with hh | hh
      · have a1 := (abs_le.1 (h.near0 hy0 hh.le hr2)).2
        have a2 := h.max_small hy0 hh.le
        have a3 := hmax (π/2 + 1/10) (by linarith)
        linarith
      · rw [abs_le] at hr2
        have e1 : G f (y + r) = G f (y + r - (2 * π + 1/5)) := by
          rw [← h.Gper (y + r - (2 * π + 1/5))]; congr 1; ring
        have e2 : G f (y - r) = G f (y - r + (2 * π + 1/5)) := by rw [h.Gper]
        have a := h.Gge (x := y + r - (2 * π + 1/5)) (y := y - r + (2 * π + 1/5))
          (by linarith [hr2.1]) (by linarith [hr2.2]) (by linarith [hr2.1])
        have b : cos (y + r - (2 * π + 1/5) - 1/10) - cos (y - r + (2 * π + 1/5) - 1/10)
            = 2 * sin (y - 1/10) * sin (2 * π + 1/5 - r) := by
          rw [show y + r - (2 * π + 1/5) - 1/10 = (y - 1/10) - (2 * π + 1/5 - r) by ring,
            show y - r + (2 * π + 1/5) - 1/10 = (y - 1/10) + (2 * π + 1/5 - r) by ring,
            cos_sub (y - 1/10), cos_add (y - 1/10)]; ring
        have c1 : 0 < sin (y - 1/10) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have c2 : 0 ≤ sin (2 * π + 1/5 - r) :=
          sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hr2.1])
        have c3 := mul_nonneg c1.le c2
        rw [hS, e1, e2] at hM
        rcases div_pos_iff.1 hM with hh | hh <;> linarith [hh.1, hh.2]
  push Not at harc
  refine h.crit hy0 hy1 hy2 hy3 hr hrP harc.1 harc.2 ?_
  rw [hfoc, hS]; field_simp

/-- Minimal radii. -/
lemma Good.min (h : Good f) {y r : ℝ} (hy0 : 0 < y) (hy1 : y < π + 1/10) (hy2 : y ≠ 1/10)
    (hy3 : y ≠ π) (hr : 0 < r) (hmin : ∀ s, 0 ≤ s → avg f y r ≤ avg f y s) :
    r ∈ Crit ∨ avg f y 0 ≤ avg f y r := by
  have p1 := pi_lo
  have p2 := pi_hi
  have hmax' : ∀ s, 0 ≤ s → (-1) * avg f y s ≤ (-1) * avg f y r := by
    intro s hs; linarith [hmin s hs]
  have hM : avg f y r < 0 := by
    rcases lt_or_gt_of_ne hy2 with hh | hh
    · have := h.min_small hy0 hh.le
      linarith [hmin (3*π/2 + 1/10) (by linarith)]
    · rcases lt_or_ge y (π - 1/100) with hyL | hyL
      · obtain ⟨s, hs, hs'⟩ := h.min_mid hh hyL
        linarith [hmin s hs.le]
      · have := h.min_L hyL hy1
        linarith [hmin (3*π/2 + 1/5) (by linarith)]
  have hrP := h.lt_P hr (by linarith) hmax'
  have hS := h.S y hr.ne'
  have hfoc := h.foc (by norm_num) hr hmax'
  by_cases h0 : avg f y 0 ≤ avg f y r
  · exact Or.inr h0
  left
  have harc : ¬ (|r - y| ≤ 1/100 ∨ |r - (2 * π + 1/5 - y)| ≤ 1/100) := by
    intro hr2
    rcases le_or_gt (π - 1/100) y with hyL | hyL
    · have a1 := h.nearL hyL hy1 hr2
      have a2 := h.min_L hyL hy1
      have a3 := hmin (3*π/2 + 1/5) (by linarith)
      have := (abs_le.1 a1).1
      linarith
    rcases hr2 with hr2 | hr2
    · rw [abs_le] at hr2
      rcases lt_or_ge y (1/100) with hs | hs
      · -- compare with the linear function
        apply h0
        have m := mono_of (E := fun z => G f z + s0 / 2 * z ^ 2) (e := fun z => f z + s0 / 2 * (2 * z))
          (a := -(1/100)) (b := 3/100)
          (fun z => (h.hG z).add (by simpa using (hasDerivAt_pow 2 z).const_mul (s0 / 2)))
          (fun z h1 h2 => by
            rcases le_total z (1/100) with h3 | h3
            · rw [h.arc z (abs_le.2 ⟨h1, h3⟩)]; linarith
            · rw [h.sn z h3 (by linarith)]
              have a1 : sin (1/10 - z) ≤ sin (9/100) :=
                sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
              have a2 : sin (z - 1/10) = - sin (1/10 - z) := by rw [← sin_neg]; congr 1; ring
              have a3 : sin (9/100) = s0 / 100 := by unfold s0; ring
              rw [a2]; nlinarith [s0_gt])
          (x := y - r) (y := y + r) (by linarith) (by linarith) (by linarith)
        have e0 : avg f y 0 = - s0 * y := by
          unfold avg; rw [ite_eq_left rfl, h.arc y (abs_le.2 ⟨by linarith, hs.le⟩)]
        rw [e0, hS, le_div_iff₀ (by linarith)]
        nlinarith
      · have a := h.Gge (x := y - r) (y := y + r) (by linarith) (by linarith) (by linarith)
        have b : cos (y - r - 1/10) - cos (y + r - 1/10) = 2 * sin (y - 1/10) * sin r := by
          rw [show y - r - 1/10 = (y - 1/10) - r by ring, show y + r - 1/10 = (y - 1/10) + r by ring,
            cos_sub (y - 1/10), cos_add (y - 1/10)]; ring
        rcases lt_or_gt_of_ne hy2 with hh | hh
        · apply h0
          have c1 : sin (y - 1/10) < 0 := sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
          rw [h.zero_mid hs hy1, hS, le_div_iff₀ (by linarith)]
          nlinarith [sin_lt hr]
        · have c1 : 0 < sin (y - 1/10) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          have c2 : 0 ≤ sin r := sin_nonneg_of_nonneg_of_le_pi hr.le (by linarith)
          have c3 := mul_nonneg c1.le c2
          rw [hS] at hM
          rcases div_neg_iff.1 hM with hh | hh <;> linarith [hh.1, hh.2]
    · rcases lt_or_gt_of_ne hy2 with hh | hh
      · have a1 := (abs_le.1 (h.near0 hy0 hh.le hr2)).1
        have a2 := h.min_small hy0 hh.le
        have a3 := hmin (3*π/2 + 1/10) (by linarith)
        linarith
      · rw [abs_le] at hr2
        refine h.soc (a := 2 * π + 1/5 - y - 1/100) (b := 2 * π + 1/5 - y + 1/100)
          (by norm_num) hr hmax' (by linarith) (by linarith) (by linarith) (by linarith) ?_
        intro s hs t ht hst
        have s1 := hs.1
        have t1 := ht.1
        have s2 := hs.2
        have t2 := ht.2
        have E : ∀ s, 2 * π + 1/5 - y - 1/100 ≤ s → s ≤ 2 * π + 1/5 - y + 1/100 →
            f (y + s) + f (y - s) = - s0 * (y + s - (2 * π + 1/5)) - sin (s - y - 1/10) := by
          intro s s1 s2
          have e2 : f (y + s) = f (y + s - (2 * π + 1/5)) := by
            rw [← h.per (y + s - (2 * π + 1/5))]; congr 1; ring
          rw [e2, h.arc _ (abs_le.2 ⟨by linarith, by linarith⟩), show y - s = -(s - y) by ring, h.odd,
            h.sn (s - y) (by linarith) (by linarith)]; ring
        simp only
        rw [E s s1 s2, E t t1 t2]
        have := (abs_le.1 (sin_lip (a := s - y - 1/10) (b := t - y - 1/10) (by linarith))).1
        nlinarith [s0_gt]
  push Not at harc
  refine h.crit hy0 hy1 hy2 hy3 hr hrP harc.1 harc.2 ?_
  rw [hfoc, hS]; field_simp

/-! ### Consequences for the frequency function -/

lemma avg_neg_pt (h : Good f) (x r : ℝ) : avg f (-x) r = - avg f x r := by
  unfold avg
  split_ifs with h0
  · exact h.odd x
  · have : ∫ t in (-x - r)..(-x + r), f t = - ∫ t in (x - r)..(x + r), f t := by
      rw [h.int, h.int, show -x + r = -(x - r) by ring, show -x - r = -(x + r) by ring,
        h.even, h.even]; ring
    rw [this]; ring

lemma avg_neg_fun (x r : ℝ) : avg (fun t => - f t) x r = - avg f x r := by
  unfold avg
  split_ifs with h0
  · rfl
  · rw [integral_neg]; ring

lemma freq_neg (h : Good f) (x : ℝ) : freq (fun t => - f t) x = freq f (-x) := by
  unfold freq
  simp only [avg_neg_fun, avg_neg_pt h]

lemma avg_bdd {B : ℝ} (hB : ∀ x, |f x| ≤ B) (x r : ℝ) (hr : 0 ≤ r) : avg f x r ≤ B := by
  unfold avg
  split_ifs with h0
  · exact (abs_le.1 (hB x)).2
  · have hr' : 0 < r := lt_of_le_of_ne hr (Ne.symm h0)
    have := norm_integral_le_of_norm_le_const (a := x - r) (b := x + r) (f := f) (C := B)
      (fun t _ => by rw [Real.norm_eq_abs]; exact hB t)
    rw [Real.norm_eq_abs, show x + r - (x - r) = 2 * r by ring, abs_of_pos (show 0 < 2 * r by linarith)] at this
    have h2 := (abs_le.1 this).2
    rw [one_div, inv_mul_le_iff₀ (by linarith)]; linarith

lemma freq_mem {B : ℝ} (hB : ∀ x, |f x| ≤ B) {x : ℝ} {C : Set ℝ} (hC : C.Finite)
    (hx : ∀ r, 0 < r → (∀ s, 0 ≤ s → avg f x s ≤ avg f x r) → r ∈ C ∨ avg f x r ≤ avg f x 0) :
    freq f x ∈ insert 0 C := by
  have hbd : BddAbove (Set.range fun s : Set.Ici (0:ℝ) => avg f x s) := by
    refine ⟨B, ?_⟩; rintro _ ⟨s, rfl⟩; exact avg_bdd hB x s s.2
  unfold freq
  set A := {r : ℝ | 0 ≤ r ∧ avg f x r = ⨆ s : Set.Ici (0 : ℝ), avg f x s} with hA
  by_cases h0 : (0:ℝ) ∈ A
  · left
    exact le_antisymm (csInf_le ⟨0, fun r hr => hr.1⟩ h0) (le_csInf ⟨0, h0⟩ fun r hr => hr.1)
  · have hsub : A ⊆ C := by
      intro r hr
      have hr0 : 0 < r := lt_of_le_of_ne hr.1 (by rintro rfl; exact h0 hr)
      have hm : ∀ s, 0 ≤ s → avg f x s ≤ avg f x r := by
        intro s hs; rw [hr.2]; exact le_ciSup hbd (⟨s, hs⟩ : Set.Ici (0:ℝ))
      rcases hx r hr0 hm with h1 | h1
      · exact h1
      · exact absurd ⟨le_rfl, le_antisymm (by rw [← hr.2]; exact hm 0 le_rfl)
          (by rw [← hr.2]; exact h1)⟩ h0
    rcases A.eq_empty_or_nonempty with he | hne
    · left; rw [he]; exact Real.sInf_empty
    · right; exact hsub (hne.csInf_mem (hC.subset hsub))

lemma avg_per {P : ℝ} (hP : Function.Periodic f P) (n : ℤ) (x r : ℝ) :
    avg f (x - n * P) r = avg f x r := by
  have hn : ∀ t, f (t - n * P) = f t := fun t => hP.sub_int_mul_eq n
  unfold avg
  split_ifs with h0
  · exact hn x
  · have : ∫ t in (x - r)..(x + r), f t = ∫ t in (x - r)..(x + r), f (t - n * P) := by
      simp only [hn]
    rw [this, integral_comp_sub_right (fun t => f t)]
    congr 2 <;> ring

lemma freq_finite (h : Good f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) : (Set.range (freq f)).Finite := by
  have p1 := pi_lo
  have hP : (0:ℝ) < 2 * π + 1/5 := by linarith
  have hfin : (insert 0 Crit ∪ freq f '' {0, 1/10, π, π + 1/10, -(1/10), -π, -(π + 1/10)}).Finite :=
    (crit_finite.insert 0).union (Set.Finite.image _ (by simp))
  refine hfin.subset ?_
  rintro _ ⟨x, rfl⟩
  set n := round (x / (2 * π + 1/5)) with hn
  have hz := abs_sub_round (x / (2 * π + 1/5))
  have hz' : |x - n * (2 * π + 1/5)| ≤ π + 1/10 := by
    have : x - n * (2 * π + 1/5) = (x / (2 * π + 1/5) - n) * (2 * π + 1/5) := by field_simp
    rw [this, abs_mul, abs_of_pos hP]; nlinarith
  have hfr : freq f x = freq f (x - n * (2 * π + 1/5)) := by
    unfold freq; simp only [avg_per (P := 2 * π + 1/5) h.per]
  rw [hfr]
  set z := x - n * (2 * π + 1/5)
  by_cases hE : z ∈ ({0, 1/10, π, π + 1/10, -(1/10), -π, -(π + 1/10)} : Set ℝ)
  · right; exact ⟨z, hE, rfl⟩
  left
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hE
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hE
  rw [abs_le] at hz'
  apply freq_mem hB crit_finite
  intro r hr hm
  rcases lt_or_gt_of_ne e1 with hh | hh
  · have hav : ∀ s, avg f z s = - avg f (-z) s := by
      intro s; rw [avg_neg_pt h]; ring
    have := h.min (y := -z) (r := r) (by linarith)
      (lt_of_le_of_ne (by linarith) (fun hc => e7 (by linarith)))
      (fun hc => e5 (by linarith)) (fun hc => e6 (by linarith)) hr
      (fun s hs => by have := hm s hs; rw [hav s, hav r] at this; linarith)
    rcases this with h1 | h1
    · exact Or.inl h1
    · right; rw [hav r, hav 0]; linarith
  · left
    exact h.max hh (lt_of_le_of_ne hz'.2 e4) e2 e3 hr hm

/-! ### Construction -/

/-- one period of the example -/
noncomputable def F (z : ℝ) : ℝ :=
  if 0 ≤ z then Max.max (-s0 * z) (sin (z - 1/10)) else Min.min (-s0 * z) (sin (z + 1/10))

/-- The counterexample: the `(2π+1/5)`-periodic extension of `F` on `[-(π+1/10), π+1/10]`. -/
noncomputable def ex (x : ℝ) : ℝ := F (x - round (x / (2 * π + 1/5)) * (2 * π + 1/5))

lemma F_pos {z : ℝ} (hz : 0 ≤ z) : F z = Max.max (-s0 * z) (sin (z - 1/10)) := ite_eq_left hz

lemma F_odd (z : ℝ) : F (-z) = - F z := by
  have key : ∀ z, 0 < z → F (-z) = - F z := by
    intro z hz
    unfold F
    rw [ite_eq_right (by linarith), ite_eq_left hz.le, ← min_neg_neg,
      show -z + 1/10 = -(z - 1/10) by ring, sin_neg, mul_neg]
  rcases lt_trichotomy z 0 with h | h | h
  · have := key (-z) (by linarith)
    rw [neg_neg] at this; linarith
  · subst h
    have : F 0 = 0 := by
      rw [F_pos le_rfl, mul_zero, max_eq_left]
      rw [zero_sub, sin_neg]
      linarith [sin_pos_of_pos_of_lt_pi (x := 1/10) (by norm_num) (by linarith [pi_lo])]
    simp [this]
  · exact key z h

lemma F_zero : F 0 = 0 := by
  have := F_odd 0; rw [neg_zero] at this; linarith

lemma F_lip_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : |F b - F a| ≤ 9 * (b - a) := by
  rw [F_pos ha, F_pos (ha.trans hab)]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [abs_le]; constructor <;> nlinarith [s0_gt, s0_lt]
  · refine (abs_sin_sub_sin_le _ _).trans ?_
    rw [abs_of_nonneg (by linarith)]; linarith

lemma F_lip {a b : ℝ} (hab : a ≤ b) : |F b - F a| ≤ 9 * (b - a) := by
  rcases le_total 0 a with ha | ha
  · exact F_lip_pos ha hab
  · rcases le_total b 0 with hb | hb
    · have := F_lip_pos (a := -b) (b := -a) (by linarith) (by linarith)
      rw [F_odd, F_odd] at this
      rw [show F b - F a = -F a - -F b by ring]; linarith
    · have h1 := F_lip_pos (a := 0) (b := -a) le_rfl (by linarith)
      have h2 := F_lip_pos (a := 0) (b := b) le_rfl hb
      rw [F_odd, F_zero] at h1
      rw [F_zero] at h2
      rw [abs_le] at *
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma F_L : F (π + 1/10) = 0 := by
  have p1 := pi_lo
  rw [F_pos (by linarith), show π + 1/10 - 1/10 = π by ring, sin_pi, max_eq_right]
  nlinarith [s0_gt]

lemma F_L' : F (-(π + 1/10)) = 0 := by rw [F_odd, F_L, neg_zero]

lemma round_near (x : ℝ) :
    |x - round (x / (2 * π + 1/5)) * (2 * π + 1/5)| ≤ π + 1/10 := by
  have p1 := pi_lo
  have hP : (0:ℝ) < 2 * π + 1/5 := by linarith
  have hz := abs_sub_round (x / (2 * π + 1/5))
  have : x - round (x / (2 * π + 1/5)) * (2 * π + 1/5)
      = (x / (2 * π + 1/5) - round (x / (2 * π + 1/5))) * (2 * π + 1/5) := by field_simp
  rw [this, abs_mul, abs_of_pos hP]; nlinarith

lemma ex_eq (x : ℝ) (n : ℤ) (hn : |x - n * (2 * π + 1/5)| ≤ π + 1/10) :
    ex x = F (x - n * (2 * π + 1/5)) := by
  have p1 := pi_lo
  have hm := round_near x
  unfold ex
  set m := round (x / (2 * π + 1/5))
  rw [abs_le] at hn hm
  rcases lt_trichotomy m n with h | h | h
  · have h1 : (m:ℝ) + 1 ≤ n := by exact_mod_cast h
    have e1 : x - m * (2 * π + 1/5) = π + 1/10 := by nlinarith [hn.1, hm.2]
    have e2 : x - n * (2 * π + 1/5) = -(π + 1/10) := by nlinarith [hn.1, hm.2]
    rw [e1, e2, F_L, F_L']
  · rw [h]
  · have h1 : (n:ℝ) + 1 ≤ m := by exact_mod_cast h
    have e1 : x - m * (2 * π + 1/5) = -(π + 1/10) := by nlinarith [hn.2, hm.1]
    have e2 : x - n * (2 * π + 1/5) = π + 1/10 := by nlinarith [hn.2, hm.1]
    rw [e1, e2, F_L, F_L']

lemma ex_lip {x y : ℝ} (hxy : x ≤ y) : |ex y - ex x| ≤ 9 * (y - x) := by
  have p1 := pi_lo
  have hx := round_near x
  have hy := round_near y
  have hmono : round (x / (2 * π + 1/5)) ≤ round (y / (2 * π + 1/5)) := by
    rw [round_eq, round_eq]
    apply Int.floor_mono
    have := div_le_div_of_nonneg_right hxy (show (0:ℝ) ≤ 2 * π + 1/5 by linarith)
    linarith
  unfold ex
  set n := round (x / (2 * π + 1/5))
  set m := round (y / (2 * π + 1/5))
  rw [abs_le] at hx hy
  rcases eq_or_lt_of_le hmono with h | h
  · rw [← h]
    have := F_lip (a := x - n * (2 * π + 1/5)) (b := y - n * (2 * π + 1/5)) (by linarith)
    linarith
  · have h1 : (n:ℝ) + 1 ≤ m := by exact_mod_cast h
    have a1 := F_lip (a := x - n * (2 * π + 1/5)) (b := π + 1/10) hx.2
    have a2 := F_lip (a := -(π + 1/10)) (b := y - m * (2 * π + 1/5)) (by linarith [hy.1])
    rw [F_L] at a1
    rw [F_L'] at a2
    rw [abs_le] at *
    constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2]

lemma ex_good : Good ex := by
  have p1 := pi_lo
  have hsin : ∀ z, 1/100 ≤ z → z ≤ π + 1/10 → F z = sin (z - 1/10) := by
    intro z h1 h2
    rw [F_pos (by linarith)]
    apply max_eq_right
    rcases le_total z (1/10) with h3 | h3
    · have a1 : sin (1/10 - z) ≤ sin (9/100) :=
        sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have a2 : sin (z - 1/10) = - sin (1/10 - z) := by rw [← sin_neg]; congr 1; ring
      have a3 : sin (9/100) = s0 / 100 := by unfold s0; ring
      rw [a2]; nlinarith [s0_gt]
    · have := sin_nonneg_of_nonneg_of_le_pi (x := z - 1/10) (by linarith) (by linarith)
      nlinarith [s0_gt]
  have harc : ∀ z, 0 ≤ z → z ≤ 1/100 → F z = - s0 * z := by
    intro z h1 h2
    rw [F_pos h1]
    apply max_eq_left
    have a1 : sin (9/100) ≤ sin (1/10 - z) :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have a2 : sin (z - 1/10) = - sin (1/10 - z) := by rw [← sin_neg]; congr 1; ring
    have a3 : sin (9/100) = s0 / 100 := by unfold s0; ring
    rw [a2]; nlinarith [s0_gt]
  constructor
  · have : LipschitzWith 9 ex := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.dist_eq, Real.dist_eq]
      rcases le_total x y with h | h
      · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 h)]; exact ex_lip h
      · rw [abs_of_nonneg (sub_nonneg.2 h)]; exact ex_lip h
    exact this.continuous
  · intro x
    have hx := round_near x
    have e : -x - ((-round (x / (2 * π + 1/5)) : ℤ) : ℝ) * (2 * π + 1/5)
        = -(x - round (x / (2 * π + 1/5)) * (2 * π + 1/5)) := by push_cast; ring
    rw [ex_eq (-x) (-round (x / (2 * π + 1/5))) (by rw [e, abs_neg]; exact hx), e, F_odd]; rfl
  · intro x
    have hx := round_near x
    have e : x + (2 * π + 1/5) - ((round (x / (2 * π + 1/5)) + 1 : ℤ) : ℝ) * (2 * π + 1/5)
        = x - round (x / (2 * π + 1/5)) * (2 * π + 1/5) := by push_cast; ring
    rw [ex_eq _ (round (x / (2 * π + 1/5)) + 1) (by rw [e]; exact hx), e]; rfl
  · intro x hx
    have hx' := abs_le.1 hx
    have := ex_eq x 0 (by rw [abs_le]; push_cast; constructor <;> linarith [hx'.1, hx'.2])
    rw [this]
    simp only [Int.cast_zero, zero_mul, sub_zero]
    rcases le_total 0 x with h | h
    · exact harc x h hx'.2
    · have := harc (-x) (by linarith) (by linarith [hx'.1])
      rw [F_odd] at this; linarith
  · intro x h1 h2
    rcases le_total x (π + 1/10) with h | h
    · have := ex_eq x 0 (by rw [abs_le]; push_cast; constructor <;> linarith)
      rw [this]
      simp only [Int.cast_zero, zero_mul, sub_zero]
      exact hsin x h1 h
    · have := ex_eq x 1 (by rw [abs_le]; push_cast; constructor <;> linarith)
      rw [this]
      have e : x - ((1:ℤ):ℝ) * (2 * π + 1/5) = -(2 * π + 1/5 - x) := by push_cast; ring
      rw [e, F_odd, hsin _ (by linarith) (by linarith), ← sin_neg,
        show -(2 * π + 1/5 - x - 1/10) = (x - 1/10) - 2 * π by ring, sin_sub_two_pi]

lemma ex_bdd (x : ℝ) : |ex x| ≤ 36 := by
  have hx := abs_le.1 (round_near x)
  have p2 := pi_hi
  unfold ex
  set z := x - round (x / (2 * π + 1/5)) * (2 * π + 1/5)
  rcases le_total 0 z with h | h
  · have := F_lip h
    rw [F_zero, sub_zero] at this; linarith [hx.2]
  · have := F_lip h
    rw [F_zero, zero_sub, abs_neg] at this; linarith [hx.1]

lemma ex_not_sin (a b c d : ℝ) (h : ∀ x, ex x = a + b * sin (c * x + d)) : False := by
  have p1 := pi_lo
  have g := ex_good
  have hd : HasDerivAt ex (b * (cos (c * (1/100) + d) * (c * 1))) (1/100) := by
    have : ex = fun x => a + b * sin (c * x + d) := funext h
    rw [this]
    exact (((((hasDerivAt_id (1/100:ℝ)).const_mul c).add_const d).sin).const_mul b).const_add a
  have h1 : HasDerivWithinAt ex (-s0) (Icc 0 (1/100)) (1/100) := by
    have : HasDerivAt (fun x : ℝ => -s0 * x) (-s0) (1/100) := by
      simpa using (hasDerivAt_id (1/100:ℝ)).const_mul (-s0)
    exact this.hasDerivWithinAt.congr
      (fun x hx => g.arc x (abs_le.2 ⟨by linarith [hx.1], hx.2⟩)) (g.arc _ (by norm_num [abs_le]))
  have h2 : HasDerivWithinAt ex (cos (1/100 - 1/10)) (Icc (1/100) 1) (1/100) := by
    have : HasDerivAt (fun x : ℝ => sin (x - 1/10)) (cos (1/100 - 1/10)) (1/100) :=
      (hasDerivAt_sin _).comp_sub_const _ _
    exact this.hasDerivWithinAt.congr
      (fun x hx => g.sn x hx.1 (by linarith [hx.2])) (g.sn _ le_rfl (by linarith))
  have u1 := (uniqueDiffOn_Icc (show (0:ℝ) < 1/100 by norm_num) (1/100) (by norm_num)).eq_deriv _
    h1 hd.hasDerivWithinAt
  have u2 := (uniqueDiffOn_Icc (show (1/100:ℝ) < 1 by norm_num) (1/100) (by norm_num)).eq_deriv _
    h2 hd.hasDerivWithinAt
  have hc : 0 < cos (1/100 - 1/10) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  linarith [s0_gt]

open scoped NNReal

lemma ex_holder (α : ℝ≥0) (h0 : 0 < α) (h1 : α ≤ 1) : ∃ C : ℝ≥0, HolderWith C α ex := by
  refine ⟨72, ?_⟩
  intro x y
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hl : dist (ex x) (ex y) ≤ 9 * dist x y := by
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total x y with h | h
    · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 h)]; exact ex_lip h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]; exact ex_lip h
  have h72 : ((72:ℝ≥0):ℝ) = 72 := by norm_num
  rw [h72]
  have hα : (0:ℝ) < α := by exact_mod_cast h0
  have hα1 : (α:ℝ) ≤ 1 := by exact_mod_cast h1
  rcases le_total (dist x y) 1 with h | h
  · have : dist x y ≤ dist x y ^ (α:ℝ) := by
      rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h3 | h3
      · rw [← h3]; exact Real.rpow_nonneg le_rfl _
      · calc dist x y = dist x y ^ (1:ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge h3 h hα1
    have := dist_nonneg (x := x) (y := y)
    nlinarith
  · have h3 : 1 ≤ dist x y ^ (α:ℝ) := Real.one_le_rpow h hα.le
    have h4 : dist (ex x) (ex y) ≤ 72 := by
      rw [Real.dist_eq]
      have a1 := abs_le.1 (ex_bdd x)
      have a2 := abs_le.1 (ex_bdd y)
      rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    linarith

/-- The answer is negative for every exponent. -/
theorem solution : ¬ statement := by
  rintro ⟨α, h0, h1, H⟩
  have hfin := freq_finite ex_good ex_bdd
  obtain ⟨a, b, c, d, h⟩ := H ex (ex_holder α h0 h1)
    ⟨2 * π + 1/5, by linarith [pi_lo], ex_good.per⟩ (by
      refine hfin.union (hfin.subset ?_)
      rintro _ ⟨x, rfl⟩
      exact ⟨-x, (freq_neg ex_good x).symm⟩)
  exact ex_not_sin a b c d h

end Problems.A2610_24953_04
