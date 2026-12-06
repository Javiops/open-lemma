import Problems.A2605_20831_01.Statement

/-!
# Solution of 2605.20831-01 (Pythagorean walks on ℤ²)

Every `(g, h) ∈ ℤ²` other than `(0, 0)` and the 16 listed vectors is a sum of two Pythagorean
vectors.

**Idea.** Write `z = (g, h)` as `u + v` with `u, v ∈ ℤ²` of integer lengths `r0 = |u|` and
`r0 - δ = |v|`, where `u` or `v` may lie on an axis (a *degenerate seed*). The points
`P = (x, y)` with `x² + y² = r²` and `|z - P| = r - δ` form the conic
`{x² + y² = r²} ∩ {g x + h y - δ r = D / 2}` with `D = g² + h² - δ²`. Its integral automorphisms
come from the Pell equation `t² - D s² = 1` (they are the automorphs of the binary quadratic
form `(δ+g) p² + 2 h p q + (δ-g) q²`, acting on `[[r+x, y], [y, r-x]]`), so they are given by
explicit polynomials `LX`, `LY`, `LR`. If `D > 0` is not a square there are infinitely many Pell
solutions. A nonzero binary quadratic form vanishes at at most two of them with `t > 0`, and
each of the four degeneracy conditions `x = 0`, `y = 0`, `x = g`, `y = h` is such a form that is
not identically zero. So one of nine Pell solutions gives `z = P + (z - P)`, both summands
Pythagorean. Seeds with `D` strictly between consecutive squares exist for every
`(g, h) ∉ E ∪ {0}` (`main_pos`); the rest is symmetry.
-/

namespace Problems.A2605_20831_01


/-- `D` is not a square if it lies strictly between `k^2` and `(k+2)^2` and is not `(k+1)^2`. -/
theorem not_sq {D k : ℤ} (hk : 0 ≤ k) (h1 : k ^ 2 < D) (h2 : D < (k + 2) ^ 2)
    (h3 : D ≠ (k + 1) ^ 2) : ¬ IsSquare D := by
  rintro ⟨r, hr⟩
  have hr' : D = |r| ^ 2 := by rw [sq_abs, sq, hr]
  have ha : 0 ≤ |r| := abs_nonneg r
  have hlo : k < |r| := by
    by_contra hc
    rw [not_lt] at hc
    have : |r| ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ ha hc 2
    linarith
  have hhi : |r| < k + 2 := by
    by_contra hc
    rw [not_lt] at hc
    have : (k + 2) ^ 2 ≤ |r| ^ 2 := pow_le_pow_left₀ (by linarith) hc 2
    linarith
  have : |r| = k + 1 := by omega
  exact h3 (by rw [hr', this])

/-- Distinct Pell solutions with positive `t` are not proportional. -/
theorem nonprop {D t1 s1 t2 s2 : ℤ} (p1 : t1 ^ 2 - D * s1 ^ 2 = 1) (p2 : t2 ^ 2 - D * s2 ^ 2 = 1)
    (ht1 : 0 < t1) (ht2 : 0 < t2) (hs : s1 ≠ s2) : s1 * t2 - s2 * t1 ≠ 0 := by
  intro h
  have e : s1 * t2 = s2 * t1 := by linarith
  have e2 : (s1 * t2) ^ 2 = (s2 * t1) ^ 2 := by rw [e]
  have e3 : s1 ^ 2 = s2 ^ 2 := by
    have : s1 ^ 2 * t2 ^ 2 = s2 ^ 2 * t1 ^ 2 := by rw [← mul_pow, ← mul_pow, e2]
    have ht1' : t1 ^ 2 = 1 + D * s1 ^ 2 := by linarith
    have ht2' : t2 ^ 2 = 1 + D * s2 ^ 2 := by linarith
    rw [ht1', ht2'] at this
    linarith
  have e4 : (s1 - s2) * (s1 + s2) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.mp e4 with h4 | h4
  · exact hs (by linarith)
  · have hs1 : s1 = -s2 := by linarith
    rw [hs1] at e
    have : s2 * (t1 + t2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h5 | h5
    · exact hs (by rw [hs1, h5]; ring)
    · linarith

/-- A binary quadratic form vanishing at three pairwise distinct Pell solutions (with positive
`t`) has vanishing `t^2` and `t s` coefficients. -/
theorem three {D α β γ t1 s1 t2 s2 t3 s3 : ℤ}
    (p1 : t1 ^ 2 - D * s1 ^ 2 = 1) (p2 : t2 ^ 2 - D * s2 ^ 2 = 1) (p3 : t3 ^ 2 - D * s3 ^ 2 = 1)
    (ht1 : 0 < t1) (ht2 : 0 < t2) (ht3 : 0 < t3) (d12 : s1 ≠ s2) (d13 : s1 ≠ s3) (d23 : s2 ≠ s3)
    (e1 : α * t1 ^ 2 + β * (t1 * s1) + γ * s1 ^ 2 = 0)
    (e2 : α * t2 ^ 2 + β * (t2 * s2) + γ * s2 ^ 2 = 0)
    (e3 : α * t3 ^ 2 + β * (t3 * s3) + γ * s3 ^ 2 = 0) : α = 0 ∧ β = 0 := by
  have n12 := nonprop p1 p2 ht1 ht2 d12
  have n13 := nonprop p1 p3 ht1 ht3 d13
  have n23 := nonprop p2 p3 ht2 ht3 d23
  have hdet : (s1 * t2 - s2 * t1) * (s1 * t3 - s3 * t1) * (s2 * t3 - s3 * t2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero n12 n13) n23
  have hα : α * ((s1 * t2 - s2 * t1) * (s1 * t3 - s3 * t1) * (s2 * t3 - s3 * t2)) = 0 := by
    linear_combination (s2 * s3 * (s2 * t3 - s3 * t2)) * e1
      - (s1 * s3 * (s1 * t3 - s3 * t1)) * e2 + (s1 * s2 * (s1 * t2 - s2 * t1)) * e3
  have hβ : β * ((s1 * t2 - s2 * t1) * (s1 * t3 - s3 * t1) * (s2 * t3 - s3 * t2)) = 0 := by
    linear_combination (-(s2 * t3 - s3 * t2) * (s2 * t3 + s3 * t2)) * e1
      + ((s1 * t3 - s3 * t1) * (s1 * t3 + s3 * t1)) * e2
      - ((s1 * t2 - s2 * t1) * (s1 * t2 + s2 * t1)) * e3
  exact ⟨(mul_eq_zero.mp hα).resolve_right hdet, (mul_eq_zero.mp hβ).resolve_right hdet⟩


/-- The lifted point: image of the seed `(x0, y0, r0)` under the automorph attached to `(t, s)`. -/
def LX (g h δ x0 y0 r0 t s : ℤ) : ℤ :=
  t ^ 2 * x0 + 2 * (δ * y0 - h * r0) * (t * s) +
    ((h ^ 2 - g ^ 2 - δ ^ 2) * x0 - 2 * g * h * y0 + 2 * δ * g * r0) * s ^ 2

def LY (g h δ x0 y0 r0 t s : ℤ) : ℤ :=
  t ^ 2 * y0 + 2 * (g * r0 - δ * x0) * (t * s) +
    ((g ^ 2 - h ^ 2 - δ ^ 2) * y0 - 2 * g * h * x0 + 2 * δ * h * r0) * s ^ 2

def LR (g h δ x0 y0 r0 t s : ℤ) : ℤ :=
  t ^ 2 * r0 + 2 * (g * y0 - h * x0) * (t * s) +
    ((g ^ 2 + h ^ 2 + δ ^ 2) * r0 - 2 * δ * g * x0 - 2 * δ * h * y0) * s ^ 2

theorem lift_eq1 {g h δ x0 y0 r0 t s : ℤ} (h1 : x0 ^ 2 + y0 ^ 2 = r0 ^ 2) :
    LX g h δ x0 y0 r0 t s ^ 2 + LY g h δ x0 y0 r0 t s ^ 2 = LR g h δ x0 y0 r0 t s ^ 2 := by
  unfold LX LY LR
  linear_combination (t ^ 2 - (g ^ 2 + h ^ 2 - δ ^ 2) * s ^ 2) ^ 2 * h1

theorem lift_eq2 {g h δ x0 y0 r0 t s : ℤ}
    (h2 : (g - x0) ^ 2 + (h - y0) ^ 2 = (r0 - δ) ^ 2)
    (p : t ^ 2 - (g ^ 2 + h ^ 2 - δ ^ 2) * s ^ 2 = 1) :
    (g - LX g h δ x0 y0 r0 t s) ^ 2 + (h - LY g h δ x0 y0 r0 t s) ^ 2 =
      (LR g h δ x0 y0 r0 t s - δ) ^ 2 := by
  unfold LX LY LR
  linear_combination
    ((x0 ^ 2 + y0 ^ 2 - r0 ^ 2) * (t ^ 2 - (g ^ 2 + h ^ 2 - δ ^ 2) * s ^ 2 + 1)
      - 2 * (g * x0 + h * y0 - δ * r0)) * p + h2

/-- From the seed equations: `2 (g x0 + h y0 - δ r0) = D`. -/
theorem seed_lin {g h δ x0 y0 r0 : ℤ} (h1 : x0 ^ 2 + y0 ^ 2 = r0 ^ 2)
    (h2 : (g - x0) ^ 2 + (h - y0) ^ 2 = (r0 - δ) ^ 2) :
    2 * (g * x0 + h * y0 - δ * r0) = g ^ 2 + h ^ 2 - δ ^ 2 := by
  linear_combination h1 - h2

theorem badX {g h δ x0 y0 r0 : ℤ} (h1 : x0 ^ 2 + y0 ^ 2 = r0 ^ 2)
    (h2 : (g - x0) ^ 2 + (h - y0) ^ 2 = (r0 - δ) ^ 2) (hD : 0 < g ^ 2 + h ^ 2 - δ ^ 2)
    (hα : x0 = 0) (hβ : 2 * (δ * y0 - h * r0) = 0) : False := by
  have hl := seed_lin h1 h2
  subst hα
  have hb : δ * y0 = h * r0 := by linarith
  have hy : (h * y0 - δ * r0) * y0 = 0 := by linear_combination h * h1 - r0 * hb
  have hr : (h * y0 - δ * r0) * r0 = 0 := by linear_combination δ * h1 - y0 * hb
  have hL : h * y0 - δ * r0 ≠ 0 := by intro hc; nlinarith
  have y0z := (mul_eq_zero.mp hy).resolve_left hL
  have r0z := (mul_eq_zero.mp hr).resolve_left hL
  exact hL (by rw [y0z, r0z]; ring)

theorem badY {g h δ x0 y0 r0 : ℤ} (h1 : x0 ^ 2 + y0 ^ 2 = r0 ^ 2)
    (h2 : (g - x0) ^ 2 + (h - y0) ^ 2 = (r0 - δ) ^ 2) (hD : 0 < g ^ 2 + h ^ 2 - δ ^ 2)
    (hα : y0 = 0) (hβ : 2 * (g * r0 - δ * x0) = 0) : False := by
  have hl := seed_lin h1 h2
  subst hα
  have hb : δ * x0 = g * r0 := by linarith
  have hx : (g * x0 - δ * r0) * x0 = 0 := by linear_combination g * h1 - r0 * hb
  have hr : (g * x0 - δ * r0) * r0 = 0 := by linear_combination δ * h1 - x0 * hb
  have hL : g * x0 - δ * r0 ≠ 0 := by intro hc; nlinarith
  have x0z := (mul_eq_zero.mp hx).resolve_left hL
  have r0z := (mul_eq_zero.mp hr).resolve_left hL
  exact hL (by rw [x0z, r0z]; ring)

theorem badXg {g h δ x0 y0 r0 : ℤ} (h1 : x0 ^ 2 + y0 ^ 2 = r0 ^ 2)
    (h2 : (g - x0) ^ 2 + (h - y0) ^ 2 = (r0 - δ) ^ 2) (hD : 0 < g ^ 2 + h ^ 2 - δ ^ 2)
    (hns : ¬ IsSquare (g ^ 2 + h ^ 2 - δ ^ 2))
    (hα : x0 - g = 0) (hβ : 2 * (δ * y0 - h * r0) = 0) : False := by
  have hx : x0 = g := by linarith
  subst hx
  have hb : δ * y0 = h * r0 := by linarith
  have e : (h - y0 - (r0 - δ)) * (h - y0 + (r0 - δ)) = 0 := by linear_combination h2
  have key : (h ^ 2 - δ ^ 2) * (δ - r0) = 0 := by
    rcases mul_eq_zero.mp e with e | e
    · have : y0 = h - r0 + δ := by linarith
      subst this
      linear_combination (h - δ) * hb
    · have : y0 = h + r0 - δ := by linarith
      subst this
      linear_combination (h + δ) * hb
  rcases mul_eq_zero.mp key with k | k
  · exact hns ⟨x0, by linear_combination k⟩
  · have hr : r0 = δ := by linarith
    subst hr
    have : (h - y0) ^ 2 = 0 := by linarith
    have hy : y0 = h := by nlinarith
    subst hy
    linarith

theorem badYh {g h δ x0 y0 r0 : ℤ} (h1 : x0 ^ 2 + y0 ^ 2 = r0 ^ 2)
    (h2 : (g - x0) ^ 2 + (h - y0) ^ 2 = (r0 - δ) ^ 2) (hD : 0 < g ^ 2 + h ^ 2 - δ ^ 2)
    (hns : ¬ IsSquare (g ^ 2 + h ^ 2 - δ ^ 2))
    (hα : y0 - h = 0) (hβ : 2 * (g * r0 - δ * x0) = 0) : False := by
  have hy : y0 = h := by linarith
  subst hy
  have hb : δ * x0 = g * r0 := by linarith
  have e : (g - x0 - (r0 - δ)) * (g - x0 + (r0 - δ)) = 0 := by linear_combination h2
  have key : (g ^ 2 - δ ^ 2) * (δ - r0) = 0 := by
    rcases mul_eq_zero.mp e with e | e
    · have : x0 = g - r0 + δ := by linarith
      subst this
      linear_combination (g - δ) * hb
    · have : x0 = g + r0 - δ := by linarith
      subst this
      linear_combination (g + δ) * hb
  rcases mul_eq_zero.mp key with k | k
  · exact hns ⟨y0, by linear_combination k⟩
  · have hr : r0 = δ := by linarith
    subst hr
    have : (g - x0) ^ 2 = 0 := by linarith
    have hx : x0 = g := by nlinarith
    subst hx
    linarith

/-- At most two of nine distinct Pell solutions make a binary quadratic form vanish, unless its
`t^2` and `t s` coefficients both vanish. -/
theorem card_bad {D α β γ : ℤ} (T S F : Fin 9 → ℤ)
    (hF : ∀ k, F k = α * T k ^ 2 + β * (T k * S k) + γ * S k ^ 2)
    (hP : ∀ k, T k ^ 2 - D * S k ^ 2 = 1)
    (hT : ∀ k, 0 < T k) (hS : Function.Injective S) (hne : ¬ (α = 0 ∧ β = 0)) :
    (Finset.univ.filter (fun k => F k = 0)).card ≤ 2 := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨k1, hk1, k2, hk2, k3, hk3, h12, h13, h23⟩ := Finset.two_lt_card.mp hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2 hk3
  rw [hF] at hk1 hk2 hk3
  exact hne (three (hP k1) (hP k2) (hP k3) (hT k1) (hT k2) (hT k3)
    (fun e => h12 (hS e)) (fun e => h13 (hS e)) (fun e => h23 (hS e)) hk1 hk2 hk3)

/-- **Pell lift.** A degenerate seed `z = u + v` with `|u| = r0`, `|v| = r0 - δ` integers and
`D = g^2 + h^2 - δ^2` positive and not a square yields a decomposition of `z = (g, h)` into
two Pythagorean vectors. -/
theorem lift {g h δ x0 y0 r0 : ℤ} (h1 : x0 ^ 2 + y0 ^ 2 = r0 ^ 2)
    (h2 : (g - x0) ^ 2 + (h - y0) ^ 2 = (r0 - δ) ^ 2) (hD : 0 < g ^ 2 + h ^ 2 - δ ^ 2)
    (hns : ¬ IsSquare (g ^ 2 + h ^ 2 - δ ^ 2)) :
    ∃ x y : ℤ, (x ≠ 0 ∧ y ≠ 0 ∧ IsSquare (x ^ 2 + y ^ 2)) ∧
      (g - x ≠ 0 ∧ h - y ≠ 0 ∧ IsSquare ((g - x) ^ 2 + (h - y) ^ 2)) := by
  obtain ⟨a, ha⟩ := Pell.IsFundamental.exists_of_not_isSquare hD hns
  let T : Fin 9 → ℤ := fun k => (a ^ ((k : ℕ) : ℤ)).x
  let S : Fin 9 → ℤ := fun k => (a ^ ((k : ℕ) : ℤ)).y
  have hP : ∀ k, T k ^ 2 - (g ^ 2 + h ^ 2 - δ ^ 2) * S k ^ 2 = 1 :=
    fun k => (a ^ ((k : ℕ) : ℤ)).prop
  have hT : ∀ k, 0 < T k := fun k => Pell.Solution₁.x_zpow_pos ha.x_pos _
  have hS : Function.Injective S := by
    intro k1 k2 e
    have := ha.y_strictMono.injective e
    exact Fin.ext (by exact_mod_cast this)
  let X : Fin 9 → ℤ := fun k => LX g h δ x0 y0 r0 (T k) (S k)
  let Y : Fin 9 → ℤ := fun k => LY g h δ x0 y0 r0 (T k) (S k)
  let Xg : Fin 9 → ℤ := fun k => LX g h δ x0 y0 r0 (T k) (S k) - g
  let Yh : Fin 9 → ℤ := fun k => LY g h δ x0 y0 r0 (T k) (S k) - h
  have cX := card_bad (α := x0) (β := 2 * (δ * y0 - h * r0))
    (γ := (h ^ 2 - g ^ 2 - δ ^ 2) * x0 - 2 * g * h * y0 + 2 * δ * g * r0)
    T S X (fun k => by simp only [X, LX]; ring) hP hT hS (fun hc => badX h1 h2 hD hc.1 hc.2)
  have cY := card_bad (α := y0) (β := 2 * (g * r0 - δ * x0))
    (γ := (g ^ 2 - h ^ 2 - δ ^ 2) * y0 - 2 * g * h * x0 + 2 * δ * h * r0)
    T S Y (fun k => by simp only [Y, LY]; ring) hP hT hS (fun hc => badY h1 h2 hD hc.1 hc.2)
  have cXg := card_bad (α := x0 - g) (β := 2 * (δ * y0 - h * r0))
    (γ := (h ^ 2 - g ^ 2 - δ ^ 2) * x0 - 2 * g * h * y0 + 2 * δ * g * r0
      + g * (g ^ 2 + h ^ 2 - δ ^ 2))
    T S Xg (fun k => by simp only [Xg, LX]; linear_combination g * hP k) hP hT hS
    (fun hc => badXg h1 h2 hD hns hc.1 hc.2)
  have cYh := card_bad (α := y0 - h) (β := 2 * (g * r0 - δ * x0))
    (γ := (g ^ 2 - h ^ 2 - δ ^ 2) * y0 - 2 * g * h * x0 + 2 * δ * h * r0
      + h * (g ^ 2 + h ^ 2 - δ ^ 2))
    T S Yh (fun k => by simp only [Yh, LY]; linear_combination h * hP k) hP hT hS
    (fun hc => badYh h1 h2 hD hns hc.1 hc.2)
  have hgood : ∃ k : Fin 9, X k ≠ 0 ∧ Y k ≠ 0 ∧ Xg k ≠ 0 ∧ Yh k ≠ 0 := by
    by_contra hc
    have hsub : (Finset.univ : Finset (Fin 9)) ⊆
        ((Finset.univ.filter (fun k => X k = 0) ∪ Finset.univ.filter (fun k => Y k = 0))
          ∪ Finset.univ.filter (fun k => Xg k = 0)) ∪ Finset.univ.filter (fun k => Yh k = 0) := by
      intro k _
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases e1 : X k = 0
      · exact Or.inl (Or.inl (Or.inl e1))
      by_cases e2 : Y k = 0
      · exact Or.inl (Or.inl (Or.inr e2))
      by_cases e3 : Xg k = 0
      · exact Or.inl (Or.inr e3)
      by_cases e4 : Yh k = 0
      · exact Or.inr e4
      exact absurd ⟨k, e1, e2, e3, e4⟩ hc
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_union_le
      ((Finset.univ.filter (fun k => X k = 0) ∪ Finset.univ.filter (fun k => Y k = 0))
          ∪ Finset.univ.filter (fun k => Xg k = 0)) (Finset.univ.filter (fun k => Yh k = 0))
    have hc3 := Finset.card_union_le
      (Finset.univ.filter (fun k => X k = 0) ∪ Finset.univ.filter (fun k => Y k = 0))
      (Finset.univ.filter (fun k => Xg k = 0))
    have hc4 := Finset.card_union_le
      (Finset.univ.filter (fun k => X k = 0)) (Finset.univ.filter (fun k => Y k = 0))
    simp only [Finset.card_univ, Fintype.card_fin] at hc1
    omega
  obtain ⟨k, e1, e2, e3, e4⟩ := hgood
  refine ⟨X k, Y k, ⟨e1, e2, ⟨LR g h δ x0 y0 r0 (T k) (S k), ?_⟩⟩,
    ⟨?_, ?_, ⟨LR g h δ x0 y0 r0 (T k) (S k) - δ, ?_⟩⟩⟩
  · simp only [X, Y]; rw [lift_eq1 h1]; ring
  · intro e; apply e3; simp only [Xg]; linarith [e]
  · intro e; apply e4; simp only [Yh]; linarith [e]
  · simp only [X, Y]; rw [lift_eq2 h2 (hP k)]; ring

/-- `(g, h)` is a sum of two Pythagorean vectors. -/
def Rep (g h : ℤ) : Prop :=
  ∃ a b c d : ℤ, (a ≠ 0 ∧ b ≠ 0 ∧ IsSquare (a ^ 2 + b ^ 2)) ∧
    (c ≠ 0 ∧ d ≠ 0 ∧ IsSquare (c ^ 2 + d ^ 2)) ∧ a + c = g ∧ b + d = h

theorem rep_of_seed {g h δ x0 y0 r0 : ℤ} (h1 : x0 ^ 2 + y0 ^ 2 = r0 ^ 2)
    (h2 : (g - x0) ^ 2 + (h - y0) ^ 2 = (r0 - δ) ^ 2) (hD : 0 < g ^ 2 + h ^ 2 - δ ^ 2)
    (hns : ¬ IsSquare (g ^ 2 + h ^ 2 - δ ^ 2)) : Rep g h := by
  obtain ⟨x, y, hxy, hgh⟩ := lift h1 h2 hD hns
  exact ⟨x, y, g - x, h - y, hxy, hgh, by ring, by ring⟩

theorem rep_neg_left {g h : ℤ} (r : Rep g h) : Rep (-g) h := by
  obtain ⟨a, b, c, d, ⟨ha, hb, hab⟩, ⟨hc, hd, hcd⟩, e1, e2⟩ := r
  exact ⟨-a, b, -c, d, ⟨neg_ne_zero.mpr ha, hb, by rwa [neg_sq]⟩,
    ⟨neg_ne_zero.mpr hc, hd, by rwa [neg_sq]⟩, by rw [← e1]; ring, e2⟩

theorem rep_swap {g h : ℤ} (r : Rep g h) : Rep h g := by
  obtain ⟨a, b, c, d, ⟨ha, hb, hab⟩, ⟨hc, hd, hcd⟩, e1, e2⟩ := r
  exact ⟨b, a, d, c, ⟨hb, ha, by rwa [add_comm]⟩, ⟨hd, hc, by rwa [add_comm]⟩, e2, e1⟩

theorem rep_neg_right {g h : ℤ} (r : Rep g h) : Rep g (-h) :=
  rep_swap (rep_neg_left (rep_swap r))

/-- The case `0 ≤ h ≤ g`. -/
theorem main_pos (g h : ℤ) (hh : 0 ≤ h) (hhg : h ≤ g) (n0 : ¬ (g = 0 ∧ h = 0))
    (n1 : ¬ (g = 1 ∧ h = 0)) (n2 : ¬ (g = 2 ∧ h = 0)) (n3 : ¬ (g = 2 ∧ h = 1)) : Rep g h := by
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' g
  · -- g = 2 m
    subst hm
    rcases (show h = 0 ∨ h = 1 ∨ 2 ≤ h by omega) with h0 | h0 | h0
    · -- (2m, 0) with m ≥ 2: seed (a,0) + (a+2,0), a = m - 1
      subst h0
      have hm2 : 2 ≤ m := by omega
      refine rep_of_seed (x0 := m - 1) (y0 := 0) (r0 := m - 1) (δ := -2)
        (by ring) (by ring) (by nlinarith) (not_sq (k := 2 * m - 1) (by omega) (by nlinarith)
          (by nlinarith) (by intro e; nlinarith))
    · subst h0
      rcases (show m = 1 ∨ 2 ≤ m by omega) with m1 | m2
      · exact absurd ⟨by omega, rfl⟩ n3
      · -- (2m, 1): seed (0, 2 - m^2) + (2m, m^2 - 1)
        refine rep_of_seed (x0 := 0) (y0 := 2 - m ^ 2) (r0 := m ^ 2 - 2) (δ := -3)
          (by ring) (by ring) (by nlinarith) (not_sq (k := 2 * m - 2) (by omega) (by nlinarith)
            (by nlinarith) (by intro e; have : 4 * m = 9 := by nlinarith
                               omega))
    · rcases (show m = 1 ∨ 2 ≤ m by omega) with m1 | m2
      · -- (2, 2)
        subst m1
        have : h = 2 := by omega
        subst this
        exact ⟨8, -6, -6, 8, ⟨by norm_num, by norm_num, ⟨10, by norm_num⟩⟩,
          ⟨by norm_num, by norm_num, ⟨10, by norm_num⟩⟩, by norm_num, by norm_num⟩
      · -- (2m, h), 2 ≤ h ≤ 2m: seed (0, b) + (2m, 1 - m^2), b = h + m^2 - 1
        refine rep_of_seed (x0 := 0) (y0 := h + m ^ 2 - 1) (r0 := h + m ^ 2 - 1) (δ := h - 2)
          (by ring) (by ring) (by nlinarith) (not_sq (k := 2 * m) (by omega) (by nlinarith)
            (by nlinarith) (by intro e; have : 4 * h - 4 = 4 * m + 1 := by nlinarith
                               omega))
  · -- g = 2 m + 1
    subst hm
    rcases (show h = 0 ∨ 1 ≤ h by omega) with h0 | h0
    · -- (2m+1, 0) with m ≥ 1: seed (m,0) + (m+1,0)
      subst h0
      have hm1 : 1 ≤ m := by omega
      refine rep_of_seed (x0 := m) (y0 := 0) (r0 := m) (δ := -1)
        (by ring) (by ring) (by nlinarith) (not_sq (k := 2 * m) (by omega) (by nlinarith)
          (by nlinarith) (by intro e; nlinarith))
    · rcases (show m = 0 ∨ 1 ≤ m by omega) with m0 | m1
      · -- (1, 1)
        subst m0
        have : h = 1 := by omega
        subst this
        exact ⟨4, -3, -3, 4, ⟨by norm_num, by norm_num, ⟨5, by norm_num⟩⟩,
          ⟨by norm_num, by norm_num, ⟨5, by norm_num⟩⟩, by norm_num, by norm_num⟩
      · -- (2m+1, h), 1 ≤ h ≤ 2m+1: seed (0, b) + (2m+1, -(2m^2+2m)), b = h + 2m^2 + 2m
        refine rep_of_seed (x0 := 0) (y0 := h + 2 * m ^ 2 + 2 * m)
          (r0 := h + 2 * m ^ 2 + 2 * m) (δ := h - 1)
          (by ring) (by ring) (by nlinarith) (not_sq (k := 2 * m + 1) (by omega) (by nlinarith)
            (by nlinarith) (by intro e; nlinarith))

theorem rep_nonneg (g h : ℤ) (hg : 0 ≤ g) (hh : 0 ≤ h) (n0 : ¬ (g = 0 ∧ h = 0))
    (n1 : ¬ (g = 1 ∧ h = 0)) (n1' : ¬ (g = 0 ∧ h = 1)) (n2 : ¬ (g = 2 ∧ h = 0))
    (n2' : ¬ (g = 0 ∧ h = 2)) (n3 : ¬ (g = 2 ∧ h = 1)) (n3' : ¬ (g = 1 ∧ h = 2)) : Rep g h := by
  rcases le_total h g with hle | hle
  · exact main_pos g h hh hle n0 n1 n2 n3
  · exact rep_swap (main_pos h g hg hle (by omega) (by omega) (by omega) (by omega))

theorem main (g h : ℤ) (hne : (g, h) ≠ (0, 0))
    (hnot : (g, h) ∉ [(1, 0), (-1, 0), (0, 1), (0, -1), (2, 0), (-2, 0), (0, 2), (0, -2),
      (2, 1), (2, -1), (-2, 1), (-2, -1), (1, 2), (1, -2), (-1, 2), (-1, -2)]) :
    (g ≠ 0 ∧ h ≠ 0 ∧ IsSquare (g ^ 2 + h ^ 2)) ∨
    ∃ a b c d : ℤ, (a ≠ 0 ∧ b ≠ 0 ∧ IsSquare (a ^ 2 + b ^ 2)) ∧
      (c ≠ 0 ∧ d ≠ 0 ∧ IsSquare (c ^ 2 + d ^ 2)) ∧ a + c = g ∧ b + d = h := by
  right
  have hne' : ¬ (g = 0 ∧ h = 0) := by
    rintro ⟨rfl, rfl⟩; exact hne rfl
  have key : ¬ (-2 ≤ g ∧ g ≤ 2 ∧ -2 ≤ h ∧ h ≤ 2 ∧ g ≠ h ∧ g ≠ -h) := by
    rintro ⟨a1, a2, a3, a4, a5, a6⟩
    interval_cases g <;> interval_cases h <;> simp_all
  clear hnot hne
  show Rep g h
  rcases le_total 0 g with hg | hg <;> rcases le_total 0 h with hh | hh
  · exact rep_nonneg g h hg hh (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  · have := rep_nonneg g (-h) hg (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    simpa using rep_neg_right this
  · have := rep_nonneg (-g) h (by omega) hh (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    simpa using rep_neg_left this
  · have := rep_nonneg (-g) (-h) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    simpa using rep_neg_left (rep_neg_right this)


theorem solution : statement := fun g h hne hnot => main g h hne hnot

end Problems.A2605_20831_01
