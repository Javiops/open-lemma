import Mathlib

/-!
# ℓ₁ projection of the uniform law onto `𝓜_{n,n}` (arXiv:2609.38243, Conjecture 4.7)

Source: N. Metya, S. Mukherjee, *Approximate Uniformity in Finite Convolution Models*,
arXiv:2609.38243 (v1), Section 4.3, Conjecture 4.7.
-/

namespace Problems.A2609_38243_01

/-- The probability simplex `Δ_{n-1}`: probability vectors on `{0, 1, …, n-1}`. -/
def simplex (n : ℕ) : Set (Fin n → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- The convolution `p * q ∈ ℝ^{2n-1}`, `(p * q)_k = ∑_{i + j = k} p_i q_j` for
`k = 0, …, 2n-2` (the law of `X + Y` for independent `X ∼ p`, `Y ∼ q`). -/
def conv (n : ℕ) (p q : Fin n → ℝ) (k : Fin (2 * n - 1)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if (i : ℕ) + j = k then p i * q j else 0

/-- `‖r - u‖₁` where `u = (2n-1)⁻¹ (1, …, 1)` is the uniform law on `{0, …, 2n-2}`. -/
noncomputable def distToUniform (n : ℕ) (r : Fin (2 * n - 1) → ℝ) : ℝ :=
  ∑ k, |r k - 1 / (2 * (n : ℝ) - 1)|

/-- **Conjecture 4.7 of arXiv:2609.38243 (Metya–Mukherjee).** Original text: "The optimal value
of (21) is $(2n-1)^{-1}$ for $n\geq 3$", where (21) is the $\ell_1$ projection problem
$\min_{\mathbf r\in\mathcal M_{n,n}}\lVert\mathbf r-\mathbf u\rVert_1$, with
$\mathcal M_{n,n}=\{\mathbf p*\mathbf q : \mathbf p,\mathbf q\in\Delta_{n-1}\}$ and
$\mathbf u\in\Delta_{2n-2}$ the uniform law.

Modelling choices:
* a probability vector on `{0, …, n-1}` is a function `Fin n → ℝ` in `simplex n`;
* `𝓜_{n,n}` and the minimum are expressed by `IsLeast` on the set of values
  `‖p * q - u‖₁` over `p, q ∈ Δ_{n-1}`: the value `1/(2n-1)` is attained and is a lower bound
  (this is exactly "the optimal value is `(2n-1)⁻¹`"). -/
def statement : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    IsLeast {d : ℝ | ∃ p ∈ simplex n, ∃ q ∈ simplex n, d = distToUniform n (conv n p q)}
      (1 / (2 * (n : ℝ) - 1))

end Problems.A2609_38243_01
