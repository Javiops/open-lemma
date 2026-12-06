import Mathlib

/-!
# Ternary Legendre pairs (arXiv 2611.31067, Kotsireas–Liu–Winterhof)

Source: I. S. Kotsireas, H. Liu, A. Winterhof, "$k$-ary Legendre pairs", arXiv:2611.31067.
-/

namespace Problems.A2611_31067_01

/-- The primitive cube root of unity `ξ₃ = exp(2πi/3)`. -/
noncomputable def xi3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

/-- Periodic autocorrelation of the sequence `a_j = ξ₃ ^ r_j` (`j = 0, …, ℓ-1`) at shift `s`,
`PAF(A, s) = ∑_{j=0}^{ℓ-1} a_j · conj(a_{j+s})`, indices read modulo `ℓ`. -/
noncomputable def paf (ℓ : ℕ) (r : ℕ → Fin 3) (s : ℕ) : ℂ :=
  ∑ j ∈ Finset.range ℓ, xi3 ^ (r j : ℕ) * starRingEnd ℂ (xi3 ^ (r ((j + s) % ℓ) : ℕ))

/-- `(A, B)` is a ternary Legendre pair of length `ℓ`: `PAF(A,s) + PAF(B,s) = -2` for every
`s = 1, …, ℓ-1`. Sequences are given by their exponent words `r_j ∈ {0,1,2}` (`a_j = ξ₃ ^ r_j`);
only the values at `j < ℓ` matter. -/
def IsTernaryLegendrePair (ℓ : ℕ) (A B : ℕ → Fin 3) : Prop :=
  ∀ s, 1 ≤ s → s < ℓ → paf ℓ A s + paf ℓ B s = -2

/-- **Conjecture (Kotsireas–Liu–Winterhof).** Original text (Closed Math rewrite of the paper's
conjecture): "Let $\xi_3=e^{2\pi i/3}$. For a sequence $A=(a_0,\dots,a_{\ell-1})$ with entries in
$\{1,\xi_3,\xi_3^2\}$ (often written by exponent words $r_j\in\{0,1,2\}$, $a_j=\xi_3^{r_j}$), its
periodic autocorrelation function is
$PAF(A,s)=\sum_{j=0}^{\ell-1} a_j\,\overline{a_{j+s}}$, indices mod $\ell$.
A pair $(A,B)$ of such sequences of length $\ell$ is a ternary Legendre pair if
$PAF(A,s)+PAF(B,s)=-2$ for all $s=1,\dots,\ell-1$. [...]
Conjecture (Kotsireas–Liu–Winterhof): for every positive integer $\ell\equiv 2\pmod 3$ there is a
ternary Legendre pair of length $\ell$."
(The paper's abstract: "We conjecture that ternary Legendre pairs exist for every admissible
length", admissible meaning $\ell \equiv -1 \pmod 3$.)

Modelling choices:
* a sequence is its exponent word, a function `ℕ → Fin 3`, of which only the first `ℓ` values are
  used; `a_j = xi3 ^ r_j` with `xi3 = exp(2πi/3)`;
* the shift index `j + s` is reduced modulo `ℓ` with `%`;
* complex conjugation is `starRingEnd ℂ`;
* every positive `ℓ` with `ℓ % 3 = 2` is covered (no further admissibility condition). -/
def statement : Prop :=
  ∀ ℓ : ℕ, 0 < ℓ → ℓ % 3 = 2 → ∃ A B : ℕ → Fin 3, IsTernaryLegendrePair ℓ A B

end Problems.A2611_31067_01
