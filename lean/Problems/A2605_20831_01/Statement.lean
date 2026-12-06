import Mathlib

/-!
# Pythagorean walks on ℤ² (arXiv:2605.20831, Conjecture 1)

Source: J. Willemson, *Pythagorean walks on ℤ²*, arXiv:2605.20831 (v2), Conjecture 1.
-/

namespace Problems.A2605_20831_01

/-- **Conjecture 1 of arXiv:2605.20831 (Willemson).** Original text: "In graph $\mathcal G$, the
only vertices at distance $3$ from $O(0,0)$ are $(1,0)$, $(2,0)$, $(2,1)$ and their symmetric
counterparts."

Here $\mathcal G$ has vertex set $\mathbb Z^2$, and $(a,b) \ne (c,d)$ are adjacent iff $a \ne c$,
$b \ne d$ and $\sqrt{(a-c)^2+(b-d)^2} \in \mathbb Z$. The paper proves that the diameter is $3$ and
that the listed points are at distance exactly $3$. So the conjecture is equivalent to the
statement formalized here (this is the "Equivalently" form of the Closed Math catalog entry
2605.20831-01): every $(g,h) \in \mathbb Z^2$ other than $(0,0)$ and the listed points is either
itself a *Pythagorean vector* (distance $1$ from $O$) or a sum of two Pythagorean vectors
(distance $\le 2$ from $O$).

Modelling choices:
* integer vectors are pairs of integers `g h : ℤ`;
* a Pythagorean vector is `(a, b)` with `a ≠ 0`, `b ≠ 0` and `a ^ 2 + b ^ 2` a perfect square
  (`IsSquare`, i.e. `∃ r, a ^ 2 + b ^ 2 = r * r`);
* "$(1,0)$, $(2,0)$, $(2,1)$ and their symmetric counterparts" are their images under
  $(x,y) \mapsto (\pm x, \pm y)$ and $(x,y) \mapsto (y,x)$, listed explicitly (16 vectors);
* "distance $\le 2$ from $O$" is written as: there are Pythagorean vectors $(a,b)$, $(c,d)$
  with $(a,b)+(c,d)=(g,h)$ (the walk $O \to (a,b) \to (g,h)$). -/
def statement : Prop :=
  ∀ g h : ℤ, (g, h) ≠ (0, 0) →
    (g, h) ∉ [(1, 0), (-1, 0), (0, 1), (0, -1), (2, 0), (-2, 0), (0, 2), (0, -2),
      (2, 1), (2, -1), (-2, 1), (-2, -1), (1, 2), (1, -2), (-1, 2), (-1, -2)] →
    (g ≠ 0 ∧ h ≠ 0 ∧ IsSquare (g ^ 2 + h ^ 2)) ∨
    ∃ a b c d : ℤ, (a ≠ 0 ∧ b ≠ 0 ∧ IsSquare (a ^ 2 + b ^ 2)) ∧
      (c ≠ 0 ∧ d ≠ 0 ∧ IsSquare (c ^ 2 + d ^ 2)) ∧ a + c = g ∧ b + d = h

end Problems.A2605_20831_01
