import Mathlib.Data.Nat.Pairing

-- Positive application: the strict hypothesis is supplied explicitly.
example {a b c : Nat} (h : a < b) : Nat.pair a c < Nat.pair b c :=
  Nat.pair_lt_pair_left c h

-- Negative application: weakening < to ≤ does not justify a strict conclusion.
-- At a = b = c = 0 the proposed conclusion would be pair 0 0 < pair 0 0.
theorem nonstrict_hypothesis_insufficient :
    ¬ (∀ a b c : Nat, a ≤ b → Nat.pair a c < Nat.pair b c) := by
  intro h
  exact Nat.lt_irrefl _ (h 0 0 0 (Nat.le_refl _))
