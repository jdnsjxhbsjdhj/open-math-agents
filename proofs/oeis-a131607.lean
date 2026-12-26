import OMAStatements.S_oeis_a131607
import Mathlib

open OMA.S_oeis_a131607 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a131607.main := by
  have f (j : ℕ) : P (j+2) = 2*P (j+1) + P j := rfl
  have o (j : ℕ) : P j % 2 = 1 := by
    induction j using Nat.twoStepInduction with
    | zero => decide
    | one => decide
    | more j h₀ h₁ => rw [f]; omega
  have s (N : ℕ) : a (N+6) + a N + 1 = 7*P (N+1) + 3*P N := by
    have : P (N+6) = 70*P (N+1) + 29*P N := by
      simp only [f]
      ring
    have := o N
    unfold a
    omega
  have h (n : ℕ) : (a (n+9) : ℤ) = 3*a (n+8) - a (n+7) - a (n+6) - a (n+3) + 3*a (n+2) -
      a (n+1) - a n := by
    have := s n
    have := s (n+1)
    have := s (n+2)
    have := s (n+3)
    simp only [add_assoc, Nat.reduceAdd, f] at *
    omega
  constructor
  · rw [show ((1 - X) * (1 + X ^ 2) * (1 - 2 * X - X ^ 2) * (1 - X ^ 2 + X ^ 4) : ℤ⟦X⟧) =
      1 - 3*X + X^2 + X^3 + X^6 - 3*X^7 + X^8 + X^9 by ring]
    ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_mul_C,
      ← map_ofNat (C : ℤ →+* _), -eq_intCast] <;>
    first | linarith [h n] | simp [a, P]
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact h (k+4)
