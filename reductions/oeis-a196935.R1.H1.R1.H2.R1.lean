import OMAReductions.R_oeis_a196935_R1_H1_R1
import Mathlib

/-!
Split tail 250 < p at p = 550.
-/

namespace OMA.R_oeis_a196935_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 250 < p → p ≤ 550 → p.Prime → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * p

def H2 : Prop :=
  ∀ p : ℕ, 550 < p → p.Prime → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * p

theorem main : H1 → H2 → OMA.R_oeis_a196935_R1_H1_R1.H2 := by
  intro h1 h2 p hp hpr
  by_cases hle : p ≤ 550
  · exact h1 p hp hle hpr
  · exact h2 p (by omega) hpr

end OMA.R_oeis_a196935_R1_H1_R1_H2_R1
