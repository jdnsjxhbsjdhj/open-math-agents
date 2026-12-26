import OMAReductions.R_oeis_a387947_R2_H2_R3_H1_R1
import Mathlib

/-!
Split tail 200 < p at p = 500.
-/

namespace OMA.R_oeis_a387947_R2_H2_R3_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 200 < p → p ≤ 500 → p.Prime → ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2

def H2 : Prop :=
  ∀ p : ℕ, 500 < p → p.Prime → ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2

theorem main : H1 → H2 → OMA.R_oeis_a387947_R2_H2_R3_H1_R1.H2 := by
  intro h1 h2 p hp hpr
  by_cases hle : p ≤ 500
  · exact h1 p hp hle hpr
  · exact h2 p (by omega) hpr

end OMA.R_oeis_a387947_R2_H2_R3_H1_R1_H2_R1
