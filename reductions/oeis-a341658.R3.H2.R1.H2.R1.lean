import OMAReductions.R_oeis_a341658_R3_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a341658.R3.H2.R1 at B = 19918; witness t = 19919. -/

namespace OMA.R_oeis_a341658_R3_H2_R1_H2_R1

def H1 : Prop := ∀ B : ℕ, 1000 < B → B ≤ 19918 → ∃ t : ℕ, B < t ∧ ((t.Prime ∧ (6 * t - 1).Prime ∧ (12 * t - 1).Prime) ∨ ((3 * t + 1).Prime ∧ (2 * t + 1).Prime ∧ (12 * t + 5).Prime) ∨ ((2 * t + 1).Prime ∧ (3 * t + 2).Prime ∧ (12 * t + 7).Prime) ∨ (t.Prime ∧ (6 * t + 1).Prime ∧ (12 * t + 1).Prime))

def H2 : Prop := ∀ B : ℕ, 19918 < B → ∃ t : ℕ, B < t ∧ ((t.Prime ∧ (6 * t - 1).Prime ∧ (12 * t - 1).Prime) ∨ ((3 * t + 1).Prime ∧ (2 * t + 1).Prime ∧ (12 * t + 5).Prime) ∨ ((2 * t + 1).Prime ∧ (3 * t + 2).Prime ∧ (12 * t + 7).Prime) ∨ (t.Prime ∧ (6 * t + 1).Prime ∧ (12 * t + 1).Prime))

theorem H1_holds : H1 := by
  intro B hlo hhi
  exact ⟨19919, by omega, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩

theorem main : H1 → H2 → OMA.R_oeis_a341658_R3_H2_R1.H2 := by
  intro h1 h2 B hlo
  by_cases hle : B ≤ 19918
  · exact h1 B hlo hle
  · exact h2 B (by omega)

end OMA.R_oeis_a341658_R3_H2_R1_H2_R1
