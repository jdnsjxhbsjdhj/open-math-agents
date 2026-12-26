import OMAReductions.R_oeis_a048161_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a048161_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ M : ℕ, 1439 ≤ M → M < 1459 → ∃ k : ℕ, M < 2 * k + 1 ∧ (2 * k + 1).Prime ∧ (2 * k ^ 2 + 2 * k + 1).Prime

def H2 : Prop := ∀ M : ℕ, 1459 ≤ M → ∃ k : ℕ, M < 2 * k + 1 ∧ (2 * k + 1).Prime ∧ (2 * k ^ 2 + 2 * k + 1).Prime

theorem H1_holds : H1 := by
  intro M hlo hhi
  refine ⟨729, by omega, ?_, ?_⟩
  · norm_num
  · norm_num

theorem main : H1 → H2 → OMA.R_oeis_a048161_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 M hM
  by_cases hlt : M < 1459
  · exact h1 M hM hlt
  · exact h2 M (by omega)

end OMA.R_oeis_a048161_R1_H2_R1_H2_R1_H2_R1
