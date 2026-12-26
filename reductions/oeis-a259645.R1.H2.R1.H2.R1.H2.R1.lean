import OMAReductions.R_oeis_a259645_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a259645_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ M : ℕ, 2074 ≤ M → M < 2096 → ∃ m : ℕ, M < m ∧ ((m ^ 2 + 1).Prime ∧ (3 * m - 1).Prime ∧ (m ^ 2 + m + 41).Prime)

def H2 : Prop := ∀ M : ℕ, 2096 ≤ M → ∃ m : ℕ, M < m ∧ ((m ^ 2 + 1).Prime ∧ (3 * m - 1).Prime ∧ (m ^ 2 + m + 41).Prime)

theorem H1_holds : H1 := by
  intro M hlo hhi
  refine ⟨2096, by omega, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num

theorem main : H1 → H2 → OMA.R_oeis_a259645_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 M hM
  by_cases hlt : M < 2096
  · exact h1 M hM hlt
  · exact h2 M (by omega)

end OMA.R_oeis_a259645_R1_H2_R1_H2_R1_H2_R1
