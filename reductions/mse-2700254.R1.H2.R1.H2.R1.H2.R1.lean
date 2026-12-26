import OMAReductions.R_mse_2700254_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_mse_2700254_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ M : ℕ, 2010 ≤ M → M < 2015 → ∃ n : ℕ, M < n ∧ (0 < n ∧ (n ^ 2 + n + 1).Prime)

def H2 : Prop := ∀ M : ℕ, 2015 ≤ M → ∃ n : ℕ, M < n ∧ (0 < n ∧ (n ^ 2 + n + 1).Prime)

theorem H1_holds : H1 := by
  intro M hlo hhi
  refine ⟨2015, by omega, ?_, ?_⟩
  · norm_num
  · norm_num

theorem main : H1 → H2 → OMA.R_mse_2700254_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 M hM
  by_cases hlt : M < 2015
  · exact h1 M hM hlt
  · exact h2 M (by omega)

end OMA.R_mse_2700254_R1_H2_R1_H2_R1_H2_R1
