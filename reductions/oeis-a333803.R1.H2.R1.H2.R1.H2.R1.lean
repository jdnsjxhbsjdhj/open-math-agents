import OMAReductions.R_oeis_a333803_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a333803_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ M : ℕ, 2003 ≤ M → M < 2393 → ∃ p : ℕ, M < p ∧ (p.Prime ∧ (2 * p + 1).Prime ∧ (4 * p ^ 2 + 1).Prime)

def H2 : Prop := ∀ M : ℕ, 2393 ≤ M → ∃ p : ℕ, M < p ∧ (p.Prime ∧ (2 * p + 1).Prime ∧ (4 * p ^ 2 + 1).Prime)

theorem H1_holds : H1 := by
  intro M hlo hhi
  refine ⟨2393, by omega, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num

theorem main : H1 → H2 → OMA.R_oeis_a333803_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 M hM
  by_cases hlt : M < 2393
  · exact h1 M hM hlt
  · exact h2 M (by omega)

end OMA.R_oeis_a333803_R1_H2_R1_H2_R1_H2_R1
