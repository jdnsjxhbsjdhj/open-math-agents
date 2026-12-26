import OMAReductions.R_oeis_a033631_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a033631_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ M : ℕ, 100523 ≤ M → M < 100547 → ∃ q : ℕ, M < 2 * q + 1 ∧ q.Prime ∧ (2 * q + 1).Prime

def H2 : Prop := ∀ M : ℕ, 100547 ≤ M → ∃ q : ℕ, M < 2 * q + 1 ∧ q.Prime ∧ (2 * q + 1).Prime

theorem H1_holds : H1 := by
  intro M hlo hhi
  refine ⟨50273, by omega, ?_, ?_⟩
  · norm_num
  · norm_num

theorem main : H1 → H2 → OMA.R_oeis_a033631_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 M hM
  by_cases hlt : M < 100547
  · exact h1 M hM hlt
  · exact h2 M (by omega)

end OMA.R_oeis_a033631_R1_H2_R1_H2_R1_H2_R1
