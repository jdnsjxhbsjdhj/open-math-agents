import OMAReductions.R_oeis_a179479_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a179479_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ B : ℕ, 1871 ≤ B → B < 1997 → ∃ p : ℕ, B < p ∧ p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime

def H2 : Prop := ∀ B : ℕ, 1997 ≤ B → ∃ p : ℕ, B < p ∧ p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime

theorem H1_holds : H1 := by
  intro B hlo hhi
  refine ⟨1997, by omega, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num

theorem main : H1 → H2 → OMA.R_oeis_a179479_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 B hM
  by_cases hlt : B < 1997
  · exact h1 B hM hlt
  · exact h2 B (by omega)

end OMA.R_oeis_a179479_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
