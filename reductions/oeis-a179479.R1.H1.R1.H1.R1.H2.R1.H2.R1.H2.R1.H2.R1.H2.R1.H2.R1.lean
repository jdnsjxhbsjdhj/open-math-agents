import OMAReductions.R_oeis_a179479_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a179479_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ B : ℕ, 1750 < B → B < 1871 → ∃ p : ℕ, B < p ∧ p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime

def H2 : Prop := ∀ B : ℕ, 1871 ≤ B → ∃ p : ℕ, B < p ∧ p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime

theorem H1_holds : H1 := by
  intro B hlo hhi
  exact ⟨1871, hhi, by norm_num, by norm_num, by norm_num⟩

theorem main : H1 → H2 → OMA.R_oeis_a179479_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 B hlo
  by_cases hlt : B < 1871
  · exact h1 B hlo hlt
  · exact h2 B (by omega)

end OMA.R_oeis_a179479_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
