import OMAReductions.R_OeisA91591_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_OeisA91591_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ B : ℕ, 10756 < B → B < 10859 → ∃ p > B, p.Prime ∧ (p + 2).Prime

def H2 : Prop := ∀ B : ℕ, 10859 ≤ B → ∃ p > B, p.Prime ∧ (p + 2).Prime

theorem H1_holds : H1 := by
  intro B hlo hhi
  exact ⟨10859, hhi, by norm_num, by norm_num⟩

theorem main : H1 → H2 → OMA.R_OeisA91591_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 B hlo
  by_cases hlt : B < 10859
  · exact h1 B hlo hlt
  · exact h2 B (by omega)

end OMA.R_OeisA91591_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
