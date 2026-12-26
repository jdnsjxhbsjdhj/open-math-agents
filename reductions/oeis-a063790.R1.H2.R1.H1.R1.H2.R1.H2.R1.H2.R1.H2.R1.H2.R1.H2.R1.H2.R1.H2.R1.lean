import OMAReductions.R_oeis_a063790_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a063790_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ B : ℕ, 1931 ≤ B → B < 1949 → ∃ p : ℕ, B < p ∧ p.Prime ∧ (p + 2).Prime

def H2 : Prop := ∀ B : ℕ, 1949 ≤ B → ∃ p : ℕ, B < p ∧ p.Prime ∧ (p + 2).Prime

theorem H1_holds : H1 := by
  intro B hlo hhi
  exact ⟨1949, by omega, by norm_num, by norm_num⟩

theorem main : H1 → H2 → OMA.R_oeis_a063790_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 B hM
  by_cases hlt : B < 1949
  · exact h1 B hM hlt
  · exact h2 B (by omega)

end OMA.R_oeis_a063790_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
