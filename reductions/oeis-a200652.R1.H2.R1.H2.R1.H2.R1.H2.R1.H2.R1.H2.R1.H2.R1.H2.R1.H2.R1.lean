import OMAReductions.R_oeis_a200652_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a200652_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ x : ℕ, 10859 ≤ x → x < 10889 → ∃ p : ℕ, x < p ∧ p.Prime ∧ (p + 2).Prime

def H2 : Prop := ∀ x : ℕ, 10889 ≤ x → ∃ p : ℕ, x < p ∧ p.Prime ∧ (p + 2).Prime

theorem H1_holds : H1 := by
  intro x hlo hhi
  exact ⟨10889, by omega, by norm_num, by norm_num⟩

theorem main : H1 → H2 → OMA.R_oeis_a200652_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 x hM
  by_cases hlt : x < 10889
  · exact h1 x hM hlt
  · exact h2 x (by omega)

end OMA.R_oeis_a200652_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
