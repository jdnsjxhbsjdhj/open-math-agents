import OMAReductions.R_oeis_a330488_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a330488_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ B : ℕ, 6299 ≤ B → B < 9239 → ∃ q : ℕ, B < q ∧ q.Prime ∧ (18 * q - 1).Prime ∧ (18 * q + 1).Prime ∧ (37 * q + 8).Prime

def H2 : Prop := ∀ B : ℕ, 9239 ≤ B → ∃ q : ℕ, B < q ∧ q.Prime ∧ (18 * q - 1).Prime ∧ (18 * q + 1).Prime ∧ (37 * q + 8).Prime

theorem H1_holds : H1 := by
  intro B hlo hhi
  exact ⟨9239, by omega, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem main : H1 → H2 → OMA.R_oeis_a330488_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 B hM
  by_cases hlt : B < 9239
  · exact h1 B hM hlt
  · exact h2 B (by omega)

end OMA.R_oeis_a330488_R1_H2_R1_H2_R1_H2_R1
