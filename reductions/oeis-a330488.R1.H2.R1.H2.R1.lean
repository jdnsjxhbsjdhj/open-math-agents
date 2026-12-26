import OMAReductions.R_oeis_a330488_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a330488_R1_H2_R1_H2_R1

def H1 : Prop := ∀ B : ℕ, 2939 ≤ B → B < 6299 → ∃ q : ℕ, B < q ∧ q.Prime ∧ (18 * q - 1).Prime ∧ (18 * q + 1).Prime ∧ (37 * q + 8).Prime

def H2 : Prop := ∀ B : ℕ, 6299 ≤ B → ∃ q : ℕ, B < q ∧ q.Prime ∧ (18 * q - 1).Prime ∧ (18 * q + 1).Prime ∧ (37 * q + 8).Prime

theorem H1_holds : H1 := by
  intro B hlo hhi
  exact ⟨6299, hhi, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem main : H1 → H2 → OMA.R_oeis_a330488_R1_H2_R1.H2 := by
  intro h1 h2 B hB
  by_cases hlt : B < 6299
  · exact h1 B hB hlt
  · exact h2 B (by omega)

end OMA.R_oeis_a330488_R1_H2_R1_H2_R1
