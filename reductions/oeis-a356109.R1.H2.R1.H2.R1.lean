import OMAReductions.R_oeis_a356109_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a356109_R1_H2_R1_H2_R1

def H1 : Prop := ∀ M : ℕ, 2000 < M → M < 5996 → ∃ k : ℕ, M < k ∧ ((k ^ 2 + 1).Prime ∧ (k ^ 2 + 3).Prime ∧ (k ^ 2 + 7).Prime ∧ (k ^ 2 + 13).Prime)

def H2 : Prop := ∀ M : ℕ, 5996 ≤ M → ∃ k : ℕ, M < k ∧ ((k ^ 2 + 1).Prime ∧ (k ^ 2 + 3).Prime ∧ (k ^ 2 + 7).Prime ∧ (k ^ 2 + 13).Prime)

theorem H1_holds : H1 := by
  intro M hlo hhi
  refine ⟨5996, hhi, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num

theorem main : H1 → H2 → OMA.R_oeis_a356109_R1_H2_R1.H2 := by
  intro h1 h2 M hM
  by_cases hlt : M < 5996
  · exact h1 M hM hlt
  · exact h2 M (by omega)

end OMA.R_oeis_a356109_R1_H2_R1_H2_R1
