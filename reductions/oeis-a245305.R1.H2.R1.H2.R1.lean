import OMAReductions.R_oeis_a245305_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a245305_R1_H2_R1_H2_R1

def H1 : Prop := ∀ M : ℕ, 2000 < M → M < 2107 → ∃ k : ℕ, M < k ∧ ((4 * k + 1).Prime ∧ (4 * k + 3).Prime ∧ (6 * k + 5).Prime)

def H2 : Prop := ∀ M : ℕ, 2107 ≤ M → ∃ k : ℕ, M < k ∧ ((4 * k + 1).Prime ∧ (4 * k + 3).Prime ∧ (6 * k + 5).Prime)

theorem H1_holds : H1 := by
  intro M hlo hhi
  refine ⟨2107, hhi, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num

theorem main : H1 → H2 → OMA.R_oeis_a245305_R1_H2_R1.H2 := by
  intro h1 h2 M hM
  by_cases hlt : M < 2107
  · exact h1 M hM hlt
  · exact h2 M (by omega)

end OMA.R_oeis_a245305_R1_H2_R1_H2_R1
