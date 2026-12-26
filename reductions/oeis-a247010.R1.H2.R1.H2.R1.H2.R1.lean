import OMAReductions.R_oeis_a247010_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a247010_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ M : ℕ, 2129 ≤ M → M < 2309 → ∃ p : ℕ, M < p ∧ (p.Prime ∧ ((p - 3) / 2).Prime ∧ (2 * p + 3).Prime)

def H2 : Prop := ∀ M : ℕ, 2309 ≤ M → ∃ p : ℕ, M < p ∧ (p.Prime ∧ ((p - 3) / 2).Prime ∧ (2 * p + 3).Prime)

theorem H1_holds : H1 := by
  intro M hlo hhi
  refine ⟨2309, by omega, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num

theorem main : H1 → H2 → OMA.R_oeis_a247010_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 M hM
  by_cases hlt : M < 2309
  · exact h1 M hM hlt
  · exact h2 M (by omega)

end OMA.R_oeis_a247010_R1_H2_R1_H2_R1_H2_R1
