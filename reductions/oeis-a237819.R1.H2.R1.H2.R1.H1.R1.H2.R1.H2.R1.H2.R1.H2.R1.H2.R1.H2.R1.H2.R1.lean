import OMAReductions.R_oeis_a237819_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a237819_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ K : ℕ, 1811 ≤ K → K < 1889 → ∃ q : ℕ, K < q ∧ q.Prime ∧ (2 * q + 1).Prime

def H2 : Prop := ∀ K : ℕ, 1889 ≤ K → ∃ q : ℕ, K < q ∧ q.Prime ∧ (2 * q + 1).Prime

theorem H1_holds : H1 := by
  intro K hlo hhi
  refine ⟨1889, by omega, ?_, ?_⟩
  · norm_num
  · norm_num

theorem main : H1 → H2 → OMA.R_oeis_a237819_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 K hM
  by_cases hlt : K < 1889
  · exact h1 K hM hlt
  · exact h2 K (by omega)

end OMA.R_oeis_a237819_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
