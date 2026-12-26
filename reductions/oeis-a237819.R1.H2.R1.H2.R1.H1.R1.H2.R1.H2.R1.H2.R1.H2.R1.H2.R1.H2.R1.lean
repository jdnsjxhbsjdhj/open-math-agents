import OMAReductions.R_oeis_a237819_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a237819_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ K : ℕ, 1750 < K → K < 1811 → ∃ q : ℕ, K < q ∧ q.Prime ∧ (2 * q + 1).Prime

def H2 : Prop := ∀ K : ℕ, 1811 ≤ K → ∃ q : ℕ, K < q ∧ q.Prime ∧ (2 * q + 1).Prime

theorem H1_holds : H1 := by
  intro K hlo hhi
  exact ⟨1811, hhi, by norm_num, by norm_num⟩

theorem main : H1 → H2 → OMA.R_oeis_a237819_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 K hlo
  by_cases hlt : K < 1811
  · exact h1 K hlo hlt
  · exact h2 K (by omega)

end OMA.R_oeis_a237819_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
