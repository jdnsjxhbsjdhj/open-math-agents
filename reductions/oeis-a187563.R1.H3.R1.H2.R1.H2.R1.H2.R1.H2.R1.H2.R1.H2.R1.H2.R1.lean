import OMAReductions.R_oeis_a187563_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a187563_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ p : ℕ, 1100 < p → p.Prime → p < 1151 → ∃ q : ℕ, p < q ∧ q + 2 < p ^ 2 ∧ q.Prime ∧ (q + 2).Prime

def H2 : Prop := ∀ p : ℕ, 1100 < p → p.Prime → 1151 ≤ p → ∃ q : ℕ, p < q ∧ q + 2 < p ^ 2 ∧ q.Prime ∧ (q + 2).Prime

theorem H1_holds : H1 := by
  intro p hlo hp hhi
  exact ⟨1151, by omega, by nlinarith, by norm_num, by norm_num⟩

theorem main : H1 → H2 → OMA.R_oeis_a187563_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hM hp
  by_cases hlt : p < 1151
  · exact h1 p hM hp hlt
  · exact h2 p hM hp (by omega)

end OMA.R_oeis_a187563_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
