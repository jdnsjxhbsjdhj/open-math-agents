import OMAReductions.R_oeis_a240170_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a240170_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ d : ℕ, 11083 < d → d ≤ 11113 → ∃ p : ℕ, (p.Prime ∧ (p + 4).Prime) ∧ d ≤ p

def H2 : Prop := ∀ d : ℕ, 11113 < d → ∃ p : ℕ, (p.Prime ∧ (p + 4).Prime) ∧ d ≤ p

theorem H1_holds : H1 := by
  intro d hlo hhi
  exact ⟨11113, ⟨by norm_num, by norm_num⟩, by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a240170_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 d hM
  by_cases hle : d ≤ 11113
  · exact h1 d hM hle
  · exact h2 d (by omega)

end OMA.R_oeis_a240170_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
