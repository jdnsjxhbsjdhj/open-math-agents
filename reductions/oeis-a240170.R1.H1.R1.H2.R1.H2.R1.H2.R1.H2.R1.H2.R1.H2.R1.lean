import OMAReductions.R_oeis_a240170_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a240170_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ d : ℕ, 10849 < d → d ≤ 11083 → ∃ p : ℕ, (p.Prime ∧ (p + 4).Prime) ∧ d ≤ p

def H2 : Prop := ∀ d : ℕ, 11083 < d → ∃ p : ℕ, (p.Prime ∧ (p + 4).Prime) ∧ d ≤ p

theorem H1_holds : H1 := by
  intro d hlo hhi
  exact ⟨11083, ⟨by norm_num, by norm_num⟩, hhi⟩

theorem main : H1 → H2 → OMA.R_oeis_a240170_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 11083
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_oeis_a240170_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
