import OMAReductions.R_oeis_a135470_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a135470.R1.H2.R1 at B = 25; witness a = 25, p = 67108837. -/

namespace OMA.R_oeis_a135470_R1_H2_R1_H2_R1

def H1 : Prop := ∀ B : ℕ, 13 < B → B ≤ 25 → ∃ a p : ℕ, B ≤ a ∧ 2 ≤ a ∧ 5 ≤ p ∧ p.Prime ∧ p + a + 2 = 2 ^ (a + 1)

def H2 : Prop := ∀ B : ℕ, 25 < B → ∃ a p : ℕ, B ≤ a ∧ 2 ≤ a ∧ 5 ≤ p ∧ p.Prime ∧ p + a + 2 = 2 ^ (a + 1)

theorem H1_holds : H1 := by
  intro B hlo hhi
  exact ⟨25, 67108837, by omega, by omega, by omega, by norm_num, by norm_num⟩

theorem main : H1 → H2 → OMA.R_oeis_a135470_R1_H2_R1.H2 := by
  intro h1 h2 B hlo
  by_cases hle : B ≤ 25
  · exact h1 B hlo hle
  · exact h2 B (by omega)

end OMA.R_oeis_a135470_R1_H2_R1_H2_R1
