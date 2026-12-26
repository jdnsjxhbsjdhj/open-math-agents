import OMAReductions.R_oeis_a360821_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a360821_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ a : ℕ, 2050 < a → a < 2054 → ∃ b : ℕ, a < b ∧ Nat.Prime (b ^ 2 + 1)

def H2 : Prop := ∀ a : ℕ, 2054 ≤ a → ∃ b : ℕ, a < b ∧ Nat.Prime (b ^ 2 + 1)

theorem H1_holds : H1 := by
  intro a hlo hhi
  exact ⟨2054, by omega, by norm_num⟩

theorem main : H1 → H2 → OMA.R_oeis_a360821_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 a hM
  by_cases hlt : a < 2054
  · exact h1 a hM hlt
  · exact h2 a (by omega)

end OMA.R_oeis_a360821_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
