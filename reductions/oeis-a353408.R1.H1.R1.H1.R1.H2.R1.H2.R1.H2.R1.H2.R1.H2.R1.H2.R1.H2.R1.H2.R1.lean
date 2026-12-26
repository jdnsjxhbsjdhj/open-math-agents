import OMAReductions.R_oeis_a353408_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a353408_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ N : ℕ, 2050 < N → N < 2087 → ∃ q : ℕ, N < q ∧ q.Prime ∧ ((11 + q) / 2).Prime

def H2 : Prop := ∀ N : ℕ, 2087 ≤ N → ∃ q : ℕ, N < q ∧ q.Prime ∧ ((11 + q) / 2).Prime

theorem H1_holds : H1 := by
  intro N hlo hhi
  exact ⟨2087, by omega, by norm_num, by norm_num⟩

theorem main : H1 → H2 → OMA.R_oeis_a353408_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 N hM
  by_cases hlt : N < 2087
  · exact h1 N hM hlt
  · exact h2 N (by omega)

end OMA.R_oeis_a353408_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
