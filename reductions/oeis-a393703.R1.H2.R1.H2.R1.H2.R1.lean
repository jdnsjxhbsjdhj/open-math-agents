import OMAReductions.R_oeis_a393703_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a393703_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ M : ℕ, 2006 ≤ M → M < 2026 → ∃ n : ℕ, M < n ∧ (Nat.Prime (n ^ 2 + 1))

def H2 : Prop := ∀ M : ℕ, 2026 ≤ M → ∃ n : ℕ, M < n ∧ (Nat.Prime (n ^ 2 + 1))

theorem H1_holds : H1 := by
  intro M hlo hhi
  refine ⟨2026, by omega, ?_⟩
  · norm_num

theorem main : H1 → H2 → OMA.R_oeis_a393703_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 M hM
  by_cases hlt : M < 2026
  · exact h1 M hM hlt
  · exact h2 M (by omega)

end OMA.R_oeis_a393703_R1_H2_R1_H2_R1_H2_R1
