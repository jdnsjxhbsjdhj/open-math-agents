import OMAReductions.R_CatchUp_value_of_even_mul_succ_self_div_two_R3

/-!
Split H1 interval 11 ≤ N at N = 311.
-/

namespace OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R3_H1_R1

open CatchUp

def H1 : Prop :=
  ∀ N : ℕ, 11 ≤ N → N ≤ 311 → N % 4 = 3 →
    CatchUp.valueAux (Finset.Icc 1 (N - 1)) 0 N false ≠ CatchUp.Outcome.win

def H2 : Prop :=
  ∀ N : ℕ, 311 < N → N % 4 = 3 →
    CatchUp.valueAux (Finset.Icc 1 (N - 1)) 0 N false ≠ CatchUp.Outcome.win

theorem main : H1 → H2 → OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R3.H1 := by
  intro h1 h2 N hlo
  by_cases hle : N ≤ 311
  · exact h1 N hlo hle
  · exact h2 N (by omega)

end OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R3_H1_R1
