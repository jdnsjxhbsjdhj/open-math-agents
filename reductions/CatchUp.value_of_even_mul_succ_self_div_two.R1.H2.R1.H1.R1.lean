import OMAReductions.R_CatchUp_value_of_even_mul_succ_self_div_two_R1_H2_R1

/-!
Split H1 interval 15 ≤ N at N = 315.
-/

namespace OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R1_H2_R1_H1_R1

open CatchUp

def H1 : Prop :=
  ∀ N : ℕ, 15 ≤ N → N ≤ 315 → Even (N * (N + 1) / 2) →
    valueAux (Finset.Icc 3 N) 0 1 false ≠ .win

def H2 : Prop :=
  ∀ N : ℕ, 315 < N → Even (N * (N + 1) / 2) →
    valueAux (Finset.Icc 3 N) 0 1 false ≠ .win

theorem main : H1 → H2 → OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R1_H2_R1.H1 := by
  intro h1 h2 N hlo
  by_cases hle : N ≤ 315
  · exact h1 N hlo hle
  · exact h2 N (by omega)

end OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R1_H2_R1_H1_R1
