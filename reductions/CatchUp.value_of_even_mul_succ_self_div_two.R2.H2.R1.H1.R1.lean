import OMAReductions.R_CatchUp_value_of_even_mul_succ_self_div_two_R2_H2_R1

/-!
Split H1 interval 11 ≤ N at N = 311.
-/

namespace OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R2_H2_R1_H1_R1

open CatchUp
open OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R2

def H1 : Prop :=
  ∀ N : ℕ, 11 ≤ N → N ≤ 311 → Even (N * (N + 1) / 2) →
    ∀ x : ℕ, 4 ≤ x → x ≤ N →
      valueAux (((Finset.Icc 3 N).erase x).erase (x - 1)) 0 0 false ≠ .win

def H2 : Prop :=
  ∀ N : ℕ, 311 < N → Even (N * (N + 1) / 2) →
    ∀ x : ℕ, 4 ≤ x → x ≤ N →
      valueAux (((Finset.Icc 3 N).erase x).erase (x - 1)) 0 0 false ≠ .win

theorem main : H1 → H2 → OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R2_H2_R1.H1 := by
  intro h1 h2 N hlo
  by_cases hle : N ≤ 311
  · exact h1 N hlo hle
  · exact h2 N (by omega)

end OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R2_H2_R1_H1_R1
