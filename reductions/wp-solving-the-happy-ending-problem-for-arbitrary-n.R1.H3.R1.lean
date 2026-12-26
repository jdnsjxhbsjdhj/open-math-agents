import OMAReductions.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R1

/-!
Split H3 interval 7 ≤ N at N = 307.
-/

namespace OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R1_H3_R1

open OMA.S_wp_solving_the_happy_ending_problem_for_arbitrary_n

def H1 : Prop :=
  ∀ N : ℕ, 7 ≤ N → N ≤ 307 → ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
    S.card = 1 + 2 ^ (N - 2) → GeneralPosition S → ∃ T ⊆ S, T.card = N ∧ ConvexPosition T

def H2 : Prop :=
  ∀ N : ℕ, 307 < N → ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
    S.card = 1 + 2 ^ (N - 2) → GeneralPosition S → ∃ T ⊆ S, T.card = N ∧ ConvexPosition T

theorem main : H1 → H2 → OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R1.H3 := by
  intro h1 h2 N hlo
  by_cases hle : N ≤ 307
  · exact h1 N hlo hle
  · exact h2 N (by omega)

end OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R1_H3_R1
