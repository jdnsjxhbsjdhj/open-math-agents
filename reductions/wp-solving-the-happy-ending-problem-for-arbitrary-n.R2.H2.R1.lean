import OMAReductions.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R2

/-!
Split tail 5 ≤ N at N = 305.
-/

namespace OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R2_H2_R1

def H1 : Prop :=
  ∀ N : ℕ, 5 ≤ N → N ≤ 305 → OMA.S_wp_solving_the_happy_ending_problem_for_arbitrary_n.f N = 1 + 2 ^ (N - 2)

def H2 : Prop :=
  ∀ N : ℕ, 305 < N → OMA.S_wp_solving_the_happy_ending_problem_for_arbitrary_n.f N = 1 + 2 ^ (N - 2)

theorem main : H1 → H2 → OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R2.H2 := by
  intro h1 h2 N hlo
  by_cases hle : N ≤ 305
  · exact h1 N hlo hle
  · exact h2 N (by omega)

end OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R2_H2_R1
