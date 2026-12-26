import OMAReductions.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1_H2_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1_H2_R1_H1_R1

open Filter OMA.S_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ m : ℕ in atTop,
      delta (2 ^ m) ≤ C / ((2 ^ m : ℕ) : ℝ) ^ ((7 : ℝ) / 6 - 1 / ((k : ℝ) + 1))

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ m : ℕ in atTop,
      delta (2 ^ m) ≤ C / ((2 ^ m : ℕ) : ℝ) ^ ((7 : ℝ) / 6 - 1 / ((k : ℝ) + 1))

theorem main : H1 → H2 → OMA.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1_H2_R1.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1_H2_R1_H1_R1
