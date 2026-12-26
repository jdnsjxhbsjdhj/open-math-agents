import OMAReductions.R_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x_R1

/-!
Split tail 2 ≤ k at k = 302.
-/

namespace OMA.R_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x_R1_H2_R1

open OMA.S_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x (Dk)
open Filter Asymptotics

def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 302 → ∃ P : Polynomial ℝ, P.natDegree = k - 1 ∧
    ∀ m : ℕ, ∃ (C : ℝ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N →
      |Dk k (N : ℝ) - (N : ℝ) * P.eval (Real.log (N : ℝ))| ≤
        C * (N : ℝ) ^ (((k : ℝ) - 1) / (2 * k) + 1 / ((m : ℝ) + 1))

def H2 : Prop :=
  ∀ k : ℕ, 302 < k → ∃ P : Polynomial ℝ, P.natDegree = k - 1 ∧
    ∀ m : ℕ, ∃ (C : ℝ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N →
      |Dk k (N : ℝ) - (N : ℝ) * P.eval (Real.log (N : ℝ))| ≤
        C * (N : ℝ) ^ (((k : ℝ) - 1) / (2 * k) + 1 / ((m : ℝ) + 1))

theorem main : H1 → H2 → OMA.R_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 302
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x_R1_H2_R1
