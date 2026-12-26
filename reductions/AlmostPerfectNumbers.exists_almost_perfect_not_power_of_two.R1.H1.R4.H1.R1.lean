import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R4

/-!
Split H1 interval 5 ≤ k at k = 305.
-/

namespace OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R4_H1_R1

open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 305 → Odd k → ¬ (3 ∣ k) → 4 ∣ (σ 1 (k ^ 2) - 1) →
    ¬ (1 + 3 * σ 1 (k ^ 2) = 4 * k ^ 2)

def H2 : Prop :=
  ∀ k : ℕ, 305 < k → Odd k → ¬ (3 ∣ k) → 4 ∣ (σ 1 (k ^ 2) - 1) →
    ¬ (1 + 3 * σ 1 (k ^ 2) = 4 * k ^ 2)

theorem main : H1 → H2 → OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R4.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 305
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R4_H1_R1
