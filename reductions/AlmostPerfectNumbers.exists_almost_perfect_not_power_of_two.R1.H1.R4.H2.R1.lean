import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R4

/-!
Split H2 at a = 300.
-/

namespace OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R4_H2_R1

open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ a k : ℕ, a ≤ 300 → 2 ≤ a → 3 ≤ k → Odd k →
    Nat.Coprime (2 ^ (a + 1) - 1) (k ^ 2) → 2 ^ (a + 1) ∣ (σ 1 (k ^ 2) - 1) →
    ¬ (1 + (2 ^ (a + 1) - 1) * σ 1 (k ^ 2) = 2 * (2 ^ a * k ^ 2))

def H2 : Prop :=
  ∀ a k : ℕ, 300 < a → 2 ≤ a → 3 ≤ k → Odd k →
    Nat.Coprime (2 ^ (a + 1) - 1) (k ^ 2) → 2 ^ (a + 1) ∣ (σ 1 (k ^ 2) - 1) →
    ¬ (1 + (2 ^ (a + 1) - 1) * σ 1 (k ^ 2) = 2 * (2 ^ a * k ^ 2))

theorem main : H1 → H2 → OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R4.H2 := by
  intro h1 h2 a k
  by_cases hle : a ≤ 300
  · exact h1 a k hle
  · exact h2 a k (by omega)

end OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R4_H2_R1
