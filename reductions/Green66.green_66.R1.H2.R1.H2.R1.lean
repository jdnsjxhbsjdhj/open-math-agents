import OMAReductions.R_Green66_green_66_R1_H2_R1

/-!
Split tail 1 ≤ k at k = 301.
-/

namespace OMA.R_Green66_green_66_R1_H2_R1_H2_R1

open Filter Set

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 301 → (∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∃ n : ℕ, Green66.IsSumOfTwoSquares n ∧ n ≤ M ∧ (M - n) ^ 4 ≤ k ^ 4 * M) →
    ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
      ∃ n : ℕ, Green66.IsSumOfTwoSquares n ∧ n ≤ M ∧ 10000 * (M + 1 - n) ^ 4 ≤ M

def H2 : Prop :=
  ∀ k : ℕ, 301 < k → (∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∃ n : ℕ, Green66.IsSumOfTwoSquares n ∧ n ≤ M ∧ (M - n) ^ 4 ≤ k ^ 4 * M) →
    ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
      ∃ n : ℕ, Green66.IsSumOfTwoSquares n ∧ n ≤ M ∧ 10000 * (M + 1 - n) ^ 4 ≤ M

theorem main : H1 → H2 → OMA.R_Green66_green_66_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 301
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Green66_green_66_R1_H2_R1_H2_R1
