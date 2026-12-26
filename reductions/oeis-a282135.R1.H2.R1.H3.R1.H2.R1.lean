import OMAReductions.R_oeis_a282135_R1_H2_R1_H3_R1
import Mathlib

/-!
Split tail 200 < k at k = 500.
-/

namespace OMA.R_oeis_a282135_R1_H2_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 200 < k → k ≤ 500 → ¬ (3 * k + 2).Prime → ¬ (6 * k + 1).Prime → ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k

def H2 : Prop :=
  ∀ k : ℕ, 500 < k → ¬ (3 * k + 2).Prime → ¬ (6 * k + 1).Prime → ∃ a b : ℕ, (6 * a + 5).Prime ∧ (6 * b + 5).Prime ∧ a < b ∧ a + b + 1 = k

theorem main : H1 → H2 → OMA.R_oeis_a282135_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 k hk hnp1 hnp2
  by_cases hle : k ≤ 500
  · exact h1 k hk hle hnp1 hnp2
  · exact h2 k (by omega) hnp1 hnp2

end OMA.R_oeis_a282135_R1_H2_R1_H3_R1_H2_R1
