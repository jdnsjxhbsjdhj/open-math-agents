import OMAReductions.R_oeis_a246907_R1_H2_R1_H3_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_oeis_a246907_R1_H2_R1_H3_R1_H1_R1

open ArithmeticFunction
open OMA.R_oeis_a246907_R1_H2_R1 (sum_le_sigma succ_le_sigma)
open ArithmeticFunction

def H1 : Prop :=
  ∀ k p : ℕ, k ≤ 300 → 1 ≤ k → p.Prime → Odd p → ¬ 3 ∣ p →
    2 * 2 ^ k < p → 2 ^ k < (p - 2 * 2 ^ k) ^ 2 →
    sigma 1 (2 ^ k * p ^ 2) < 2 * (2 ^ k * p ^ 2) →
    sigma 1 (2 ^ k * p ^ 2 + sigma 1 (2 ^ k * p ^ 2)) ≠ 3 * (2 ^ k * p ^ 2)

def H2 : Prop :=
  ∀ k p : ℕ, 300 < k → 1 ≤ k → p.Prime → Odd p → ¬ 3 ∣ p →
    2 * 2 ^ k < p → 2 ^ k < (p - 2 * 2 ^ k) ^ 2 →
    sigma 1 (2 ^ k * p ^ 2) < 2 * (2 ^ k * p ^ 2) →
    sigma 1 (2 ^ k * p ^ 2 + sigma 1 (2 ^ k * p ^ 2)) ≠ 3 * (2 ^ k * p ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a246907_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 k p
  by_cases hle : k ≤ 300
  · exact h1 k p hle
  · exact h2 k p (by omega)

end OMA.R_oeis_a246907_R1_H2_R1_H3_R1_H1_R1
