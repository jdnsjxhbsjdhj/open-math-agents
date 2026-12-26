import OMAReductions.R_mse_3683851_R1_H2_R1

-- Reduction mse-3683851.R1.H2.R1.H2.R1 of step mse-3683851.R1.H2.R1.H2.
-- Credit: @bigdegenenergy
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
-- Split of the core 12 ≤ k, k ^ 2 < n ≤ lcm(1, …, k - 1) at k = 13.
-- H1 is the finite window k ∈ {12, 13} (there lcm(1, …, k - 1) = 27720). It is closed by a
-- smooth-number count: every prime below k divides the product, and each term with a prime
-- factor at least k gives a new prime, so it suffices that a window holds at most π(k - 1)
-- terms whose prime factors are all below k. A Python sieve confirms this count for every
-- window with k ≤ 19 up to lcm(1, …, k - 1), except k = 13, n = 240 (that window contains 241).
-- H2 is the remaining open core 14 ≤ k.

namespace OMA.R_mse_3683851_R1_H2_R1_H2_R1

/-- Finite window: `k ∈ {12, 13}` and `k ^ 2 < n ≤ lcm(1, …, k - 1)`. -/
def H1 : Prop :=
  ∀ n k : ℕ, (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    n ≤ (Finset.Icc 1 (k - 1)).lcm id → 12 ≤ k → k ≤ 13 →
    k ≤ (∏ i ∈ Finset.range k, (n + i)).primeFactors.card

/-- Remaining core: `14 ≤ k` and `k ^ 2 < n ≤ lcm(1, …, k - 1)`. -/
def H2 : Prop :=
  ∀ n k : ℕ, (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    n ≤ (Finset.Icc 1 (k - 1)).lcm id → 14 ≤ k →
    k ≤ (∏ i ∈ Finset.range k, (n + i)).primeFactors.card

theorem main : H1 → H2 → OMA.R_mse_3683851_R1_H2_R1.H2 := by
  intro h1 h2 n k h hsq hL hk
  by_cases hk13 : k ≤ 13
  · exact h1 n k h hsq hL hk hk13
  · exact h2 n k h hsq hL (by omega)

end OMA.R_mse_3683851_R1_H2_R1_H2_R1
