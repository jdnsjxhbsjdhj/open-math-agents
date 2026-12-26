import OMAReductions.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1

-- Reduction mse-3683851.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step mse-3683851.R1.H2.R1.H2.R1.H2.R1.H2.
-- Credit: @bigdegenenergy
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
-- Split of the smooth count at k = 24.
-- H1 is the finite window 20 to 23: there the primes below k are 2, 3, 5, 7, 11, 13, 17, 19 and
-- lcm(1, …, k - 1) = 232792560. A Python enumeration of all 55475 numbers above 400 that are
-- 19-smooth (up to that lcm plus 23) shows every window of length k holds at most 8 such
-- numbers, which is pi(k - 1). Compositeness is not needed.
-- H2 is the remaining open core 24 to infinity.

namespace OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- Smooth count for `20 ≤ k ≤ 23`. -/
def H1 : Prop :=
  ∀ n k : ℕ, (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    n ≤ (Finset.Icc 1 (k - 1)).lcm id → 20 ≤ k → k ≤ 23 →
    ((Finset.range k).filter (fun i => ∀ p ∈ (n + i).primeFactors, p < k)).card ≤
      ((Finset.range k).filter Nat.Prime).card

/-- Smooth count for `24 ≤ k`. -/
def H2 : Prop :=
  ∀ n k : ℕ, (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    n ≤ (Finset.Icc 1 (k - 1)).lcm id → 24 ≤ k →
    ((Finset.range k).filter (fun i => ∀ p ∈ (n + i).primeFactors, p < k)).card ≤
      ((Finset.range k).filter Nat.Prime).card

theorem main : H1 → H2 → OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n k h hsq hL hk
  by_cases hk23 : k ≤ 23
  · exact h1 n k h hsq hL hk hk23
  · exact h2 n k h hsq hL (by omega)

end OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1
