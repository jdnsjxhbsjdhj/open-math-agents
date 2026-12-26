import OMAReductions.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction mse-3683851.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1 of step mse-3683851.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.
-- Credit: @bigdegenenergy
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
-- Split of the smooth count: the finite window k ∈ {26, 27, 28, 29} and the open core 30 ≤ k.
-- For these k the primes below k are 2, 3, 5, 7, 11, 13, 17, 19, 23 (pi(k - 1) = 9) and
-- lcm(1, …, k - 1) is 26771144400 (k = 26, 27) or 80313433200 (k = 28, 29). A Python enumeration
-- of all 467403 numbers that are 23-smooth up to 80313433229 shows that every window of length k
-- that starts above k ^ 2 holds at most 9 of them. Compositeness is not needed.
-- The window is cut at n = 2000000000 and n = 15000000000 to keep each kernel check small.
-- H4 is the remaining open core 30 to infinity.

namespace OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

/-- Smooth count for `26 ≤ k ≤ 29` and `k ^ 2 < n ≤ 2000000000`. -/
def H1 : Prop :=
  ∀ n k : ℕ, (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    n ≤ 2000000000 → 26 ≤ k → k ≤ 29 →
    ((Finset.range k).filter (fun i => ∀ p ∈ (n + i).primeFactors, p < k)).card ≤
      ((Finset.range k).filter Nat.Prime).card

/-- Smooth count for `26 ≤ k ≤ 29` and `2000000000 < n ≤ 15000000000`. -/
def H2 : Prop :=
  ∀ n k : ℕ, (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    2000000000 < n → n ≤ 15000000000 → 26 ≤ k → k ≤ 29 →
    ((Finset.range k).filter (fun i => ∀ p ∈ (n + i).primeFactors, p < k)).card ≤
      ((Finset.range k).filter Nat.Prime).card

/-- Smooth count for `26 ≤ k ≤ 29` and `15000000000 < n ≤ lcm(1, …, k - 1)`. -/
def H3 : Prop :=
  ∀ n k : ℕ, (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    15000000000 < n → n ≤ (Finset.Icc 1 (k - 1)).lcm id → 26 ≤ k → k ≤ 29 →
    ((Finset.range k).filter (fun i => ∀ p ∈ (n + i).primeFactors, p < k)).card ≤
      ((Finset.range k).filter Nat.Prime).card

/-- Smooth count for `30 ≤ k`. -/
def H4 : Prop :=
  ∀ n k : ℕ, (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    n ≤ (Finset.Icc 1 (k - 1)).lcm id → 30 ≤ k →
    ((Finset.range k).filter (fun i => ∀ p ∈ (n + i).primeFactors, p < k)).card ≤
      ((Finset.range k).filter Nat.Prime).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 n k h hsq hL hk
  by_cases hk29 : k ≤ 29
  · by_cases hn1 : n ≤ 2000000000
    · exact h1 n k h hsq hn1 hk hk29
    · by_cases hn2 : n ≤ 15000000000
      · exact h2 n k h hsq (by omega) hn2 hk hk29
      · exact h3 n k h hsq (by omega) hL hk hk29
  · exact h4 n k h hsq hL (by omega)

end OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
