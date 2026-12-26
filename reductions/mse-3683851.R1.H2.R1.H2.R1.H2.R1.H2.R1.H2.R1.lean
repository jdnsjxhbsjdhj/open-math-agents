import OMAReductions.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction mse-3683851.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step mse-3683851.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.
-- Credit: @bigdegenenergy
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
-- Split of the smooth count: the finite window k ∈ {24, 25} and the open core 26 ≤ k.
-- For k ∈ {24, 25} the primes below k are 2, 3, 5, 7, 11, 13, 17, 19, 23 (pi(k - 1) = 9) and
-- lcm(1, …, k - 1) = 5354228880. A Python enumeration of all 220238 numbers that are 23-smooth
-- (up to that lcm plus 25) shows that every window of length 25 that starts at such a number
-- above 576 holds at most 9 of them. Compositeness is not needed. The window is cut at
-- n = 150000000 and n = 1400000000 so that each kernel check has about 73000 starts.
-- H4 is the remaining open core 26 to infinity.

namespace OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- Smooth count for `24 ≤ k ≤ 25` and `k ^ 2 < n ≤ 150000000`. -/
def H1 : Prop :=
  ∀ n k : ℕ, (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    n ≤ 150000000 → 24 ≤ k → k ≤ 25 →
    ((Finset.range k).filter (fun i => ∀ p ∈ (n + i).primeFactors, p < k)).card ≤
      ((Finset.range k).filter Nat.Prime).card

/-- Smooth count for `24 ≤ k ≤ 25` and `150000000 < n ≤ 1400000000`. -/
def H2 : Prop :=
  ∀ n k : ℕ, (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    150000000 < n → n ≤ 1400000000 → 24 ≤ k → k ≤ 25 →
    ((Finset.range k).filter (fun i => ∀ p ∈ (n + i).primeFactors, p < k)).card ≤
      ((Finset.range k).filter Nat.Prime).card

/-- Smooth count for `24 ≤ k ≤ 25` and `1400000000 < n ≤ lcm(1, …, k - 1)`. -/
def H3 : Prop :=
  ∀ n k : ℕ, (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    1400000000 < n → n ≤ (Finset.Icc 1 (k - 1)).lcm id → 24 ≤ k → k ≤ 25 →
    ((Finset.range k).filter (fun i => ∀ p ∈ (n + i).primeFactors, p < k)).card ≤
      ((Finset.range k).filter Nat.Prime).card

/-- Smooth count for `26 ≤ k`. -/
def H4 : Prop :=
  ∀ n k : ℕ, (∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) → k ^ 2 < n →
    n ≤ (Finset.Icc 1 (k - 1)).lcm id → 26 ≤ k →
    ((Finset.range k).filter (fun i => ∀ p ∈ (n + i).primeFactors, p < k)).card ≤
      ((Finset.range k).filter Nat.Prime).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n k h hsq hL hk
  by_cases hk25 : k ≤ 25
  · by_cases hn1 : n ≤ 150000000
    · exact h1 n k h hsq hn1 hk hk25
    · by_cases hn2 : n ≤ 1400000000
      · exact h2 n k h hsq (by omega) hn2 hk hk25
      · exact h3 n k h hsq (by omega) hL hk hk25
  · exact h4 n k h hsq hL (by omega)

end OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
