import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R3_H4_R1

-- Step OeisA215926.conjecture_1.R1.H1.R3.H4.R1.H1: hypothesis H1 of reduction OeisA215926.conjecture_1.R1.H1.R3.H4.R1
-- H1 := ∀ n : ℕ, 1 < n → n ≤ 301 → Odd n → ¬ 3 ∣ n → ¬ 5 ∣ n → ¬ 7 ∣ n → 27 ≤ n.primeFactors.card →     1 + sigma 1 n ≠ 2 * n
-- Vacuous: n has at least 27 distinct prime factors, so 2 ^ 27 ≤ ∏ p ≤ n ≤ 301.

theorem OMA.solution : OMA.R_OeisA215926_conjecture_1_R1_H1_R3_H4_R1.H1 := by
  intro n h1 h301 _ _ _ _ hcard
  exfalso
  have hn : n ≠ 0 := by omega
  have hprod : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have hdvd : ∏ p ∈ n.primeFactors, p ≤ n :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  have h27 : 2 ^ 27 ≤ 2 ^ n.primeFactors.card := Nat.pow_le_pow_right (by norm_num) hcard
  omega
