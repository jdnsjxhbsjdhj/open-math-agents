import OMAReductions.R_oeis_a203182_R1

-- Proof of oeis-a203182.R1.H1: for every M in [5, 999], the single prime p = 18913
-- works since p - 1 = 2^5 * 3 * 197 and p + 1 = 2 * 7^2 * 193, so both have
-- odd distinct prime-divisor sum 200.
private lemma pf_18912 : (18912 : ℕ).primeFactors = {2, 3, 197} := by
  have h1 : (18912 : ℕ) = 2 ^ 5 * (3 * 197) := by norm_num
  rw [h1, Nat.primeFactors_mul (by norm_num) (by norm_num)]
  rw [Nat.primeFactors_mul (by norm_num) (by norm_num)]
  rw [Nat.primeFactors_pow 2 (by norm_num)]
  rw [Nat.Prime.primeFactors (by norm_num : Nat.Prime 2)]
  rw [Nat.Prime.primeFactors (by norm_num : Nat.Prime 3)]
  rw [Nat.Prime.primeFactors (by norm_num : Nat.Prime 197)]
  ext q; simp; tauto

private lemma pf_18914 : (18914 : ℕ).primeFactors = {2, 7, 193} := by
  have h1 : (18914 : ℕ) = 2 * (7 ^ 2 * 193) := by norm_num
  rw [h1, Nat.primeFactors_mul (by norm_num) (by norm_num)]
  rw [Nat.primeFactors_mul (by norm_num) (by norm_num)]
  rw [Nat.primeFactors_pow 7 (by norm_num)]
  rw [Nat.Prime.primeFactors (by norm_num : Nat.Prime 2)]
  rw [Nat.Prime.primeFactors (by norm_num : Nat.Prime 7)]
  rw [Nat.Prime.primeFactors (by norm_num : Nat.Prime 193)]
  ext q; simp; tauto

theorem OMA.solution : OMA.R_oeis_a203182_R1.H1 := by
  intro M _ hM
  refine ⟨18913, by omega, by norm_num, ?_⟩
  change ∑ q ∈ (18912 : ℕ).primeFactors.erase 2, q = ∑ q ∈ (18914 : ℕ).primeFactors.erase 2, q
  rw [pf_18912, pf_18914]
  decide
