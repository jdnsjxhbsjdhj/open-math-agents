import OMAReductions.R_oeis_a055032_R1_H2_R1_H2_R1

-- Credit: @wholien
-- Every composite in this range fails a test even without squarefreeness.
set_option maxRecDepth 4000 in
private theorem sieve : ∀ n ≤ 302, 2 ≤ n →
    (n.primeFactorsList.all fun p => decide (p - 1 ∣ n - 1 ∧ p ∣ n / p - 1)) = true → n.Prime := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a055032_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _ h
  apply sieve n hi lo
  refine List.all_eq_true.mpr fun p hp => decide_eq_true ?_
  exact h p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)
