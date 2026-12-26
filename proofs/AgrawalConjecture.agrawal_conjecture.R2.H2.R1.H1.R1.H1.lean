import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R1_H1_R1

-- Step AgrawalConjecture.agrawal_conjecture.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction AgrawalConjecture.agrawal_conjecture.R2.H2.R1.H1.R1
-- Credit: @survexman
-- H1 := ∀ p : ℕ, p ≤ 300 → IsWallSunSunPrime p → ¬ 5 ^ (p - 1) ≡ 1 [MOD p ^ 2]
-- For p = 2: the Lucas number L_2 = 3 is not 1 mod 4, so 2 is not Wall–Sun–Sun.
-- For every other 3 ≤ p ≤ 300 (prime or not), 5^(p-1) mod p^2 ≠ 1, checked by the kernel.

theorem OMA.solution : OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R1_H1_R1.H1 := by
  intro p hp hw h
  have key : ∀ q < 301, q ≠ 0 → q ≠ 1 → q ≠ 2 → 5 ^ (q - 1) % q ^ 2 ≠ 1 % q ^ 2 := by
    decide +kernel
  have h0 : p ≠ 0 := hw.prime.ne_zero
  have h1 : p ≠ 1 := hw.prime.ne_one
  by_cases h2 : p = 2
  · subst h2
    have := hw.lucasNumber_modeq
    revert this
    decide
  · exact key p (by omega) h0 h1 h2 h
