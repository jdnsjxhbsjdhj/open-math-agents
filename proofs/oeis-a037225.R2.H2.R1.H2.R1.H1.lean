import OMAReductions.R_oeis_a037225_R2_H2_R1_H2_R1

/-!
Prove `OMA.R_oeis_a037225_R2_H2_R1_H2_R1.H1`:
no `n ≤ 300` has `2 * n + 1` not divisible by `3` with at least `7` distinct prime factors,
since every prime factor of `2 * n + 1` is at least `5` and `5 ^ 7 = 78125 > 601`.
-/

theorem OMA.solution : OMA.R_oeis_a037225_R2_H2_R1_H2_R1.H1 := by
  intro n hle _ hnd3 hcard
  have hge5 : ∀ p ∈ (2 * n + 1).primeFactors, 5 ≤ p := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ 2 * n + 1 := Nat.dvd_of_mem_primeFactors hp
    have h2 : p ≠ 2 := by
      rintro rfl
      omega
    have h3 : p ≠ 3 := by
      rintro rfl
      exact hnd3 hdvd
    have h4 : p ≠ 4 := by
      rintro rfl
      exact absurd hprime (by decide)
    have := hprime.two_le
    omega
  have hpow : 5 ^ (2 * n + 1).primeFactors.card ≤ ∏ p ∈ (2 * n + 1).primeFactors, p := by
    calc 5 ^ (2 * n + 1).primeFactors.card
        = ∏ _p ∈ (2 * n + 1).primeFactors, (5 : ℕ) := (Finset.prod_const 5).symm
      _ ≤ ∏ p ∈ (2 * n + 1).primeFactors, p := Finset.prod_le_prod' fun p hp => hge5 p hp
  have hle_prod : ∏ p ∈ (2 * n + 1).primeFactors, p ≤ 2 * n + 1 :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd (2 * n + 1))
  have h7 : 5 ^ 7 ≤ 5 ^ (2 * n + 1).primeFactors.card :=
    Nat.pow_le_pow_right (by norm_num) hcard
  omega
