import OMAReductions.R_oeis_a333820_R1_H2_R2

-- Step oeis-a333820.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a333820.R1.H2.R2
-- Credit: @derek1403
-- Every totient value doubles: phi(2q) = 2 phi(q) for even q and phi(4q) = 2 phi(q) for odd q.
-- So a pair for n gives a pair for 2n (count_iff of the reduction).

theorem OMA.solution : OMA.R_oeis_a333820_R1_H2_R2.H1 := by
  unfold OMA.R_oeis_a333820_R1_H2_R2.H1
  have dbl : ∀ q : ℕ, 0 < q → ∃ q' : ℕ, 0 < q' ∧ q'.totient = 2 * q.totient := by
    intro q hq
    by_cases h2 : 2 ∣ q
    · exact ⟨2 * q, by omega, Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2⟩
    · refine ⟨4 * q, by omega, ?_⟩
      have hc : Nat.Coprime 4 q := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
        exact Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2)
      rw [Nat.totient_mul hc, show Nat.totient 4 = 2 by decide]
  intro n hn
  obtain ⟨q, r, hq, hr, he⟩ := (OMA.R_oeis_a333820_R1_H2_R2.count_iff n).mp hn
  obtain ⟨q', hq', eq⟩ := dbl q hq
  obtain ⟨r', hr', er⟩ := dbl r hr
  exact (OMA.R_oeis_a333820_R1_H2_R2.count_iff (2 * n)).mpr ⟨q', r', hq', hr', by rw [eq, er]; omega⟩
