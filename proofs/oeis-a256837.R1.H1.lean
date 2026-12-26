import OMAReductions.R_oeis_a256837_R1

-- Proof of oeis-a256837.R1.H1: for every prime p, either k = 0 or k = 1 avoids
-- p dividing (2 * k)^2 + 6561, since the difference is 4 and 6561 is odd.
theorem OMA.solution : OMA.R_oeis_a256837_R1.H1 := by
  intro p hp
  by_cases h0 : p ∣ 6561
  · refine ⟨1, ?_⟩
    intro h1
    have h4 : p ∣ 4 := by
      have hsub := Nat.dvd_sub h1 h0
      simpa [show (2 * 1) ^ 2 + 6561 - 6561 = 4 by norm_num] using hsub
    have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa only [show 2 ^ 2 = 4 by norm_num] using h4)
    have heq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    subst heq
    norm_num at h0
  · exact ⟨0, by simpa using h0⟩
