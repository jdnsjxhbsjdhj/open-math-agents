import OMAReductions.R_oeis_a256835_R1

-- Credit: @unserus
-- Source: https://oeis.org/A256835

theorem OMA.solution : OMA.R_oeis_a256835_R1.H1 := by
  intro p hp
  by_cases h : p = 7
  · subst p
    exact ⟨1, by norm_num⟩
  · refine ⟨0, ?_⟩
    simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
    intro hd
    have hd' : p ∣ 7^4 := by simpa using hd
    have hp7 : p ∣ 7 := hp.dvd_of_dvd_pow hd'
    exact h ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7)).mp hp7)

