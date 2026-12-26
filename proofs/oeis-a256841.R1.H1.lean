import OMAReductions.R_oeis_a256841_R1

-- Step oeis-a256841.R1.H1: hypothesis H1 of reduction oeis-a256841.R1
-- Credit: @seionwon

theorem OMA.solution : OMA.R_oeis_a256841_R1.H1 := by
  intro p hp
  by_cases h13 : p = 13
  · subst h13
    exact ⟨1, by norm_num⟩
  · refine ⟨0, ?_⟩
    intro hd
    have hpow : p ∣ 13 ^ 4 := by simpa using hd
    have h13dvd : p ∣ 13 := hp.dvd_of_dvd_pow hpow
    exact h13 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h13dvd)
