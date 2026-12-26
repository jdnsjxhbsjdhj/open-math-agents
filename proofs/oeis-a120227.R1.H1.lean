import OMAReductions.R_oeis_a120227_R1

-- Step oeis-a120227.R1.H1
-- Credit: @qwe75983

theorem OMA.solution : OMA.R_oeis_a120227_R1.H1 := by
  intro p hp
  -- At k = 0 the two forms give 5 and 1, so only the prime 5 needs a second witness.
  by_cases h : p ∣ 5
  · have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h
    subst p
    exact ⟨2, by decide, by decide, by decide⟩
  · exact ⟨0, by decide, h, hp.not_dvd_one⟩
