import OMAReductions.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1

-- Step WieferichPrime.exists_isWieferichPrimeBase_47.R1.H2: hypothesis H2 of reduction WieferichPrime.exists_isWieferichPrimeBase_47.R1
-- Credit: @sdphadke
-- H2 := (∀ a : ℕ, {p : ℕ | IsWieferichPrimeBase a p}.Infinite) →     ∃ p, IsWieferichPrimeBase 47 p

theorem OMA.solution : OMA.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1.H2 := by
  intro h
  obtain ⟨p, hp⟩ := (h 47).nonempty
  exact ⟨p, hp⟩

