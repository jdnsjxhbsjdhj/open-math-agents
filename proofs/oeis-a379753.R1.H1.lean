import OMAReductions.R_oeis_a379753_R1

-- Step oeis-a379753.R1.H1: hypothesis H1 of reduction oeis-a379753.R1
-- Credit: @circular-reference-101
-- H1 := ∀ k : ℕ, IsRecord k → InA126706 k

open OMA.S_oeis_a379753 in
theorem OMA.solution : OMA.R_oeis_a379753_R1.H1 := by
  intro k ⟨⟨hsq, hcard⟩, _⟩
  have hk0 : k ≠ 0 := by
    by_contra! h
    simp [h] at hcard
  refine ⟨Nat.one_le_iff_ne_zero.mpr hk0, hsq, ?_⟩
  rintro ⟨p, e, hp, he, rfl⟩
  simpa [Nat.primeFactors_prime_pow he.ne' hp.nat_prime] using hcard
