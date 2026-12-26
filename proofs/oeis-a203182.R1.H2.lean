import OMAReductions.R_oeis_a203182_R1

-- Step oeis-a203182.R1.H2
-- Credit: @qwe75983

theorem OMA.solution : OMA.R_oeis_a203182_R1.H2 := by
  intro M _ h
  refine ⟨18913, h.trans (by decide), by norm_num, ?_⟩
  -- 18912 = 2^5 * 3 * 197 and 18914 = 2 * 7^2 * 193.
  -- The distinct odd factors sum to 200 on either side.
  change (∑ q ∈ (18912 : ℕ).primeFactors.erase 2, q) =
    ∑ q ∈ (18914 : ℕ).primeFactors.erase 2, q
  decide +kernel
