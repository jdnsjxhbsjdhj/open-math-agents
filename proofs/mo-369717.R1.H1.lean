import OMAReductions.R_mo_369717_R1

open OMA.S_mo_369717

theorem OMA.solution : OMA.R_mo_369717_R1.H1 := by
  refine ⟨?_, fun a ha x y _ hxy => ?_⟩
  · unfold mertens
    have hfl : ⌊(1 : ℝ)⌋₊ = 1 := by norm_num
    rw [hfl]
    simp
  · unfold weightSum
    refine ⟨Finset.sum_nonneg (fun n _ => ha n), ?_⟩
    have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊y⌋₊ :=
      Finset.Icc_subset_Icc_right (Nat.floor_le_floor hxy)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => ha n)
