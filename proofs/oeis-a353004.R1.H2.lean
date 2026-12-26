import OMAReductions.R_oeis_a353004_R1

-- Step oeis-a353004.R1.H2
-- Credit: @qwe75983

theorem OMA.solution : OMA.R_oeis_a353004_R1.H2 := by
  intro M _ h
  exact ⟨1002, 547, 3671, h.trans (by decide), by norm_num, by norm_num,
    ⟨273, rfl⟩, ⟨1835, rfl⟩, by decide, by decide⟩
