import OMAReductions.R_opg_intersecting_two_perfect_matchings_R2

-- Credit: @kkvirani
-- Source: https://www.openproblemgarden.org/op/intersecting_two_perfect_matchings

theorem OMA.solution : OMA.R_opg_intersecting_two_perfect_matchings_R2.H2 := by
  classical
  intro V _ G _ _ _ h
  obtain ⟨M, N, hM, hN, hMN⟩ := h
  refine ⟨M, N, hM, hN, ?_⟩
  rw [hMN]
  rintro ⟨S, hS, hodd⟩
  have he : OMA.S_opg_intersecting_two_perfect_matchings.edgeCut G S = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun e he => hS he)
  simp [he] at hodd

