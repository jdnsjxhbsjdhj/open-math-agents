import OMAReductions.R_mo_148854_R1


theorem OMA.solution : OMA.R_mo_148854_R1.H1 := by
  intro G _ hinf
  refine ⟨Subgroup.center G, hinf, fun a ha b _ => ?_⟩
  exact (Subgroup.mem_center_iff.mp ha b).symm
