import OMAReductions.R_mo_208527_R1


theorem OMA.solution : OMA.R_mo_208527_R1.H1 := by
  intro K L _ _ _ _
  refine ⟨Int.natAbs_pos.mpr (NumberField.discr_ne_zero K), fun h => ?_⟩
  have hcast : ((NumberField.discr K).natAbs : ℤ) < ((NumberField.discr L).natAbs : ℤ) := by
    exact_mod_cast h
  rwa [Int.natCast_natAbs, Int.natCast_natAbs] at hcast
