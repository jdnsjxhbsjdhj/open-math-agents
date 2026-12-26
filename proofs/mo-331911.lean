import OMAStatements.S_mo_331911

open OMA.S_mo_331911

theorem OMA.solution : type_of% @OMA.S_mo_331911.main := by
  intro R M _ _ _ U V W D δ huv _ leib du dv x hx y h a
  have hy : y ∈ V := by
    simpa using V.sub_mem hx (huv h)
  have hd := du _ (U.neg_mem h)
  rw [neg_sub, map_sub] at hd
  refine ⟨dv x hx, ?_⟩
  rw [leib, add_sub_right_comm, ← smul_sub]
  exact V.add_mem (V.smul_mem a hd) (V.smul_mem _ hy)
