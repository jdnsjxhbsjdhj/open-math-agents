import OMAStatements.S_mo_480142


theorem OMA.solution : type_of% @OMA.S_mo_480142.main := by
  refine ⟨fun R _ _ d A hA => ⟨fun x => Matrix.eq_zero_of_mulVec_eq_zero hA, by simp [← RingHom.mapMatrix_apply, ← RingHom.map_det, hA]⟩, fun R _ d A => Matrix.mulVec_surjective_iff_isUnit.trans (Matrix.isUnit_iff_isUnit_det A), ?_, by intros; exact Module.finrank_tensorProduct⟩
  simp [Matrix.det_fin_two_of, funext_iff, Fin.forall_fin_two, dotProduct]
  omega
