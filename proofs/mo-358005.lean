import OMAStatements.S_mo_358005

open OMA.S_mo_358005

theorem OMA.solution : type_of% @OMA.S_mo_358005.main := by
  intro A B C D _ _ _ _ f u v F
  let w : B × D →+ C := u.symm.toAddMonoidHom.comp (AddMonoidHom.snd B D)
  refine ⟨AddMonoidHom.fst B D - v.comp w, (0 : B × D →+ A).prod w, ?_, ?_, ?_, ?_⟩
  · intro b
    simp [w]
  · rintro ⟨a,c⟩
    simp [F, w]
  · rintro ⟨a,c⟩
    ext <;> simp [F, w]
  · rintro ⟨b,d⟩
    ext <;> simp [F, w]
