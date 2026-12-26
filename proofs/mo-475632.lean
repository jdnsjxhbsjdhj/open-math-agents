import OMAStatements.S_mo_475632

open CategoryTheory OMA.S_mo_475632

theorem OMA.solution : type_of% @OMA.S_mo_475632.main := by
  intro A B C D _ _ _ _ m n o d e f g r h k l hg hf hk
  constructor
  · intro x y
    simp only [second, AddMonoidHom.comp_apply, map_add, ← hg, ← hf x y,
      ← hk (f x) (f y), map_sub]
    abel
  · funext x y
    simp [second, add_assoc]
