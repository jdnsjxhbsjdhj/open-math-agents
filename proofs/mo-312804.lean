import OMAStatements.S_mo_312804

open OMA.S_mo_312804

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_312804.main := by
  intro C _ _ _
  refine ⟨⟨fun Y => ⟨⟨⟨Under.homMk Y.hom (by simp)⟩, fun a => ?_⟩⟩,
    fun Y => ⟨⟨⟨Under.homMk (terminal.from Y.right) (terminal.hom_ext _ _)⟩,
      fun a => ?_⟩⟩⟩, fun X => ⟨fun u => coprod.inr ≫ u.right,
      fun p => Under.homMk (coprod.desc X.hom p) (coprod.inl_desc _ _),
      fun u => ?_, fun p => coprod.inr_desc _ _⟩, fun f u => (Category.assoc ..).symm⟩
  · ext
    simpa using Under.w a
  · ext
    exact terminal.hom_ext _ _
  · ext
    exact coprod.hom_ext ((coprod.inl_desc _ _).trans (Under.w u).symm) (coprod.inr_desc _ _)
