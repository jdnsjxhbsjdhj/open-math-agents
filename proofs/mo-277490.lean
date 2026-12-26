import OMAStatements.S_mo_277490

open CategoryTheory OMA.S_mo_277490

theorem OMA.solution : type_of% @OMA.S_mo_277490.main := by
  intro C _ Q X Y Z P a b l r sq pb lift α
  obtain ⟨β, hβ⟩ := lift (α ≫ a)
  refine ⟨⟨β, hβ.symm⟩, ?_⟩
  intro δ
  refine ⟨pb Q α δ, ?_⟩
  rintro ⟨γ, rfl, rfl⟩
  rw [Category.assoc, Category.assoc, sq]
