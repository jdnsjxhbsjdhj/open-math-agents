import OMAStatements.S_mo_178533

open OMA.S_mo_178533

theorem OMA.solution : type_of% @OMA.S_mo_178533.main := by
  intro X J A E _ _ _ _ ι o q f ho hg hq hf
  by_contra! h
  have sub : AddSubgroup.closure (Set.range ι) ≤ (f.comp q).ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨x, rfl⟩
    change f (q (ι x)) = 0
    simpa [ho] using h x
  rw [hg] at sub
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  obtain ⟨a, rfl⟩ := hf e
  obtain ⟨j, rfl⟩ := hq a
  exact he (sub (show j ∈ (⊤ : AddSubgroup J) from trivial))
