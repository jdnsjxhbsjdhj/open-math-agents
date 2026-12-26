import OMAStatements.S_mo_407500

open OMA.S_mo_407500

theorem OMA.solution : type_of% @OMA.S_mo_407500.main := by
  intro u x hu hx
  subst u
  subst x
  refine ⟨⟨?_⟩, ⟨?_⟩, ?_, rfl, rfl, ?_⟩
  · intro a b c
    apply Prod.ext <;> simp only [fuse] <;> ring
  · intro a b
    apply Prod.ext <;> simp only [fuse] <;> ring
  · intro a
    simp [fuse]
  · simp [fuse]
