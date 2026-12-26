import OMAStatements.S_mo_492626

open OMA.S_mo_492626

theorem OMA.solution : type_of% @OMA.S_mo_492626.main := by
  intro A inst j mono dj extj idem meet
  have test : ∀ U, down U → ∀ x : A, covers j x U ↔ x ∈ j U := by
    intro U h x
    have d : down (Set.Iic x) := fun _ _ a b => le_trans a b
    unfold covers
    rw [meet U _ h d]
    exact ⟨fun h => h.1, fun h => ⟨h, extj _ d (Set.self_mem_Iic)⟩⟩
  intro U V hu hv x
  refine ⟨test U hu x, ?_, ?_⟩
  · intro h y hy
    exact (test U hu y).mpr (dj U hu hy ((test U hu x).mp h))
  · intro h k
    have sub : U ∩ Set.Iic x ⊆ j V := fun y hy => (test V hv y).mp (k y hy)
    apply (test V hv x).mpr
    rw [← idem V hv]
    exact mono sub h
