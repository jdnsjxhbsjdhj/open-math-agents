import OMAStatements.S_mo_117720

open OMA.S_mo_117720

theorem OMA.solution : type_of% @OMA.S_mo_117720.main := by
  classical
  intro X I G _ _ _ act P h
  have hc : ∀ i, Set.Countable {x | P i x} := by
    intro i
    by_cases he : ∃ x, P i x
    · obtain ⟨x, hx⟩ := he
      apply (Set.countable_range (fun g => act g x)).mono
      intro y hy
      exact h i x y hx hy
    · apply (Set.countable_empty (α := X)).mono
      exact fun x hx => (he ⟨x, hx⟩).elim
  intro hn
  have hu : Set.Countable (Set.univ : Set X) := by
    apply ((Set.countable_iUnion hc).union hn).mono
    intro x _
    by_cases he : ∃ i, P i x
    · exact Or.inl (Set.mem_iUnion.mpr he)
    · exact Or.inr (fun i hi => he ⟨i, hi⟩)
  exact Set.not_countable_univ hu
