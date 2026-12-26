import OMAStatements.S_mo_220850

open OMA.S_mo_220850

theorem OMA.solution : type_of% @OMA.S_mo_220850.main := by
  intro A B _ _ _ _ R S
  constructor
  · rintro ⟨e, he⟩
    have f (r : R) : ∃ s : S, e (.inr r) = .inr s := by
      cases h : e (.inr r) with
      | inr s => exact ⟨s,rfl⟩
      | inl a => exact False.elim ((he a.1 (.inr r)).mpr (by rw [h]; exact rfl))
    choose g hg using f
    refine ⟨Equiv.ofBijective g ⟨?_, ?_⟩⟩
    · intro r t h
      exact Sum.inr.inj (e.injective ((hg r).trans (by rw [h, hg t])))
    · intro s
      obtain ⟨x,hx⟩ := e.surjective (.inr s)
      cases x with
      | inr r => exact ⟨r, Sum.inr.inj ((hg r).symm.trans hx)⟩
      | inl a =>
        have bad := (he a.1 (.inl a)).mp rfl
        rw [hx] at bad
        exact False.elim bad
  · rintro ⟨u⟩
    let v : ∀ i, A i ≃ B i := fun i => nonempty_equiv_of_countable.some
    refine ⟨Equiv.sumCongr (Equiv.sigmaCongrRight v) u, ?_⟩
    intro n x
    cases x <;> rfl
