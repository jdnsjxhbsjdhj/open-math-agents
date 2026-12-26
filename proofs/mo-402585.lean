import OMAStatements.S_mo_402585

-- Problem: mo-402585
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target (or theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402585.main) := by ...). No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_402585.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R M _ _ _ h
    refine ⟨?_, ?_, ?_⟩
    · -- a subrepresentation N is the quotient by its complement C
      intro N
      obtain ⟨C, hC⟩ := h N
      exact ⟨C, ⟨(Submodule.quotientEquivOfIsCompl C N hC.symm).symm⟩⟩
    · -- a quotient M / Q is isomorphic to a complement of Q
      intro Q
      obtain ⟨C, hC⟩ := h Q
      exact ⟨C, ⟨Submodule.quotientEquivOfIsCompl Q C hC⟩⟩
    · -- submodules of a semisimple module are semisimple, so W / U is a
      -- complement of U inside W, pushed forward into M
      intro U W _
      haveI : IsSemisimpleModule R M := { exists_isCompl := h }
      obtain ⟨C', hC'⟩ := exists_isCompl (U.comap W.subtype)
      refine ⟨C'.map W.subtype, h _, ⟨?_⟩⟩
      exact (Submodule.quotientEquivOfIsCompl _ C' hC').trans
        (Submodule.equivMapOfInjective W.subtype W.injective_subtype C')
  · intro k W hW
    unfold OMA.S_mo_402585.weightsSymmetric at hW
    have key : ∀ s : Multiset ℤ, (s.map (fun w => k - w)).sum = k * s.card - s.sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp [ih]; ring
    have := key W
    rw [hW] at this
    linarith
  · intro k t W hW
    unfold OMA.S_mo_402585.weightsSymmetric at *
    conv_rhs => rw [← hW]
    simp only [Multiset.map_map, Function.comp_def]
    congr 1
    funext w
    ring
