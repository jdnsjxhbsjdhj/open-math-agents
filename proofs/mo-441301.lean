import OMAStatements.S_mo_441301

/-
Source: https://mathoverflow.net/questions/441301
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)
-/

open OMA.S_mo_441301

theorem OMA.solution : type_of% @OMA.S_mo_441301.main := by
  intro K L _ _ _ _ m S
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨IntermediateField.adjoin K (Set.range x),
      IntermediateField.finiteDimensional_adjoin
        (fun y _ => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral),
      fun i => ⟨x i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩, fun f hf => ?_⟩
    have h := MvPolynomial.aeval_algebraMap_apply (B := L)
      (fun i => (⟨x i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩ :
        IntermediateField.adjoin K (Set.range x))) f
    have h' : MvPolynomial.aeval x f = algebraMap (IntermediateField.adjoin K (Set.range x)) L
        (MvPolynomial.aeval (fun i => (⟨x i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩ :
        IntermediateField.adjoin K (Set.range x))) f) := h
    rw [hx f hf] at h'
    exact (map_eq_zero_iff _ (algebraMap (IntermediateField.adjoin K (Set.range x)) L).injective).mp
      h'.symm
  · rintro ⟨F, _, x, hx⟩
    refine ⟨fun i => (x i : L), fun f hf => ?_⟩
    have h := MvPolynomial.aeval_algebraMap_apply (B := L) x f
    rw [hx f hf, map_zero] at h
    exact h
