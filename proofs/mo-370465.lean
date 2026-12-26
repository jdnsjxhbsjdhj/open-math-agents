import OMAStatements.S_mo_370465

open AlgebraicGeometry CategoryTheory Limits

-- The fppf cover U -> T lifts every section, so f is locally surjective, hence a regular
-- epimorphism of sheaves, hence the coequalizer of its kernel pair.
theorem OMA.solution : type_of% @OMA.S_mo_370465.main := fun _ _ f h =>
  have : Sheaf.IsLocallySurjective f := ⟨fun s =>
    let ⟨_, g, l, _, _, e, k, _⟩ := h _ s
    have : Surjective g := ⟨e⟩
    Scheme.fppfTopology.superset_covering ((Sieve.generate_le_iff _ _).2 fun _ _ ⟨⟩ => ⟨⟨l⟩, k⟩)
      (Precoverage.generate_mem_toGrothendieck (R := .singleton g) (by simp))⟩
  ⟨(IsKernelPair.of_hasPullback _).toCoequalizer (regularEpiOfEpi _)⟩
