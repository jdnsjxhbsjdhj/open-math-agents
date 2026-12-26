import OMAStatements.S_mo_249616
/- Crux. For all schemes X Y in universe 0, every p : X ⟶ Spec (.of ℂ)
and every i : Y ⟶ X, if Y is integral, i is a closed immersion, and
i ≫ p is locally of finite presentation, then there exists U : X.Opens
such that Dense (i ⁻¹' (U : Set X)) and Smooth ((i ⁻¹ᵁ U).ι ≫ i ≫ p).
The ambient morphism may be the inclusion of this open. -/
open CategoryTheory AlgebraicGeometry Scheme Hom in
theorem OMA.solution : type_of% @OMA.S_mo_249616.main := fun X Y p i ⟨_, _, _, _⟩ _ _ _ _ _ => by
  have := LocallyOfFiniteType.isLocallyNoetherian p
  obtain ⟨V, o, h⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.1 (i ≫ p).smoothLocus.2
  let U : X.Opens := ⟨V, o⟩
  have d : Dense (i ⁻¹' V) := h ▸ (i ≫ p).dense_smoothLocus_of_perfectField
  have ⟨y, z⟩ := d.nonempty
  have : Nonempty U := ⟨_, z⟩
  have : Nonempty (i ⁻¹ᵁ U) := ⟨y, z⟩
  refine ⟨U, U.ι, ⟨?_, ?_, ?_, ?_⟩, _, i ∣_ U, ⟨?_, ?_, U, U.2.dense ⟨_, z⟩, (isPullback_morphismRestrict U.ι U).isIso_fst_of_mono, d, ?_⟩, ?_⟩ <;> try infer_instance
  · rw [← (i ∣_ U).isClosedEmbedding.isClosed_range.closure_eq, morphismRestrict_base]
    exact congrArg _ ((V.range_restrictPreimage i).trans (Set.ext fun x => (and_iff_left x.2).symm))
  · simp [← smoothLocus_eq_top_iff, ← preimage_smoothLocus_eq, ← show i ⁻¹ᵁ U = _ from SetLike.ext' h]
