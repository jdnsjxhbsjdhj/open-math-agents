import OMAStatements.S_mo_316617

open CategoryTheory Limits MonoidalCategory

open OMA.S_mo_316617


theorem OMA.solution : type_of% @OMA.S_mo_316617.main := by
  intro C _ _ D _ _ L _ R h
  obtain ⟨Z, ⟨e⟩⟩ := h.mem_essImage (𝟙_ D)
  change L.obj R ⊗ Z ≅ 𝟙_ D at e
  have key : ∀ (A : D) (f g : A ⟶ L.obj R), f = g := by
    intro A f g
    let z : A ⟶ Z := CartesianMonoidalCategory.toUnit A ≫ e.inv ≫ CartesianMonoidalCategory.snd _ _
    have : CartesianMonoidalCategory.lift f z = CartesianMonoidalCategory.lift g z := by
      rw [← cancel_mono e.hom]
      exact CartesianMonoidalCategory.toUnit_unique _ _
    simpa using congrArg (· ≫ CartesianMonoidalCategory.fst _ _) this
  let pt : 𝟙_ D ⟶ L.obj R := e.inv ≫ CartesianMonoidalCategory.fst _ _
  have hT : IsTerminal (L.obj R) :=
    IsTerminal.ofUniqueHom (fun A => CartesianMonoidalCategory.toUnit A ≫ pt) (fun A m => key _ _ _)
  refine ⟨⟨hT⟩, fun X => ?_⟩
  have h2 : IsIso (CartesianMonoidalCategory.snd (L.obj R) (L.obj X)) := by
    refine ⟨CartesianMonoidalCategory.lift (hT.from _) (𝟙 _), ?_, ?_⟩
    · apply CartesianMonoidalCategory.hom_ext
      · exact key _ _ _
      · simp
    · simp
  have h3 : L.map (CartesianMonoidalCategory.snd R X) =
      (CartesianMonoidalCategory.prodComparisonIso L R X).hom ≫
        CartesianMonoidalCategory.snd (L.obj R) (L.obj X) := by
    simp [CartesianMonoidalCategory.prodComparisonIso_hom]
  rw [h3]
  infer_instance
