import OMAStatements.S_arxiv_2005_00874

open AlgebraicGeometry CategoryTheory TopologicalSpace Limits

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_00874.main := by
  intro X Y _ _ _ _ f U V hU hV hUne e hf
  have hcompat : ∀ i j : Bool,
      pullback.fst (V i).ι (V j).ι ≫ ((e i).inv ≫ (U i).ι) =
      pullback.snd (V i).ι (V j).ι ≫ ((e j).inv ≫ (U j).ι) := by
    intro i j
    let P := pullback (V i).ι (V j).ι
    let p : P ⟶ Y := pullback.fst (V i).ι (V j).ι ≫ (V i).ι
    have : IsOpenImmersion p := inferInstance
    have : IsReduced P := isReduced_of_isOpenImmersion p
    let W := (U i ⊓ U j).toScheme
    let ki : W ⟶ (U i).toScheme := X.homOfLE inf_le_left
    let kj : W ⟶ (U j).toScheme := X.homOfLE inf_le_right
    have hlift : (ki ≫ (e i).hom) ≫ (V i).ι = (kj ≫ (e j).hom) ≫ (V j).ι := by
      rw [Category.assoc, Category.assoc, ← hf i, ← hf j, ← Category.assoc, ← Category.assoc]
      simp [ki, kj]
    let ι : W ⟶ P := pullback.lift (ki ≫ (e i).hom) (kj ≫ (e j).hom) hlift
    have hιp : ι ≫ p = ki ≫ (e i).hom ≫ (V i).ι := by
      dsimp only [p, ι]
      rw [← Category.assoc, pullback.lift_fst, Category.assoc]
    have hopen_ιp : IsOpenImmersion (ι ≫ p) := by
      rw [hιp]
      infer_instance
    have hW_ne : Nonempty W := by
      have hne : ((U i : Set X) ∩ (U j : Set X)).Nonempty :=
        (PreirreducibleSpace.isPreirreducible_univ (X := X) (U i : Set X) (U j : Set X)
          (U i).isOpen (U j).isOpen (by simpa using hUne i) (by simpa using hUne j)).mono
          Set.inter_subset_right
      rcases hne with ⟨x, hx⟩
      exact ⟨⟨x, hx⟩⟩
    have hdom_ιp : IsDominant (ι ≫ p) := by
      rw [AlgebraicGeometry.isDominant_iff]
      have hopen : IsOpen (Set.range (ι ≫ p)) :=
        (ι ≫ p).isOpenEmbedding.isOpen_range
      have hne : (Set.range (ι ≫ p)).Nonempty := Set.range_nonempty _
      exact hopen.dense hne
    have : IsDominant ι := IsDominant.of_comp_of_isOpenImmersion ι p
    apply AlgebraicGeometry.ext_of_isDominant ι
    dsimp only [ι]
    rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc,
      Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]
    simp [ki, kj]
  let g : Y ⟶ X :=
    (Y.openCoverOfIsOpenCover V hV).glueMorphisms (fun i => (e i).inv ≫ (U i).ι) hcompat
  have hgf : g ≫ f = 𝟙 Y := by
    apply (Y.openCoverOfIsOpenCover V hV).hom_ext
    intro i
    change (V i).ι ≫ g ≫ f = (V i).ι ≫ 𝟙 Y
    rw [Category.comp_id, ← Category.assoc]
    have hgi : (V i).ι ≫ g = (e i).inv ≫ (U i).ι :=
      (Y.openCoverOfIsOpenCover V hV).ι_glueMorphisms _ hcompat i
    rw [hgi, Category.assoc, hf i, Iso.inv_hom_id_assoc]
  have hfg : f ≫ g = 𝟙 X := by
    apply (X.openCoverOfIsOpenCover U hU).hom_ext
    intro i
    change (U i).ι ≫ f ≫ g = (U i).ι ≫ 𝟙 X
    rw [Category.comp_id, ← Category.assoc, hf i, Category.assoc]
    have hgi : (V i).ι ≫ g = (e i).inv ≫ (U i).ι :=
      (Y.openCoverOfIsOpenCover V hV).ι_glueMorphisms _ hcompat i
    rw [hgi, Iso.hom_inv_id_assoc]
  exact ⟨⟨g, hfg, hgf⟩⟩
