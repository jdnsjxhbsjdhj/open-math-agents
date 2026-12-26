import OMAStatements.S_mo_194993

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OMA.S_mo_194993

namespace OMA.S_mo_194993

variable {X H C : Scheme.{0}}

private lemma radical_of_reduced (J : X.IdealSheafData)
    [AlgebraicGeometry.IsReduced J.subscheme] : J.radical = J := by
  ext W : 2
  change (J.ideal W).radical = J.ideal W
  rw [Ideal.radical_eq_iff, ← J.ker_subschemeι_app W]
  exact (RingHom.ker_isRadical_iff_reduced_of_surjective
    (f := (J.subschemeι.app W).hom) (J.subschemeι_app_surjective W)).mpr inferInstance

private lemma support_eq (J : X.IdealSheafData) [AlgebraicGeometry.IsIntegral J.subscheme] :
    closure {J.subschemeι (genericPoint J.subscheme)} = (J.support : Set X) := by
  have h := (genericPoint_spec J.subscheme).image J.subschemeι.continuous
  rw [Set.image_univ, J.range_subschemeι, J.support.isClosed.closure_eq] at h
  exact h.def

private lemma cycle_injective : Function.Injective (fundamentalCycle (X := X)) := by
  classical
  intro I J e
  let _ := I.property
  let _ := J.property
  have h := congrArg (fun z : AlgebraicCycle X ℤ ↦ z (I.val.subschemeι
    (genericPoint I.val.subscheme))) e
  have he : I.val.subschemeι (genericPoint I.val.subscheme) =
      J.val.subschemeι (genericPoint J.val.subscheme) := by
    by_contra hn
    simp [fundamentalCycle, hn] at h
  have hs : I.val.support = J.val.support := by
    apply SetLike.coe_injective
    rw [← support_eq, ← support_eq, he]
  apply Subtype.ext
  rw [← radical_of_reduced I.val, ← radical_of_reduced J.val,
    ← Scheme.IdealSheafData.vanishingIdeal_support,
    ← Scheme.IdealSheafData.vanishingIdeal_support, hs]

-- 对角线是闭浸入。只需检查纤维积的闭点，这些点都来自复数值点。
private lemma universal_of_closed (p : C ⟶ Spec (.of ℂ)) [LocallyOfFiniteType p]
    (g : H ⟶ C) [LocallyOfFiniteType g] [IsSeparated g]
    (hinj : Set.InjOn g (closedPoints H)) : UniversallyInjective g := by
  let a := pullback.fst g g
  let b := pullback.snd g g
  let q := a ≫ g ≫ p
  have : JacobsonSpace H := LocallyOfFiniteType.jacobsonSpace (g ≫ p)
  have : JacobsonSpace ↥(pullback g g : Scheme.{0}) := LocallyOfFiniteType.jacobsonSpace q
  rw [UniversallyInjective.iff_diagonal, surjective_iff, ← Set.range_eq_univ,
    ← (pullback.diagonal g).isClosedEmbedding.isClosed_range.closure_eq]
  refine dense_iff_closure_eq.mp (Dense.mono ?_ (dense_iff_closure_eq.mpr closure_closedPoints))
  intro z hz
  have hab : a ≫ g = b ≫ g := pullback.condition
  have he : a z = b z := hinj (a.closePoints_subset_preimage_closedPoints hz)
    (b.closePoints_subset_preimage_closedPoints hz) (by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hab])
  let t := pointOfClosedPoint q z hz
  have ht : t ≫ a = t ≫ b := by
    apply ext_of_apply_closedPoint_eq (g ≫ p)
    · rw [Category.assoc]; exact pointOfClosedPoint_comp q z hz
    · rw [Category.assoc, ← Category.assoc b, ← hab, Category.assoc]
      exact pointOfClosedPoint_comp q z hz
    · exact (Scheme.Hom.comp_apply t a _).trans ((congrArg a (pointOfClosedPoint_apply q z hz _)).trans
        (he.trans ((congrArg b (pointOfClosedPoint_apply q z hz _)).symm.trans
          (Scheme.Hom.comp_apply t b _).symm)))
  have hd : (t ≫ a) ≫ pullback.diagonal g = t := by
    apply pullback.hom_ext
    · simp [a]
    · rw [Category.assoc, pullback.diagonal_snd]; exact ht
  refine ⟨(t ≫ a) (IsLocalRing.closedPoint ℂ), ?_⟩
  refine (Scheme.Hom.comp_apply (t ≫ a) (pullback.diagonal g) _).symm.trans ?_
  rw [hd]
  exact pointOfClosedPoint_apply q z hz _

private lemma image_integral (f : H ⟶ C) [QuasiCompact f] [AlgebraicGeometry.IsIntegral H] :
    AlgebraicGeometry.IsIntegral f.image := by
  apply (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
  constructor
  · apply (irreducibleSpace_def _).mpr
    have h := (genericPoint_spec H).image f.toImage.continuous
    rw [Set.image_univ, f.toImage.denseRange.closure_range] at h
    exact h.isIrreducible
  · apply (AlgebraicGeometry.IsReduced.iff_of_openCover _ f.ker.subschemeCover.openCover).mpr
    intro (W : C.affineOpens)
    change AlgebraicGeometry.IsReduced (Spec (.of (Γ(C, W.val) ⧸ f.ker.ideal W)))
    apply (affine_isReduced_iff _).mpr
    change _root_.IsReduced (Γ(C, W.val) ⧸ f.ker.ideal W)
    rw [← Ideal.isRadical_iff_quotient_reduced, f.ker_apply]
    rintro x ⟨n, hn⟩
    rw [RingHom.mem_ker, map_pow] at hn
    exact RingHom.mem_ker.mpr (IsNilpotent.mk _ n hn).eq_zero

-- 特征零时纯不可分扩张是平凡扩张。
private lemma residue_iso (p : C ⟶ Spec (.of ℂ)) (g : H ⟶ C)
    [UniversallyInjective g] (x : H) : IsIso (g.residueFieldMap x) := by
  let i : ℂ →+* C.residueField (g x) :=
    (Spec.preimage (C.fromSpecResidueField (g x) ≫ p)).hom
  have : CharZero (C.residueField (g x)) := charZero_of_injective_ringHom i.injective
  let _ := (g.residueFieldMap x).hom.toAlgebra
  have : IsPurelyInseparable (C.residueField (g x)) (H.residueField x) :=
    (((tfae_universallyInjective g).out 0 2 rfl rfl).mp ‹UniversallyInjective g›).2 x
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(g.residueFieldMap x).hom.injective, fun y ↦ ?_⟩
  obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem (C.residueField (g x)) 1 y
  rw [one_pow, pow_one] at ha
  exact ⟨a, ha⟩

-- 在泛点取剩余域映射的逆，再将它延拓为开集上的截面。
private lemma exists_section [AlgebraicGeometry.IsIntegral H] [AlgebraicGeometry.IsIntegral C]
    (p : C ⟶ Spec (.of ℂ)) (g : H ⟶ C) [IsDominant g] [LocallyOfFiniteType g]
    [UniversallyInjective g] :
    ∃ (V : C.Opens) (s : V.toScheme ⟶ H), Dense (V : Set C) ∧ s ≫ g = V.ι := by
  let x := genericPoint H
  have he : g x = genericPoint C := by
    have h := (genericPoint_spec H).image g.continuous
    rw [Set.image_univ, g.denseRange.closure_range] at h
    exact h.eq (genericPoint_spec C)
  have : IsIso (C.residue (g x)) := by
    rw [he, ConcreteCategory.isIso_iff_bijective]
    exact ⟨(show C.functionField →+* C.residueField (genericPoint C) from
      (C.residue (genericPoint C)).hom).injective, C.residue_surjective _⟩
  have := residue_iso p g x
  let φ := inv (Spec.map (C.residue (g x))) ≫ inv (Spec.map (g.residueFieldMap x)) ≫
    H.fromSpecResidueField x
  have hφ : φ ≫ g = C.fromSpecStalk (g x) ≫ 𝟙 C := by
    dsimp only [φ]
    rw [Category.assoc, Category.assoc, ← g.SpecMap_residueFieldMap_fromSpecResidueField,
      IsIso.inv_hom_id_assoc, Scheme.fromSpecResidueField, IsIso.inv_hom_id_assoc, Category.comp_id]
  obtain ⟨V, hx, s, -, hs⟩ := spread_out_of_isGermInjective' (𝟙 C) g φ hφ
  exact ⟨V, s, V.isOpen.dense ⟨_, hx⟩, by simpa using hs⟩

-- 由分离性，只要在稠密的好开集上验证截面给出的逆等式。
private lemma iso_from_section [AlgebraicGeometry.IsIntegral H]
    (f : H ⟶ C) [IsSeparated f] (U : H.Opens) [Nonempty U]
    [UniversallyInjective (U.ι ≫ f)] (V : C.Opens)
    (s : V.toScheme ⟶ U.toScheme) (hs : s ≫ U.ι ≫ f = V.ι) :
    f ⁻¹ᵁ V ≤ U ∧ IsIso (f ∣_ V) := by
  let W := f ⁻¹ᵁ V
  let r := f ∣_ V
  have hU : Dense (U : Set H) := U.isOpen.dense (Set.nonempty_coe_sort.mp ‹Nonempty U›)
  have h : r ≫ s ≫ U.ι = W.ι := by
    refine ext_of_fromSpecResidueField_eq _ _ f (W.ι ⁻¹' (U : Set H))
      (hU.preimage W.ι.isOpenEmbedding.isOpenMap) ?_ ?_
    · intro x hx
      let t := W.toScheme.fromSpecResidueField x
      have ht : Set.range (t ≫ W.ι) ⊆ Set.range U.ι := by
        rintro _ ⟨y, rfl⟩
        rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
        exact ⟨⟨_, hx⟩, rfl⟩
      let b := IsOpenImmersion.lift U.ι (t ≫ W.ι) ht
      have hb : b ≫ U.ι = t ≫ W.ι := IsOpenImmersion.lift_fac _ _ _
      have he : t ≫ r ≫ s = b := by
        apply ((tfae_universallyInjective (U.ι ≫ f)).out 0 1 rfl rfl).mp
          ‹UniversallyInjective (U.ι ≫ f)› (W.toScheme.residueField x)
        change (t ≫ r ≫ s) ≫ U.ι ≫ f = b ≫ U.ι ≫ f
        rw [← Category.assoc b, hb, Category.assoc, Category.assoc, hs,
          morphismRestrict_ι, Category.assoc]
      rw [← Category.assoc r, ← Category.assoc, he, hb]
    · rw [Category.assoc, Category.assoc, hs, morphismRestrict_ι]
  constructor
  · intro x hx
    let y : W.toScheme := ⟨x, hx⟩
    have hy : W.ι y ∈ U := by
      rw [← h, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      exact (s (r y)).property
    exact hy
  · have hc : 𝟙 V.toScheme ≫ V.ι = (s ≫ U.ι) ≫ f := by
      rw [Category.id_comp, Category.assoc, hs]
    let pb := isPullback_morphismRestrict f V
    refine ⟨pb.lift _ _ hc, ?_, pb.lift_fst _ _ _⟩
    rw [← cancel_mono W.ι, Category.assoc, pb.lift_snd, Category.id_comp]
    exact h

private lemma dominant_iff [AlgebraicGeometry.IsIntegral H] [AlgebraicGeometry.IsIntegral C]
    (p : C ⟶ Spec (.of ℂ)) (f : H ⟶ C) [LocallyOfFiniteType f] [IsSeparated f]
    (U : H.Opens) [Nonempty U] [UniversallyInjective (U.ι ≫ f)] :
    IsDominant f ↔ ∃ V : C.Opens, Dense (V : Set C) ∧ f ⁻¹ᵁ V ≤ U ∧ IsIso (f ∣_ V) := by
  constructor
  · intro hd
    have : IsDominant U.ι := Opens.isDominant_ι
      (U.isOpen.dense (Set.nonempty_coe_sort.mp ‹Nonempty U›))
    have : AlgebraicGeometry.IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
    obtain ⟨V, s, hV, hs⟩ := exists_section p (U.ι ≫ f)
    exact ⟨V, hV, iso_from_section f U V s hs⟩
  · rintro ⟨V, hV, -, hi⟩
    have : IsDominant V.ι := Opens.isDominant_ι hV
    have : IsDominant ((f ⁻¹ᵁ V).ι ≫ f) := by
      rw [← morphismRestrict_ι]
      infer_instance
    exact IsDominant.of_comp (f ⁻¹ᵁ V).ι f

-- 即使不能断定支配整个目标，仍能对概形论像应用判据。
private lemma birational_image [AlgebraicGeometry.IsIntegral H] (p : C ⟶ Spec (.of ℂ))
    (f : H ⟶ C) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (U : H.Opens) [Nonempty U] [UniversallyInjective (U.ι ≫ f)] :
    Scheme.BirationalOver f f.imageι := by
  have := image_integral f
  have : LocallyOfFiniteType (f.toImage ≫ f.imageι) := by simpa
  have : LocallyOfFiniteType f.toImage := locallyOfFiniteType_of_comp _ f.imageι
  have : IsSeparated (f.toImage ≫ f.imageι) := by simpa
  have : IsSeparated f.toImage := IsSeparated.of_comp _ f.imageι
  have : UniversallyInjective (U.ι ≫ f.toImage) := by
    refine ((tfae_universallyInjective _).out 0 1 rfl rfl).mpr ?_
    intro K _ a b e
    apply ((tfae_universallyInjective (U.ι ≫ f)).out 0 1 rfl rfl).mp
      ‹UniversallyInjective (U.ι ≫ f)› K
    simpa only [Category.assoc, Scheme.Hom.toImage_imageι] using
      congrArg (fun k ↦ k ≫ f.imageι) e
  obtain ⟨V, hV, -, hi⟩ := (dominant_iff (f.imageι ≫ p) f.toImage U).mp inferInstance
  have hW : Dense (f.toImage ⁻¹ᵁ V : Set H) := by
    apply (f.toImage ⁻¹ᵁ V).isOpen.dense
    obtain ⟨_, hy, x, rfl⟩ := Dense.inter_open_nonempty f.toImage.denseRange
      (V : Set f.image) V.isOpen hV.nonempty
    exact ⟨x, hy⟩
  refine ⟨⟨f.toImage ⁻¹ᵁ V, hW, V, hV, asIso (f.toImage ∣_ V)⟩, ?_⟩
  change (f.toImage ∣_ V) ≫ V.ι ≫ f.imageι = (f.toImage ⁻¹ᵁ V).ι ≫ f
  rw [← Category.assoc, morphismRestrict_ι, Category.assoc, Scheme.Hom.toImage_imageι]

end OMA.S_mo_194993

theorem OMA.solution : type_of% @OMA.S_mo_194993.main := by
  intro X H C _ _ p _ f _ _ _ U _ I Z h
  have hinj : Set.InjOn (U.ι ≫ f) (closedPoints U.toScheme) := by
    intro x hx y hy e
    obtain ⟨c, hc, hcx⟩ := h ⟨x, hx⟩
    obtain ⟨d, hd, hdy⟩ := h ⟨y, hy⟩
    have hcd : c = d := Subtype.ext (hc.symm.trans (e.trans hd))
    have hxy := cycle_injective (hcx.symm.trans ((congrArg Z hcd).trans hdy))
    exact congrArg Subtype.val (I.injective hxy)
  have hu := universal_of_closed p (U.ι ≫ f) hinj
  exact ⟨hu, birational_image p f U, dominant_iff p f U⟩
