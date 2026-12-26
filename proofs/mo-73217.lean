import OMAStatements.S_mo_73217
import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite

theorem OMA.solution : type_of% @OMA.S_mo_73217.main := by
  refine ⟨?_, ?_⟩
  · -- Part 1: Exact universal-property criterion on DerivedCategory.Plus
    intro A _ _ _ _ B _ _ _ _ C _ _ _ i _ _ _ Γ _ Ri e
    dsimp only
    let RF : DerivedCategory.Plus A ⥤ DerivedCategory.Plus C := Ri ⋙ Γ.rightDerivedFunctorPlus
    let α : (i ⋙ Γ).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⟶
        DerivedCategory.Plus.Qh ⋙ RF :=
      (Functor.isoWhiskerRight (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (i ⋙ Γ))).symm
        DerivedCategory.Plus.Qh).hom ≫
      Functor.whiskerLeft i.mapHomotopyCategoryPlus Γ.rightDerivedFunctorPlusUnit ≫
      (Functor.isoWhiskerRight e.symm Γ.rightDerivedFunctorPlus).hom
    have hiff : RF.IsRightDerivedFunctor α (HomotopyCategory.Plus.quasiIso A) ↔
        ∀ (I : HomotopyCategory.Plus (InjectiveObject A)),
          IsIso (α.app ((InjectiveObject.ι A).mapHomotopyCategoryPlus.obj I)) :=
      (HomotopyCategory.Plus.localizerMorphism_derives
        ((i ⋙ Γ).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh)).isRightDerivedFunctor_iff_isIso α
    have hstep : ∀ (I : HomotopyCategory.Plus (InjectiveObject A)),
        IsIso (α.app ((InjectiveObject.ι A).mapHomotopyCategoryPlus.obj I)) ↔
        IsIso (Γ.rightDerivedFunctorPlusUnit.app
          (i.mapHomotopyCategoryPlus.obj ((InjectiveObject.ι A).mapHomotopyCategoryPlus.obj I))) := by
      intro I
      dsimp only [α, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom]
      have : IsIso (((Functor.isoWhiskerRight
          (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (i ⋙ Γ))).symm
          DerivedCategory.Plus.Qh).hom).app ((InjectiveObject.ι A).mapHomotopyCategoryPlus.obj I)) :=
        inferInstance
      have : IsIso (((Functor.isoWhiskerRight e.symm Γ.rightDerivedFunctorPlus).hom).app
          ((InjectiveObject.ι A).mapHomotopyCategoryPlus.obj I)) :=
        inferInstance
      rw [isIso_comp_left_iff, isIso_comp_right_iff]
    constructor
    · rw [hiff]
      exact forall_congr' hstep
    · intro hpres
      rw [hiff]
      intro I
      rw [hstep]
      have : ∀ (n : ℤ), Injective
          ((i.mapHomotopyCategoryPlus.obj ((InjectiveObject.ι A).mapHomotopyCategoryPlus.obj I)).obj.as.X n) :=
        fun n => Functor.PreservesInjectiveObjects.injective_obj (F := i) (X := I.obj.as.X n |>.obj) inferInstance
      infer_instance
  · -- Part 2: Non-vanishing of H¹(Hom_ℤ(ZMod 2, I)) for every injective resolution I of ZMod 2
    dsimp only
    let M : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2)
    let E4 : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 4)
    let Γ : ModuleCat.{0} ℤ ⥤ AddCommGrpCat.{0} := preadditiveCoyoneda.obj (op M)
    let ι24 : M ⟶ E4 := ModuleCat.ofHom
      (AddMonoidHom.toIntLinearMap
        { toFun := fun x => (2 : ZMod 4) * (x.val : ZMod 4)
          map_zero' := by decide
          map_add' := fun x y => by fin_cases x <;> fin_cases y <;> decide })
    let π42 : E4 ⟶ M := ModuleCat.ofHom
      (AddMonoidHom.toIntLinearMap
        { toFun := fun x => (x.val : ZMod 2)
          map_zero' := by decide
          map_add' := fun x y => by fin_cases x <;> fin_cases y <;> decide })
    have hcomp : ι24 ≫ π42 = 0 := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      fin_cases x <;> decide
    have : Mono ι24 := (ModuleCat.mono_iff_injective ι24).2 fun x y h => by
      fin_cases x <;> fin_cases y
      · rfl
      · exfalso; exact absurd h (by decide)
      · exfalso; exact absurd h (by decide)
      · rfl
    have : Epi π42 := (ModuleCat.epi_iff_surjective π42).2 fun y => by
      fin_cases y
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    have hex24 : (ShortComplex.mk ι24 π42 hcomp).Exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      fin_cases x
      · exact ⟨0, rfl⟩
      · exfalso; exact (by decide : (1 : ZMod 2) ≠ 0) hx
      · exact ⟨1, rfl⟩
      · exfalso; exact (by decide : (1 : ZMod 2) ≠ 0) hx
    have hnot_split : ¬ ∃ r : E4 ⟶ M, ι24 ≫ r = 𝟙 M := by
      rintro ⟨r, hr⟩
      have h1 : r.hom (ι24.hom (1 : ZMod 2)) = (1 : ZMod 2) :=
        congrArg (fun k => k.hom (1 : ZMod 2)) hr
      have hι1 : ι24.hom (1 : ZMod 2) = (2 : ZMod 4) := by decide
      rw [hι1] at h1
      have h2 : r.hom (2 : ZMod 4) = r.hom (1 : ZMod 4) + r.hom (1 : ZMod 4) := by
        rw [← r.hom.map_add]; rfl
      rw [h2] at h1
      have hzero : r.hom (1 : ZMod 4) + r.hom (1 : ZMod 4) = (0 : ZMod 2) := by
        have hv : ∀ v : ZMod 2, v + v = 0 := by decide
        exact hv _
      rw [hzero] at h1
      exact absurd h1 (by decide)
    intro I hzero
    -- Exactness of 0 -> M -> I^0 -> I^1
    let ι0 : M ⟶ I.cocomplex.X 0 := I.ι.f 0
    have : Mono ι0 := (inferInstance : Mono (I.ι.f 0))
    have hι0_d : ι0 ≫ I.cocomplex.d 0 1 = 0 := I.ι_f_zero_comp_complex_d
    have hS0 : (ShortComplex.mk ι0 (I.cocomplex.d 0 1) hι0_d).Exact := I.exact₀
    -- Extend ι₀ : M ⟶ I^0 along ι24 : M ↪ E4 using injectivity of I^0
    have : Injective (I.cocomplex.X 0) := I.injective 0
    let h : E4 ⟶ I.cocomplex.X 0 := Injective.factorThru ι0 ι24
    have hh : ι24 ≫ h = ι0 := Injective.comp_factorThru ι0 ι24
    -- h ≫ d⁰ vanishes on ker π42 = im ι24, so factors through π42 to give a 1-cocycle c : M ⟶ I^1
    have hd0_ker : ι24 ≫ (h ≫ I.cocomplex.d 0 1) = 0 := by
      rw [← Category.assoc, hh, hι0_d]
    let c : M ⟶ I.cocomplex.X 1 :=
      hex24.gIsCokernel.desc (CokernelCofork.ofπ (h ≫ I.cocomplex.d 0 1) hd0_ker)
    have hc_fac : π42 ≫ c = h ≫ I.cocomplex.d 0 1 :=
      hex24.gIsCokernel.fac (CokernelCofork.ofπ (h ≫ I.cocomplex.d 0 1) hd0_ker) .one
    have hc_cocycle : c ≫ I.cocomplex.d 1 2 = 0 := by
      rw [← cancel_epi π42, ← Category.assoc, hc_fac, Category.assoc,
        I.cocomplex.d_comp_d, comp_zero, comp_zero]
    -- Vanishing H¹(Γ(I)) gives a 1-coboundary b : M ⟶ I^0 with b ≫ d⁰ = c
    let KΓ := (Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
    have hex1 : (KΓ.sc' 0 1 2).Exact := by
      rw [← KΓ.exactAt_iff' 0 1 2 (by simp) (by simp)]
      exact (HomologicalComplex.exactAt_iff_isZero_homology KΓ 1).mpr hzero
    rw [ShortComplex.ab_exact_iff] at hex1
    obtain ⟨b, hb⟩ := hex1 c hc_cocycle
    let b' : M ⟶ I.cocomplex.X 0 := b
    have hb_eq : b' ≫ I.cocomplex.d 0 1 = c := hb
    -- Then k := h - π42 ≫ b' maps into ker d⁰ = im ι₀, giving a retraction r : E4 ⟶ M of ι24!
    let k : E4 ⟶ I.cocomplex.X 0 := h - π42 ≫ b'
    have hk_ker : k ≫ I.cocomplex.d 0 1 = 0 := by
      dsimp only [k]
      rw [Preadditive.sub_comp, Category.assoc, hb_eq, hc_fac, sub_self]
    have hk_ι : ι24 ≫ k = ι0 := by
      dsimp only [k]
      rw [Preadditive.comp_sub, hh, ← Category.assoc, hcomp, zero_comp, sub_zero]
    let r : E4 ⟶ M := hS0.fIsKernel.lift (KernelFork.ofι k hk_ker)
    have hr_fac : r ≫ ι0 = k :=
      hS0.fIsKernel.fac (KernelFork.ofι k hk_ker) .zero
    have hr_split : ι24 ≫ r = 𝟙 M := by
      rw [← cancel_mono ι0, Category.assoc, hr_fac, hk_ι, Category.id_comp]
    exact hnot_split ⟨r, hr_split⟩
