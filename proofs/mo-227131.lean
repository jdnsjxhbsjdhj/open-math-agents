import OMAStatements.S_mo_227131
import Mathlib

open CategoryTheory TensorProduct

namespace OMA_Helpers
open DerivedCategory

theorem free_hE (R S M : Type) [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] : IsBaseChange S (LinearMap.baseChangeHom R S M M) := by
  have h := IsBaseChange.linearMapLeftRight (TensorProduct.isBaseChange R M S) (TensorProduct.isBaseChange R M S)
  convert! h using 1
  ext f x
  have := IsBaseChange.linearMapLeftRightHom_comp_apply (TensorProduct.isBaseChange R M S) (TensorProduct.mk R S M 1) f x
  simp at this ⊢
  exact this.symm

noncomputable def opE (R S B : Type) [CommRing R] [CommRing S] [Algebra R S] [Ring B] [Algebra R B] :
    S ⊗[R] Bᵐᵒᵖ ≃ₗ[S] (S ⊗[R] B)ᵐᵒᵖ :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S) (MulOpposite.opLinearEquiv R).symm).trans
    (MulOpposite.opLinearEquiv S)

theorem bij_iff (R S B : Type) [CommRing R] [CommRing S] [Algebra R S] [Ring B] [Algebra R B]
    (hE : IsBaseChange S (LinearMap.baseChangeHom R S B B)) :
    Function.Bijective (AlgHom.mulLeftRight S (S ⊗[R] B)) ↔
      Function.Bijective ((AlgHom.mulLeftRight R B).toLinearMap.baseChange S) := by
  let e := (TensorProduct.AlgebraTensorModule.distribBaseChange R S B Bᵐᵒᵖ).trans
    (TensorProduct.congr (LinearEquiv.refl S (S ⊗[R] B)) (opE R S B))
  have key : (AlgHom.mulLeftRight S (S ⊗[R] B)).toLinearMap ∘ₗ e.toLinearMap =
      hE.equiv.toLinearMap ∘ₗ ((AlgHom.mulLeftRight R B).toLinearMap.baseChange S) := by
    ext a b x
    simp [e, opE, IsBaseChange.equiv_tmul]
  have key' : (AlgHom.mulLeftRight S (S ⊗[R] B)) ∘ e =
      hE.equiv ∘ ((AlgHom.mulLeftRight R B).toLinearMap.baseChange S) := by
    funext x
    exact congrArg (fun f => f x) key
  rw [← Function.Bijective.of_comp_iff _ e.bijective, key', Function.Bijective.of_comp_iff' hE.equiv.bijective]

theorem det_lemma (R M N : Type) [CommRing R] [Nontrivial R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Free R M] [Module.Finite R M] [Module.Free R N] [Module.Finite R N]
    (h : Module.finrank R M = Module.finrank R N) (f : M →ₗ[R] N) :
    ∃ d : R, (IsUnit d → Function.Bijective f) ∧ ∀ (K : Type) [CommRing K] [Algebra R K],
      Function.Bijective (f.baseChange K) → IsUnit (algebraMap R K d) := by
  let e : N ≃ₗ[R] M := LinearEquiv.ofFinrankEq _ _ h.symm
  refine ⟨LinearMap.det (e.toLinearMap ∘ₗ f), fun hu => ?_, fun K _ _ hK => ?_⟩
  · rw [← LinearMap.isUnit_iff_isUnit_det, Module.End.isUnit_iff] at hu
    have : Function.Bijective (e ∘ f) := hu
    rwa [Function.Bijective.of_comp_iff' e.bijective] at this
  · rw [← LinearMap.det_baseChange, ← LinearMap.isUnit_iff_isUnit_det, Module.End.isUnit_iff, LinearMap.baseChange_comp]
    exact (e.baseChange R K).bijective.comp hK

theorem local_lemma (R B : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [Ring B] [Algebra R B]
    [Module.Free R B] [Module.Finite R B]
    (H : ∀ (Q : Ideal R) [Q.IsPrime], Q.height ≤ 1 → IsAzumaya Q.ResidueField (Q.ResidueField ⊗[R] B)) :
    IsAzumaya R B := by
  have hnt : Nontrivial B := by
    by_contra hB
    rw [not_nontrivial_iff_subsingleton] at hB
    obtain ⟨Q, hQ⟩ := (Ideal.nonempty_minimalPrimes (I := Ideal.span {(0 : R)}) (by simp))
    have := hQ.1.1
    have := H Q (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ Q hQ)
    have h1 := FaithfulSMul.eq_of_smul_eq_smul (M := Q.ResidueField) (α := Q.ResidueField ⊗[R] B) (m₁ := 0) (m₂ := 1)
      (fun a => Subsingleton.elim _ _)
    exact zero_ne_one h1
  have hr : Module.finrank R (B ⊗[R] Bᵐᵒᵖ) = Module.finrank R (Module.End R B) := by
    rw [Module.finrank_tensorProduct, Module.finrank_linearMap, ← (MulOpposite.opLinearEquiv R (M := B)).finrank_eq]
  obtain ⟨d, h1, h2⟩ := det_lemma R _ _ hr (AlgHom.mulLeftRight R B).toLinearMap
  refine { bij := h1 ?_ }
  by_contra hd
  obtain ⟨Q, hQ⟩ := Ideal.nonempty_minimalPrimes (I := Ideal.span {d}) (by rwa [Ne, Ideal.span_singleton_eq_top])
  have := hQ.1.1
  have hz := H Q (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ Q hQ)
  have h3 := h2 Q.ResidueField ((bij_iff R _ B (free_hE _ _ _)).1 hz.bij)
  have : algebraMap R Q.ResidueField d = 0 := by
    rw [Ideal.algebraMap_residueField_eq_zero]
    exact hQ.1.2 (Ideal.mem_span_singleton_self d)
  rw [this] at h3
  exact not_isUnit_zero h3

theorem bc (R K B : Type) [CommRing R] [IsLocalRing R] [Field K] [Algebra R K] [Ring B] [Algebra R B]
    [IsAzumaya R B] : IsAzumaya K (K ⊗[R] B) := by
  have : Module.Free R B := Module.free_of_flat_of_isLocalRing
  have hnt : Nontrivial B := by
    by_contra hB
    rw [not_nontrivial_iff_subsingleton] at hB
    exact zero_ne_one (FaithfulSMul.eq_of_smul_eq_smul (M := R) (α := B) (m₁ := 0) (m₂ := 1)
      (fun a => Subsingleton.elim _ _))
  have : Nontrivial (K ⊗[R] B) := by
    apply Module.nontrivial_of_finrank_pos (R := K)
    rw [Module.finrank_baseChange]
    exact Module.finrank_pos_iff_of_free R B |>.2 hnt
  refine { bij := (bij_iff R _ B (free_hE _ _ _)).2 ?_ }
  exact (LinearEquiv.baseChange R K _ _ (LinearEquiv.ofBijective (AlgHom.mulLeftRight R B).toLinearMap IsAzumaya.bij)).bijective

noncomputable def cbc (R S K B : Type) [CommRing R] [CommRing S] [CommRing K] [Ring B] [Algebra R S] [Algebra S K] [Algebra R K]
    [IsScalarTower R S K] [Algebra R B] : K ⊗[R] B ≃ₐ[K] K ⊗[S] (S ⊗[R] B) :=
  Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R S K K B).symm
    (by intros; simp) (by simp [Algebra.TensorProduct.one_def])

theorem part1 (R B : Type) [CommRing R] [IsNoetherianRing R] [Ring B] [Algebra R B] [Module.Finite R B] [Module.Projective R B]
      (H : ∀ p : PrimeSpectrum R, p.asIdeal.height ≤ 1 → OMA.S_mo_227131.AzumayaAt R B p) : IsAzumaya R B := by
  have hm : ∀ (m : Ideal R) [m.IsMaximal], IsAzumaya (Localization.AtPrime m) (Localization.AtPrime m ⊗[R] B) := by
    intro m _
    have : IsNoetherianRing (Localization.AtPrime m) := IsLocalization.isNoetherianRing m.primeCompl _ inferInstance
    have : Module.Free (Localization.AtPrime m) (Localization.AtPrime m ⊗[R] B) := Module.free_of_flat_of_isLocalRing
    apply local_lemma
    intro Q _ hQ
    let p : PrimeSpectrum R := ⟨Q.under R, inferInstance⟩
    have hp : p.asIdeal.height ≤ 1 := by
      change (Q.under R).height ≤ 1
      rwa [IsLocalization.height_under m.primeCompl]
    have h1 : IsAzumaya (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal ⊗[R] B) := H p hp
    let g : Localization.AtPrime p.asIdeal →+* Q.ResidueField :=
      IsLocalization.lift (M := p.asIdeal.primeCompl) (g := algebraMap R Q.ResidueField) (by
        intro y
        rw [isUnit_iff_ne_zero, IsScalarTower.algebraMap_apply R (Localization.AtPrime m), Ne,
          Ideal.algebraMap_residueField_eq_zero]
        exact y.2)
    letI : Algebra (Localization.AtPrime p.asIdeal) Q.ResidueField := g.toAlgebra
    haveI : IsScalarTower R (Localization.AtPrime p.asIdeal) Q.ResidueField :=
      IsScalarTower.of_algebraMap_eq (fun x => (IsLocalization.lift_eq _ x).symm)
    have h2 := bc (Localization.AtPrime p.asIdeal) Q.ResidueField (Localization.AtPrime p.asIdeal ⊗[R] B)
    exact IsAzumaya.of_AlgEquiv _ _ _
      ((cbc R (Localization.AtPrime p.asIdeal) Q.ResidueField B).symm.trans
      (cbc R (Localization.AtPrime m) Q.ResidueField B))
  have hf : FaithfulSMul R B := by
    constructor
    intro r s h
    refine Module.eq_of_localization_maximal (R := R) (M := R) (fun P _ => Localization.AtPrime P) (fun P _ => Algebra.linearMap R (Localization.AtPrime P)) _ _ ?_
    intro P _
    haveI := (hm P).toFaithfulSMul
    refine FaithfulSMul.eq_of_smul_eq_smul (M := Localization.AtPrime P) (α := Localization.AtPrime P ⊗[R] B) ?_
    intro a
    simp only [Algebra.linearMap_apply, algebraMap_smul]
    induction a with
    | zero => simp
    | add x y hx hy => simp only [smul_add, hx, hy]
    | tmul x y => rw [← TensorProduct.tmul_smul, ← TensorProduct.tmul_smul, h]
  refine { bij := ?_ }
  refine bijective_of_isLocalized_maximal (fun P _ => Localization.AtPrime P ⊗[R] (B ⊗[R] Bᵐᵒᵖ)) (fun P _ => TensorProduct.mk R (Localization.AtPrime P) _ 1)
    (fun P _ => Localization.AtPrime P ⊗[R] (Module.End R B)) (fun P _ => TensorProduct.mk R (Localization.AtPrime P) _ 1)
    (AlgHom.mulLeftRight R B).toLinearMap ?_
  intro P _
  have e : IsLocalizedModule.map P.primeCompl (TensorProduct.mk R (Localization.AtPrime P) (B ⊗[R] Bᵐᵒᵖ) 1)
      (TensorProduct.mk R (Localization.AtPrime P) (Module.End R B) 1) (AlgHom.mulLeftRight R B).toLinearMap =
      ((AlgHom.mulLeftRight R B).toLinearMap.baseChange (Localization.AtPrime P)).restrictScalars R := by
    apply IsLocalizedModule.linearMap_ext P.primeCompl (TensorProduct.mk R (Localization.AtPrime P) (B ⊗[R] Bᵐᵒᵖ) 1)
      (TensorProduct.mk R (Localization.AtPrime P) (Module.End R B) 1)
    rw [IsLocalizedModule.map_comp]
    rfl
  rw [e]
  have := Module.finitePresentation_of_finite R B
  exact (bij_iff R _ B (Module.FinitePresentation.isBaseChange_map R B B _)).1 (hm P).bij

theorem idem (S A : Type) [CommRing S] [IsDomain S] [Ring A] [Algebra S A] [IsAzumaya S A] (e : A)
    (hc : ∀ x, e * x = x * e) (he : e * e = e) : e = 0 ∨ e = 1 := by
  have h1 : e ⊗ₜ[S] (MulOpposite.op (1 - e)) = 0 := by
    apply (IsAzumaya.bij (R := S) (A := A)).1
    ext x
    simp [hc, mul_assoc, mul_sub, he]
  by_cases h0 : e = 0
  · exact Or.inl h0
  right
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual S A, f e ≠ 0 := by
    by_contra! h
    exact h0 ((Module.forall_dual_apply_eq_zero_iff S e).1 h)
  have h2 := congrArg (fun t => (TensorProduct.lid S Aᵐᵒᵖ) (LinearMap.rTensor Aᵐᵒᵖ f t)) h1
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_zero] at h2
  obtain ⟨g, hg⟩ | h3 := em (∃ g : Module.Dual S A, g (1 - e) ≠ 0)
  · exfalso
    have h4 : f e • (1 - e) = 0 := MulOpposite.op_injective h2
    have h5 := congrArg g h4
    simp only [map_smul, map_zero, smul_eq_mul, mul_eq_zero] at h5
    tauto
  · push Not at h3
    exact (sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff S _).1 h3)).symm

theorem detectK (A : Type) [Ring A] [HasDerivedCategory.{1} (ModuleCat.{0} A)]
    (K : CochainComplex (ModuleCat.{0} A) ℤ) (i : ℤ)
    (h : ∀ (f : Q.obj ((CochainComplex.singleFunctor (ModuleCat.{0} A) i).obj (ModuleCat.of A A)) ⟶ Q.obj K), f = 0) :
    Limits.IsZero (K.homology i) := by
  have key : ∀ γ : ModuleCat.of A A ⟶ K.homology i, γ = 0 := by
    intro γ
    let w : ModuleCat.of A A ⟶ K.cycles i := Projective.factorThru γ (K.homologyπ i)
    have hw : w ≫ K.homologyπ i = γ := Projective.factorThru_comp _ _
    let g : (HomologicalComplex.single (ModuleCat.{0} A) (ComplexShape.up ℤ) i).obj (ModuleCat.of A A) ⟶ K :=
      HomologicalComplex.mkHomFromSingle (w ≫ K.iCycles i) (by intro k _; simp)
    have h1 : Q.map g = 0 := h (Q.map g)
    have h2 : HomologicalComplex.homologyMap g i = 0 := by
      have := NatIso.naturality_1 (homologyFunctorFactors (ModuleCat.{0} A) i) g
      dsimp only [Functor.comp_map] at this
      rw [h1, Functor.map_zero] at this
      refine this.symm.trans ?_
      erw [Limits.zero_comp, Limits.comp_zero]
      rfl
    have h3 : (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) i (ModuleCat.of A A)).inv ≫
        HomologicalComplex.cyclesMap g i = w := by
      rw [← cancel_mono (K.iCycles i)]
      simp [g]
    rw [← hw, ← h3, Category.assoc, ← HomologicalComplex.homologyπ_naturality, h2]
    simp
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun x y => ?_⟩
  have h0 : ∀ x : K.homology i, x = 0 := by
    intro x
    have : LinearMap.toSpanSingleton A (K.homology i) x 1 = 0 := congrArg (fun f => f.hom (1 : A)) (key (ModuleCat.ofHom (LinearMap.toSpanSingleton A _ x)))
    rwa [LinearMap.toSpanSingleton_apply, one_smul] at this
  rw [h0 x, h0 y]

theorem detect (A : Type) [Ring A] [HasDerivedCategory.{1} (ModuleCat.{0} A)]
    (Y : DerivedCategory (ModuleCat.{0} A))
    (h : ∀ (i : ℤ) (f : (singleFunctor (ModuleCat.{0} A) i).obj (ModuleCat.of A A) ⟶ Y), f = 0) :
    Limits.IsZero Y := by
  have h1 : ∀ i, Limits.IsZero ((homologyFunctor (ModuleCat.{0} A) i).obj Y) := by
    intro i
    have h2 := detectK A (Q.objPreimage Y) i (fun f => by
      rw [← cancel_mono (Q.objObjPreimageIso Y).hom, Limits.zero_comp]
      exact h i (f ≫ (Q.objObjPreimageIso Y).hom))
    exact h2.of_iso (((homologyFunctor _ i).mapIso (Q.objObjPreimageIso Y)).symm ≪≫ (homologyFunctorFactors _ i).app _)
  have : IsIso (0 : Y ⟶ Y) := by
    rw [isIso_iff]
    intro n
    exact ⟨0, (h1 n).eq_of_src _ _, (h1 n).eq_of_src _ _⟩
  exact Limits.IsZero.of_epi_eq_zero (0 : Y ⟶ Y) rfl

noncomputable def sg (B : Type) [Ring B] [HasDerivedCategory.{1} (ModuleCat.{0} B)] (M : ModuleCat.{0} B) :
    OMA.S_mo_227131.Db B :=
  ⟨(singleFunctor (ModuleCat.{0} B) 0).obj M, ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩⟩

noncomputable def sgm (B : Type) [Ring B] [HasDerivedCategory.{1} (ModuleCat.{0} B)] {M N : ModuleCat.{0} B} (f : M ⟶ N) :
    sg B M ⟶ sg B N := ObjectProperty.homMk ((singleFunctor (ModuleCat.{0} B) 0).map f)

theorem detectDb (A : Type) [Ring A] [HasDerivedCategory.{1} (ModuleCat.{0} A)]
    (Y : OMA.S_mo_227131.Db A) (h : ∀ (i : ℤ) (f : sg A (ModuleCat.of A A) ⟶ Y⟦i⟧), f = 0) : 𝟙 Y = 0 := by
  have : Limits.IsZero Y.obj := by
    apply detect
    intro i f
    apply (shiftFunctor (DerivedCategory (ModuleCat.{0} A)) i).map_injective
    rw [Functor.map_zero]
    let e := ((singleFunctors (ModuleCat.{0} A)).shiftIso i 0 i (by simp)).app (ModuleCat.of A A)
    let j := ((Bounded.ι (C := ModuleCat.{0} A)).commShiftIso i).app Y
    have h1 : (e.inv ≫ (shiftFunctor (DerivedCategory (ModuleCat.{0} A)) i).map f) ≫ j.inv = 0 :=
      congrArg (fun f => f.hom) (h i (ObjectProperty.homMk ((e.inv ≫ (shiftFunctor (DerivedCategory (ModuleCat.{0} A)) i).map f) ≫ j.inv)))
    rw [← cancel_epi e.inv, Limits.comp_zero, ← cancel_mono j.inv, Limits.zero_comp]
    exact h1
  apply ObjectProperty.hom_ext
  exact this.eq_of_src _ _

theorem iso_smul {C : Type*} [Category C] [Preadditive C] {B : Type*} [Ring B] [Linear B C] (b : B) {X Y : C}
    (j : Y ≅ X) (h : b • 𝟙 X = 𝟙 X) : b • 𝟙 Y = 𝟙 Y := by
  have h2 : j.hom ≫ (b • 𝟙 X) ≫ j.inv = j.hom ≫ (𝟙 X) ≫ j.inv := by rw [h]
  simpa using h2

theorem shift_smul (B : Type) [CommRing B] [HasDerivedCategory.{1} (ModuleCat.{0} B)] (b : B) (X : OMA.S_mo_227131.Db B)
   (h : b • 𝟙 X = 𝟙 X) (i : ℤ) : b • 𝟙 (X⟦i⟧) = 𝟙 (X⟦i⟧) := by
  have h0 : b • 𝟙 X.obj = 𝟙 X.obj := congrArg (fun f => f.hom) h
  have h1 : b • 𝟙 (X.obj⟦i⟧) = 𝟙 (X.obj⟦i⟧) := by
    rw [← CategoryTheory.Functor.map_id, ← CategoryTheory.Functor.map_smul, h0]
  apply ObjectProperty.hom_ext
  exact iso_smul b (((Bounded.ι (C := ModuleCat.{0} B)).commShiftIso i).app X) h1

theorem nohom (B A : Type) [CommRing B] [Ring A]
        [HasDerivedCategory.{1} (ModuleCat.{0} B)] [HasDerivedCategory.{1} (ModuleCat.{0} A)]
        (F : OMA.S_mo_227131.Db B ⥤ OMA.S_mo_227131.Db A) [F.CommShift ℤ] [F.IsEquivalence]
        (P : OMA.S_mo_227131.Db B) (φ : F.obj P ≅ sg A (ModuleCat.of A A))
        (b : B) (hb : b * b = b) (h : b • 𝟙 P = 0) : b = 0 := by
  have : F.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_isLeftAdjoint F
  let M : ModuleCat.{0} B := ModuleCat.of B (Ideal.span {b})
  have hM : b • 𝟙 M = 𝟙 M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨x, hx⟩ := x
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    refine Subtype.ext (?_ : b * (c * b) = c * b)
    rw [mul_left_comm, hb]
  let X := sg B M
  have hX : b • 𝟙 X = 𝟙 X := by
    apply ObjectProperty.hom_ext
    change b • 𝟙 ((singleFunctor (ModuleCat.{0} B) 0).obj M) = 𝟙 ((singleFunctor (ModuleCat.{0} B) 0).obj M)
    rw [← CategoryTheory.Functor.map_id, ← CategoryTheory.Functor.map_smul, hM]
  have h1 : 𝟙 (F.obj X) = 0 := by
    apply detectDb
    intro i f
    obtain ⟨g, hg⟩ := F.map_surjective (φ.hom ≫ f ≫ (F.commShiftIso i).inv.app X)
    have hg0 : g = 0 := by
      rw [← Category.comp_id g, ← shift_smul B b X hX i, Linear.comp_smul, Category.comp_id, ← Category.id_comp g,
        ← Linear.smul_comp, h, Limits.zero_comp]
    rw [hg0, F.map_zero] at hg
    rw [← cancel_epi φ.hom, ← cancel_mono ((F.commShiftIso i).inv.app X), Category.assoc, ← hg]
    simp
  have h2 : 𝟙 X = 0 := by
    apply F.map_injective
    rw [F.map_id, h1, F.map_zero]
  have h3 : 𝟙 M = 0 := by
    apply (singleFunctor (ModuleCat.{0} B) 0).map_injective
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
    exact congrArg (fun f => f.hom) h2
  have h4 := congrArg (fun f => f.hom ⟨b, Ideal.mem_span_singleton_self b⟩) h3
  exact congrArg Subtype.val h4

theorem core (B S A : Type) [CommRing B] [CommRing S] [IsDomain S] [Ring A] [Algebra S A] [IsAzumaya S A]
        [HasDerivedCategory.{1} (ModuleCat.{0} B)] [HasDerivedCategory.{1} (ModuleCat.{0} A)]
        (F : OMA.S_mo_227131.Db B ⥤ OMA.S_mo_227131.Db A) [F.CommShift ℤ]
        (b : B) (hb : b * b = b) (h0 : b ≠ 0) (h1 : b ≠ 1) : ¬ F.IsEquivalence := by
  intro hF
  have : F.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_isLeftAdjoint F
  let P := F.objPreimage (sg A (ModuleCat.of A A))
  let φ : F.obj P ≅ sg A (ModuleCat.of A A) := F.objObjPreimageIso _
  let v := φ.inv ≫ F.map (b • 𝟙 P) ≫ φ.hom
  have hv2 : v ≫ v = v := by
    simp only [v, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← F.map_comp_assoc, Linear.smul_comp, Category.id_comp, smul_smul, hb]
  have hvc : ∀ w, v ≫ w = w ≫ v := by
    intro w
    obtain ⟨g, hg⟩ := F.map_surjective (φ.hom ≫ w ≫ φ.inv)
    have hw : w = φ.inv ≫ F.map g ≫ φ.hom := by rw [hg]; simp
    rw [hw]
    simp only [v, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← F.map_comp_assoc, ← F.map_comp_assoc, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id]
  obtain ⟨t, ht⟩ := (singleFunctor (ModuleCat.{0} A) 0).map_surjective v.hom
  have ht2 : t ≫ t = t := by
    apply (singleFunctor (ModuleCat.{0} A) 0).map_injective
    rw [CategoryTheory.Functor.map_comp, ht]
    exact congrArg (fun f => f.hom) hv2
  have htc : ∀ w, t ≫ w = w ≫ t := by
    intro w
    apply (singleFunctor (ModuleCat.{0} A) 0).map_injective
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, ht]
    exact congrArg (fun f => f.hom) (hvc (sgm A w))
  let T : A →ₗ[A] A := t.hom
  have hT : ∀ x, T x = x * T 1 := fun x => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have hT2 : T 1 * T 1 = T 1 := by
    rw [← hT]
    exact congrArg (fun f => f.hom (1 : A)) ht2
  have hTc : ∀ a, T 1 * a = a * T 1 := by
    intro a
    rw [← hT a]
    have h : LinearMap.toSpanSingleton A A a (T 1) = T (LinearMap.toSpanSingleton A A a 1) :=
      congrArg (fun f => f.hom (1 : A)) (htc (ModuleCat.ofHom (LinearMap.toSpanSingleton A A a)))
    simpa using h
  have hFv : F.map (b • 𝟙 P) = φ.hom ≫ v ≫ φ.inv := by simp [v]
  rcases idem S A (T 1) hTc hT2 with h | h
  · have t0 : t = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (hT x).trans (by rw [h, mul_zero]; rfl)
    have v0 : v = 0 := by
      apply ObjectProperty.hom_ext
      rw [← ht, t0, CategoryTheory.Functor.map_zero]; rfl
    refine h0 (nohom B A F P φ b hb (F.map_injective ?_))
    rw [hFv, v0, F.map_zero]; simp
  · have t0 : t = 𝟙 _ := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (hT x).trans (by rw [h, mul_one]; rfl)
    have v0 : v = 𝟙 _ := by
      apply ObjectProperty.hom_ext
      rw [← ht, t0, CategoryTheory.Functor.map_id]; rfl
    have h3 : b • 𝟙 P = 𝟙 P := by
      apply F.map_injective
      rw [hFv, v0, F.map_id]; simp
    refine h1 (sub_eq_zero.1 (nohom B A F P φ (1 - b) (by linear_combination hb) ?_)).symm
    rw [sub_smul, one_smul, h3, sub_self]

theorem azAt (R : Type) [CommRing R] (I : Ideal R) [I.IsMaximal] (p : PrimeSpectrum R) (hp : p.asIdeal ≠ I) :
    OMA.S_mo_227131.AzumayaAt R (R × (R ⧸ I)) p := by
  obtain ⟨x, hxI, hxp⟩ : ∃ x ∈ I, x ∉ p.asIdeal := by
    by_contra! h
    exact hp (Ideal.IsMaximal.eq_of_le ‹_› p.2.ne_top h).symm
  let L := Localization.AtPrime p.asIdeal
  obtain ⟨u, hu⟩ := (IsLocalization.map_units L (⟨x, hxp⟩ : p.asIdeal.primeCompl)).exists_right_inv
  have hz : ∀ y : R ⧸ I, (1 : L) ⊗ₜ[R] ((0, y) : R × (R ⧸ I)) = 0 := by
    intro y
    have h1 : x • y = 0 := by
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.2 hxI, zero_mul]
    have h2 : x • ((0, y) : R × (R ⧸ I)) = 0 := by
      rw [Prod.smul_mk, h1, smul_zero]; rfl
    rw [← hu, ← Algebra.smul_def, TensorProduct.smul_tmul]
    exact (congrArg (fun z => u ⊗ₜ[R] z) h2).trans (TensorProduct.tmul_zero _ _)
  let ψ : L ⊗[R] (R × (R ⧸ I)) →ₐ[L] L := Algebra.TensorProduct.lift (AlgHom.id L L)
    ((Algebra.ofId R L).comp (AlgHom.fst R R (R ⧸ I))) (fun _ _ => Commute.all _ _)
  let E : L ≃ₐ[L] L ⊗[R] (R × (R ⧸ I)) := AlgEquiv.ofAlgHom (Algebra.ofId _ _) ψ (by
    apply AlgHom.toLinearMap_injective
    apply TensorProduct.AlgebraTensorModule.curry_injective
    apply LinearMap.ext_ring
    apply LinearMap.ext
    rintro ⟨r, y⟩
    change algebraMap L (L ⊗[R] (R × (R ⧸ I))) (ψ (1 ⊗ₜ (r, y))) = 1 ⊗ₜ (r, y)
    have h2 : ψ (1 ⊗ₜ (r, y)) = algebraMap R L r := by simp [ψ, Algebra.ofId_apply]
    have h3 : ((r, y) : R × (R ⧸ I)) = r • 1 + (0, y - r • 1) := by ext <;> simp
    rw [h2, h3, TensorProduct.tmul_add, hz, add_zero, TensorProduct.tmul_smul, Algebra.TensorProduct.algebraMap_apply,
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']
    simp [Algebra.algebraMap_eq_smul_one]) (by ext)
  exact IsAzumaya.of_AlgEquiv _ _ _ E

theorem part2 : ∃ (B : Type) (_ : Ring B) (_ : Algebra OMA.S_mo_227131.Plane B), Module.Finite OMA.S_mo_227131.Plane B ∧
      (∀ p : PrimeSpectrum OMA.S_mo_227131.Plane, p.asIdeal ≠ OMA.S_mo_227131.origin → OMA.S_mo_227131.AzumayaAt OMA.S_mo_227131.Plane B p) ∧
      ∀ (S A : Type) [CommRing S] [IsDomain S] [Ring A] [Algebra S A] [IsAzumaya S A]
        [HasDerivedCategory.{1} (ModuleCat.{0} B)] [HasDerivedCategory.{1} (ModuleCat.{0} A)]
        (F : OMA.S_mo_227131.Db B ⥤ OMA.S_mo_227131.Db A) [F.CommShift ℤ], ¬ F.IsEquivalence := by
  have : OMA.S_mo_227131.origin.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨MvPolynomial.C c, by simp⟩)
  refine ⟨OMA.S_mo_227131.Plane × (OMA.S_mo_227131.Plane ⧸ OMA.S_mo_227131.origin), inferInstance, inferInstance, inferInstance,
    fun p hp => azAt _ _ p hp, ?_⟩
  intro S A _ _ _ _ _ _ _ F _
  have : Nontrivial (OMA.S_mo_227131.Plane ⧸ OMA.S_mo_227131.origin) := Ideal.Quotient.nontrivial_iff.2 this.ne_top
  refine core _ S A F (1, 0) (by ext <;> simp) (fun h => ?_) (fun h => ?_)
  · exact one_ne_zero (congrArg Prod.fst h)
  · exact zero_ne_one (congrArg Prod.snd h)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_227131.main := by
  refine ⟨?_, OMA_Helpers.part2⟩
  intro R B _ _ _ _ _ _ Z hZ H
  refine OMA_Helpers.part1 R B (fun p hp => H p (fun hpZ => ?_))
  exact absurd ((hZ p hpZ).trans hp) (by norm_num)
