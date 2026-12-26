import OMAStatements.S_mo_222290
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sheaves.Skyscraper
import Mathlib.Topology.Sheaves.Stalks

namespace Mo222290

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical
open OMA.S_mo_222290

noncomputable section

def homologyZeroMapDerivedIso {C₁ C₂ : Type 1} [Category.{0} C₁] [Category.{0} C₂]
    [Abelian C₁] [Abelian C₂] [HasDerivedCategory.{1} C₁] [HasDerivedCategory.{1} C₂]
    (G : C₁ ⥤ C₂) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (Z : DerivedCategory C₁) :
    (DerivedCategory.homologyFunctor C₂ 0).obj (G.mapDerivedCategory.obj Z) ≅
      G.obj ((DerivedCategory.homologyFunctor C₁ 0).obj Z) :=
  let K := DerivedCategory.Q.objPreimage Z
  let e : DerivedCategory.Q.obj K ≅ Z := DerivedCategory.Q.objObjPreimageIso Z
  let GK := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let eFac : G.mapDerivedCategory.obj (DerivedCategory.Q.obj K) ≅ DerivedCategory.Q.obj GK :=
    { hom := G.mapDerivedCategoryFactors.hom.app K
      inv := G.mapDerivedCategoryFactors.inv.app K
      hom_inv_id := G.mapDerivedCategoryFactors.hom_inv_id_app K
      inv_hom_id := G.mapDerivedCategoryFactors.inv_hom_id_app K }
  let eSc : GK.sc 0 ≅ (K.sc 0).map G :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  (DerivedCategory.homologyFunctor C₂ 0).mapIso
      (G.mapDerivedCategory.mapIso e.symm ≪≫ eFac) ≪≫
    (DerivedCategory.homologyFunctorFactors C₂ 0).app GK ≪≫
    ShortComplex.homologyMapIso eSc ≪≫
    (K.sc 0).mapHomologyIso G ≪≫
    G.mapIso (((DerivedCategory.homologyFunctorFactors C₁ 0).app K).symm ≪≫
      (DerivedCategory.homologyFunctor C₁ 0).mapIso e)

lemma sc_f_eq_zero_of_isStrictlyGE {C : Type 1} [Category.{0} C] [Abelian C]
    (K : CochainComplex C ℤ) [K.IsStrictlyGE 0] : (K.sc 0).f = 0 := by
  have hprev : (ComplexShape.up ℤ).prev 0 = -1 := by simp
  have hz : IsZero (K.X ((ComplexShape.up ℤ).prev 0)) := by
    rw [hprev]; exact CochainComplex.isZero_of_isStrictlyGE K 0 (-1) (by omega)
  exact hz.eq_of_src _ _

def homologyZeroIsoCyclesOfStrictlyGE {C : Type 1} [Category.{0} C] [Abelian C]
    (K : CochainComplex C ℤ) [K.IsStrictlyGE 0] :
    K.cycles 0 ≅ K.homology 0 :=
  @asIso _ _ _ _ (K.sc 0).homologyπ ((K.sc 0).isIso_homologyπ (sc_f_eq_zero_of_isStrictlyGE K))

lemma isLimitKernelFork_of_quasiIso_single {C : Type 1} [Category.{0} C] [Abelian C]
    (A : C) (K : CochainComplex C ℤ) [K.IsStrictlyGE 0]
    (φ : (CochainComplex.singleFunctor C 0).obj A ⟶ K) [QuasiIso φ] :
    ∃ (α : A ⟶ K.X 0) (hα : α ≫ K.d 0 1 = 0),
      Nonempty (IsLimit (KernelFork.ofι α hα)) := by
  let S : CochainComplex C ℤ := (CochainComplex.singleFunctor C 0).obj A
  let eA : S.X 0 ≅ A := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A
  let α : A ⟶ K.X 0 := eA.inv ≫ φ.f 0
  have hS1 : IsZero (S.X 1) :=
    HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 A 1 (by omega)
  have hα : α ≫ K.d 0 1 = 0 := by
    have hcomm01 : φ.f 0 ≫ K.d 0 1 = S.d 0 1 ≫ φ.f 1 := φ.comm 0 1
    dsimp [α]
    rw [Category.assoc, hcomm01, hS1.eq_of_src (φ.f 1) 0, comp_zero, comp_zero]
  have hi : IsIso (HomologicalComplex.cyclesMap φ 0) := by
    have hq : IsIso (HomologicalComplex.homologyMap φ 0) := inferInstance
    have hcomm : HomologicalComplex.cyclesMap φ 0 ≫ (homologyZeroIsoCyclesOfStrictlyGE K).hom =
        (homologyZeroIsoCyclesOfStrictlyGE S).hom ≫ HomologicalComplex.homologyMap φ 0 :=
      (ShortComplex.homologyπ_naturality
        ((HomologicalComplex.shortComplexFunctor C _ 0).map φ)).symm
    have hcomp : HomologicalComplex.cyclesMap φ 0 =
        (homologyZeroIsoCyclesOfStrictlyGE S).hom ≫ HomologicalComplex.homologyMap φ 0 ≫
          (homologyZeroIsoCyclesOfStrictlyGE K).inv := by
      rw [← Category.assoc, ← hcomm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hcomp]
    infer_instance
  have hSg : (S.sc 0).g = 0 := by
    have hnext : (ComplexShape.up ℤ).next 0 = 1 := by simp
    have hz : IsZero (S.X ((ComplexShape.up ℤ).next 0)) := by rw [hnext]; exact hS1
    exact hz.eq_of_tgt _ _
  have hSi : IsIso (S.iCycles 0) := ShortComplex.isIso_iCycles (S.sc 0) hSg
  let e : A ≅ K.cycles 0 :=
    eA.symm ≪≫ (@asIso _ _ _ _ (S.iCycles 0) hSi).symm ≪≫
      @asIso _ _ _ _ (HomologicalComplex.cyclesMap φ 0) hi
  have he : e.hom ≫ K.iCycles 0 = α := by
    simp [e, α]
  refine ⟨α, hα, ⟨IsLimit.ofIsoLimit (K.cyclesIsKernel 0 1 (by simp))
    (Fork.ext e.symm ?_)⟩⟩
  change e.inv ≫ α = K.iCycles 0
  rw [← he, Iso.inv_hom_id_assoc]

lemma homologyZeroRightDerivedPlusSingleIso {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [Abelian C] [Abelian D] [HasDerivedCategory.{1} C] [HasDerivedCategory.{1} D]
    [EnoughInjectives C] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] (A : C) :
    Nonempty ((DerivedCategory.homologyFunctor D 0).obj
      (DerivedCategory.Plus.ι.obj
        (F.rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.singleFunctor C 0).obj A))) ≅ F.obj A) := by
  let S : CochainComplex C ℤ := (CochainComplex.singleFunctor C 0).obj A
  let K₀ : CochainComplex.Plus C := ⟨S, ⟨0, inferInstance⟩⟩
  have : K₀.obj.IsStrictlyGE 0 := inferInstanceAs (S.IsStrictlyGE 0)
  obtain ⟨L, hL, j, hj⟩ := CochainComplex.Plus.exists_quasiIso_injective K₀ 0
  have hqj : QuasiIso j.hom := hj
  let IL : CochainComplex.Plus C := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
  have : IL.obj.IsStrictlyGE 0 :=
    inferInstanceAs
      (CochainComplex.IsStrictlyGE
        (((InjectiveObject.ι C).mapHomologicalComplex (ComplexShape.up ℤ)).obj L.obj) 0)
  have hQiso : IsIso (DerivedCategory.Q.map j.hom) :=
    Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
      j.hom hqj
  let eSingle : (DerivedCategory.Plus.singleFunctor C 0).obj A ≅ DerivedCategory.Plus.Q.obj IL :=
    DerivedCategory.Plus.ι.preimageIso
      ((DerivedCategory.Plus.singleFunctorιIso C 0).app A ≪≫
        (DerivedCategory.singleFunctorIsoCompQ C 0).app A ≪≫
        @asIso _ _ _ _ (DerivedCategory.Q.map j.hom) hQiso)
  let hIL_htpy : HomotopyCategory.Plus C :=
    (HomotopyCategory.Plus.quotient C).obj IL
  have hUnit : IsIso (F.rightDerivedFunctorPlusUnit.app hIL_htpy) := by
    dsimp [hIL_htpy, IL]
    infer_instance
  let eRF : F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj A) ≅
      DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj IL) :=
    F.rightDerivedFunctorPlus.mapIso eSingle ≪≫
      (@asIso _ _ _ _ (F.rightDerivedFunctorPlusUnit.app hIL_htpy) hUnit).symm
  let FL : CochainComplex D ℤ := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj IL.obj
  have : FL.IsStrictlyGE 0 := inferInstance
  let eH0 : (DerivedCategory.homologyFunctor D 0).obj
      (DerivedCategory.Plus.ι.obj
        (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj A))) ≅
      FL.homology 0 :=
    (DerivedCategory.homologyFunctor D 0).mapIso (DerivedCategory.Plus.ι.mapIso eRF) ≪≫
      (DerivedCategory.homologyFunctorFactors D 0).app FL
  obtain ⟨α, hα₀, ⟨hlim⟩⟩ := isLimitKernelFork_of_quasiIso_single A IL.obj j.hom
  have hα : F.map α ≫ FL.d 0 1 = 0 := by
    change F.map α ≫ F.map (IL.obj.d 0 1) = 0
    rw [← F.map_comp, hα₀, F.map_zero]
  let hFlim : IsLimit (KernelFork.ofι (F.map α) hα) :=
    KernelFork.isLimitMapConeEquiv (KernelFork.ofι α hα₀) F
      (isLimitOfPreserves F hlim)
  let eCyc : FL.cycles 0 ≅ F.obj A :=
    IsLimit.conePointUniqueUpToIso (FL.cyclesIsKernel 0 1 (by simp)) hFlim
  exact ⟨eH0 ≪≫ (homologyZeroIsoCyclesOfStrictlyGE FL).symm ≪≫ eCyc⟩

lemma five_eq_zero_f5 : (5 : ZMod 5) = 0 := ZMod.natCast_self 5

instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

def ziHom : ℤ →+* GaussianInt := Int.castRingHom GaussianInt

def zToF5 : ℤ →+* ZMod 5 := Int.castRingHom (ZMod 5)

def ziToPair : GaussianInt →+* ZMod 5 × ZMod 5 where
  toFun z := ((z.re : ZMod 5) + 2 * (z.im : ZMod 5), (z.re : ZMod 5) + 3 * (z.im : ZMod 5))
  map_one' := by ext <;> simp
  map_mul' x y := by
    have h4 : (4 : ZMod 5) = -1 := by
      calc (4 : ZMod 5) = 5 - 1 := by ring
        _ = -1 := by rw [five_eq_zero_f5]; ring
    have h9 : (9 : ZMod 5) = -1 := by
      calc (9 : ZMod 5) = 2 * 5 - 1 := by ring
        _ = -1 := by rw [five_eq_zero_f5]; ring
    have hre : (x * y).re = x.re * y.re - x.im * y.im := by simp [sub_eq_add_neg]
    have him : (x * y).im = x.re * y.im + x.im * y.re := rfl
    ext
    · change (((x * y).re : ZMod 5) + 2 * ((x * y).im : ZMod 5)) =
        ((x.re : ZMod 5) + 2 * (x.im : ZMod 5)) * ((y.re : ZMod 5) + 2 * (y.im : ZMod 5))
      rw [hre, him]; push_cast
      calc (x.re : ZMod 5) * y.re - (x.im : ZMod 5) * y.im +
            2 * ((x.re : ZMod 5) * y.im + (x.im : ZMod 5) * y.re)
          = (x.re : ZMod 5) * y.re + 2 * ((x.re : ZMod 5) * y.im + (x.im : ZMod 5) * y.re) +
              (-1) * ((x.im : ZMod 5) * y.im) := by ring
        _ = (x.re : ZMod 5) * y.re + 2 * ((x.re : ZMod 5) * y.im + (x.im : ZMod 5) * y.re) +
              4 * ((x.im : ZMod 5) * y.im) := by rw [h4]
        _ = _ := by ring
    · change (((x * y).re : ZMod 5) + 3 * ((x * y).im : ZMod 5)) =
        ((x.re : ZMod 5) + 3 * (x.im : ZMod 5)) * ((y.re : ZMod 5) + 3 * (y.im : ZMod 5))
      rw [hre, him]; push_cast
      calc (x.re : ZMod 5) * y.re - (x.im : ZMod 5) * y.im +
            3 * ((x.re : ZMod 5) * y.im + (x.im : ZMod 5) * y.re)
          = (x.re : ZMod 5) * y.re + 3 * ((x.re : ZMod 5) * y.im + (x.im : ZMod 5) * y.re) +
              (-1) * ((x.im : ZMod 5) * y.im) := by ring
        _ = (x.re : ZMod 5) * y.re + 3 * ((x.re : ZMod 5) * y.im + (x.im : ZMod 5) * y.re) +
              9 * ((x.im : ZMod 5) * y.im) := by rw [h9]
        _ = _ := by ring
  map_zero' := by ext <;> simp
  map_add' x y := by
    have hre : (x + y).re = x.re + y.re := rfl
    have him : (x + y).im = x.im + y.im := rfl
    ext
    · change (((x + y).re : ZMod 5) + 2 * ((x + y).im : ZMod 5)) =
        ((x.re : ZMod 5) + 2 * (x.im : ZMod 5)) + ((y.re : ZMod 5) + 2 * (y.im : ZMod 5))
      rw [hre, him]; push_cast; ring
    · change (((x + y).re : ZMod 5) + 3 * ((x + y).im : ZMod 5)) =
        ((x.re : ZMod 5) + 3 * (x.im : ZMod 5)) + ((y.re : ZMod 5) + 3 * (y.im : ZMod 5))
      rw [hre, him]; push_cast; ring

def diag5 : ZMod 5 →+* ZMod 5 × ZMod 5 := RingHom.prod (RingHom.id _) (RingHom.id _)

def ziBasis : Module.Basis (Fin 2) ℤ GaussianInt :=
  Module.Basis.ofEquivFun
    { toFun := fun z => ![z.re, z.im]
      invFun := fun v => ⟨v 0, v 1⟩
      left_inv := fun z => by cases z; rfl
      right_inv := fun v => by ext j; fin_cases j <;> rfl
      map_add' := fun _ _ => by ext j; fin_cases j <;> rfl
      map_smul' := fun _ _ => by ext j; fin_cases j <;> simp [zsmul_eq_mul] }

lemma ziHom_finite : ziHom.Finite := by
  have : Module.Finite ℤ GaussianInt := Module.Finite.of_basis ziBasis
  exact RingHom.finite_algebraMap.mpr inferInstance

lemma ziHom_flat : ziHom.Flat := by
  have : Module.Free ℤ GaussianInt := Module.Free.of_basis ziBasis
  have : Module.Flat ℤ GaussianInt := Module.Flat.of_free
  exact (RingHom.flat_algebraMap_iff (R := ℤ) (S := GaussianInt)).mpr inferInstance

lemma ring_isPushout :
    IsPushout (CommRingCat.ofHom ziHom) (CommRingCat.ofHom zToF5)
      (CommRingCat.ofHom ziToPair) (CommRingCat.ofHom diag5) := by
  have hcomm : CommRingCat.ofHom ziHom ≫ CommRingCat.ofHom ziToPair =
      CommRingCat.ofHom zToF5 ≫ CommRingCat.ofHom diag5 := by
    ext n <;> simp [ziHom, zToF5, ziToPair, diag5]
  let coc : PushoutCocone (CommRingCat.ofHom ziHom) (CommRingCat.ofHom zToF5) :=
    PushoutCocone.mk (CommRingCat.ofHom ziToPair) (CommRingCat.ofHom diag5) hcomm
  refine IsPushout.of_isColimit (c := coc) (PushoutCocone.IsColimit.mk hcomm ?_ ?_ ?_ ?_)
  · intro s
    let g₁ : GaussianInt →+* s.pt := s.inl.hom
    let g₂ : ZMod 5 →+* s.pt := s.inr.hom
    have hcond : ∀ n : ℤ, g₁ (ziHom n) = g₂ (zToF5 n) := fun n =>
      ConcreteCategory.congr_hom s.condition n
    have h5 : (5 : s.pt) = 0 := by
      have := hcond 5
      simp only [ziHom, zToF5, map_ofNat, five_eq_zero_f5, map_zero] at this
      exact this
    let u : s.pt := g₁ ⟨0, 1⟩
    have hu2 : u * u = -1 := by
      have hmul : (⟨0, 1⟩ : GaussianInt) * ⟨0, 1⟩ = -1 := by ext <;> simp
      calc u * u = g₁ (⟨0, 1⟩ * ⟨0, 1⟩) := (map_mul g₁ _ _).symm
        _ = g₁ (-1) := by rw [hmul]
        _ = -1 := by rw [map_neg, map_one]
    let e₁ : s.pt := 3 - u
    let e₂ : s.pt := 3 + u
    have he_sum : e₁ + e₂ = 1 := by
      calc e₁ + e₂ = (5 : s.pt) + 1 := by dsimp [e₁, e₂]; ring
        _ = 1 := by rw [h5, zero_add]
    have he_prod : e₁ * e₂ = 0 := by
      calc e₁ * e₂ = 9 - u * u := by dsimp [e₁, e₂]; ring
        _ = 2 * (5 : s.pt) := by rw [hu2]; ring
        _ = 0 := by rw [h5, mul_zero]
    have he1_sq : e₁ * e₁ = e₁ := by
      calc e₁ * e₁ = e₁ * (e₁ + e₂) - e₁ * e₂ := by ring
        _ = e₁ := by rw [he_sum, he_prod, mul_one, sub_zero]
    have he2_sq : e₂ * e₂ = e₂ := by
      calc e₂ * e₂ = (e₁ + e₂) * e₂ - e₁ * e₂ := by ring
        _ = e₂ := by rw [he_sum, he_prod, one_mul, sub_zero]
    exact CommRingCat.ofHom
      { toFun := fun p => g₂ p.1 * e₁ + g₂ p.2 * e₂
        map_one' := by simp [he_sum]
        map_zero' := by simp
        map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
        map_mul' := fun p q => by
          simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
          calc (g₂ p.1 * g₂ q.1) * e₁ + (g₂ p.2 * g₂ q.2) * e₂
              = (g₂ p.1 * g₂ q.1) * (e₁ * e₁) + (g₂ p.2 * g₂ q.2) * (e₂ * e₂) +
                  (g₂ p.1 * g₂ q.2 + g₂ p.2 * g₂ q.1) * (e₁ * e₂) := by
                rw [he1_sq, he2_sq, he_prod]; ring
            _ = (g₂ p.1 * e₁ + g₂ p.2 * e₂) * (g₂ q.1 * e₁ + g₂ q.2 * e₂) := by ring }
  · intro s
    apply CommRingCat.hom_ext; apply RingHom.ext; intro z
    let g₁ : GaussianInt →+* s.pt := s.inl.hom
    let g₂ : ZMod 5 →+* s.pt := s.inr.hom
    have hcond : ∀ n : ℤ, g₂ (n : ZMod 5) = (n : s.pt) := fun n => by
      have h := (ConcreteCategory.congr_hom s.condition n).symm
      change g₂ (zToF5 n) = g₁ (ziHom n) at h
      exact (show g₂ (n : ZMod 5) = g₁ (n : GaussianInt) from h).trans (map_intCast g₁ n)
    have h5 : (5 : s.pt) = 0 := by
      have h := (hcond 5).symm
      have h5z : ((5 : ℤ) : ZMod 5) = 0 := five_eq_zero_f5
      rw [h5z, map_zero, Int.cast_ofNat] at h
      exact h
    have hz : z = (z.re : GaussianInt) + (z.im : GaussianInt) * ⟨0, 1⟩ := by ext <;> simp
    change g₂ ((z.re : ZMod 5) + 2 * (z.im : ZMod 5)) * (3 - g₁ ⟨0, 1⟩) +
      g₂ ((z.re : ZMod 5) + 3 * (z.im : ZMod 5)) * (3 + g₁ ⟨0, 1⟩) = g₁ z
    simp only [map_add, map_mul, hcond, map_ofNat]
    conv_rhs => rw [hz]
    simp only [map_add, map_mul, map_intCast]
    calc ((z.re : s.pt) + 2 * (z.im : s.pt)) * (3 - g₁ ⟨0, 1⟩) +
          ((z.re : s.pt) + 3 * (z.im : s.pt)) * (3 + g₁ ⟨0, 1⟩)
        = (z.re : s.pt) * ((5 : s.pt) + 1) +
            (z.im : s.pt) * (3 * (5 : s.pt) + g₁ ⟨0, 1⟩) := by ring
      _ = (z.re : s.pt) + (z.im : s.pt) * g₁ ⟨0, 1⟩ := by rw [h5]; ring
  · intro s
    apply CommRingCat.hom_ext; apply RingHom.ext; intro c
    have h5 : (5 : s.pt) = 0 := by
      have h := ConcreteCategory.congr_hom s.condition 5
      change s.inl.hom (ziHom 5) = s.inr.hom (zToF5 5) at h
      have h5z : zToF5 5 = 0 := five_eq_zero_f5
      rw [h5z, map_zero] at h
      simpa only [ziHom, map_ofNat] using h
    change s.inr.hom c * (3 - s.inl.hom ⟨0, 1⟩) + s.inr.hom c * (3 + s.inl.hom ⟨0, 1⟩) =
      s.inr.hom c
    calc s.inr.hom c * (3 - s.inl.hom ⟨0, 1⟩) + s.inr.hom c * (3 + s.inl.hom ⟨0, 1⟩)
        = s.inr.hom c * ((5 : s.pt) + 1) := by ring
      _ = s.inr.hom c := by rw [h5]; ring
  · intro s m hm₁ hm₂
    apply CommRingCat.hom_ext; apply RingHom.ext; intro p
    have he₁ : m.hom (1, 0) = 3 - s.inl.hom ⟨0, 1⟩ := by
      have hpair : ziToPair ⟨3, -1⟩ = (1, 0) := by
        ext
        · change (3 : ZMod 5) + 2 * (-1 : ZMod 5) = 1; ring
        · change (3 : ZMod 5) + 3 * (-1 : ZMod 5) = 0; ring
      have := ConcreteCategory.congr_hom hm₁ ⟨3, -1⟩
      change m.hom (ziToPair ⟨3, -1⟩) = s.inl.hom ⟨3, -1⟩ at this
      have hdecomp : (⟨3, -1⟩ : GaussianInt) = 3 - ⟨0, 1⟩ := by ext <;> simp
      rw [hpair, hdecomp, map_sub, map_ofNat] at this
      exact this
    have he₂ : m.hom (0, 1) = 3 + s.inl.hom ⟨0, 1⟩ := by
      have hpair : ziToPair ⟨3, 1⟩ = (0, 1) := by
        ext
        · change (3 : ZMod 5) + 2 * (1 : ZMod 5) = 0
          calc (3 : ZMod 5) + 2 * 1 = 5 := by ring
            _ = 0 := five_eq_zero_f5
        · change (3 : ZMod 5) + 3 * (1 : ZMod 5) = 1
          calc (3 : ZMod 5) + 3 * 1 = 5 + 1 := by ring
            _ = 1 := by rw [five_eq_zero_f5, zero_add]
      have := ConcreteCategory.congr_hom hm₁ ⟨3, 1⟩
      change m.hom (ziToPair ⟨3, 1⟩) = s.inl.hom ⟨3, 1⟩ at this
      have hdecomp : (⟨3, 1⟩ : GaussianInt) = 3 + ⟨0, 1⟩ := by ext <;> simp
      rw [hpair, hdecomp, map_add, map_ofNat] at this
      exact this
    have hp : p = diag5 p.1 * (1, 0) + diag5 p.2 * (0, 1) := by ext <;> simp [diag5]
    have hc₁ : m.hom (diag5 p.1) = s.inr.hom p.1 := ConcreteCategory.congr_hom hm₂ p.1
    have hc₂ : m.hom (diag5 p.2) = s.inr.hom p.2 := ConcreteCategory.congr_hom hm₂ p.2
    change m.hom p = s.inr.hom p.1 * (3 - s.inl.hom ⟨0, 1⟩) +
      s.inr.hom p.2 * (3 + s.inl.hom ⟨0, 1⟩)
    conv_lhs => rw [hp]
    rw [map_add, map_mul, map_mul, hc₁, hc₂, he₁, he₂]

abbrev schX : Scheme.{0} := Spec (.of GaussianInt)
abbrev schY : Scheme.{0} := Spec (.of ℤ)
abbrev schY' : Scheme.{0} := Spec (.of (ZMod 5))
abbrev schX' : Scheme.{0} := Spec (.of (ZMod 5 × ZMod 5))

def morF : schX ⟶ schY := Spec.map (CommRingCat.ofHom ziHom)
def morI : schY' ⟶ schY := Spec.map (CommRingCat.ofHom zToF5)
def morI' : schX' ⟶ schX := Spec.map (CommRingCat.ofHom ziToPair)
def morF' : schX' ⟶ schY' := Spec.map (CommRingCat.ofHom diag5)

instance instIsFiniteMorF : IsFinite morF :=
  (IsFinite.SpecMap_iff (CommRingCat.ofHom ziHom)).mpr ziHom_finite

instance instFlatMorF : Flat morF :=
  Flat.SpecMap_iff.mpr ziHom_flat

instance instIsClosedImmersionMorI : IsClosedImmersion morI :=
  IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom zToF5) (ZMod.ringHom_surjective zToF5)

lemma scheme_isPullback : IsPullback morI' morF' morF morI :=
  (ring_isPushout.op.map Scheme.Spec).flip

structure QGauss where
  re : ℚ
  im : ℚ

lemma qgauss_ext {a b : QGauss} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

instance instCommRingQGauss : CommRing QGauss where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.re + y.re, x.im + y.im⟩
  neg x := ⟨-x.re, -x.im⟩
  sub x y := ⟨x.re - y.re, x.im - y.im⟩
  mul x y := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
  nsmul n x := ⟨n • x.re, n • x.im⟩
  zsmul n x := ⟨n • x.re, n • x.im⟩
  add_assoc _ _ _ := qgauss_ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := qgauss_ext (zero_add _) (zero_add _)
  add_zero _ := qgauss_ext (add_zero _) (add_zero _)
  add_comm _ _ := qgauss_ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := qgauss_ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := qgauss_ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := qgauss_ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n x := qgauss_ext (succ_nsmul x.re n) (succ_nsmul x.im n)
  zsmul_zero' _ := qgauss_ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x :=
    qgauss_ext (SubNegMonoid.zsmul_succ' n x.re) (SubNegMonoid.zsmul_succ' n x.im)
  zsmul_neg' n x :=
    qgauss_ext (SubNegMonoid.zsmul_neg' n x.re) (SubNegMonoid.zsmul_neg' n x.im)
  mul_assoc a b c := qgauss_ext
    (show (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
      a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re) by ring)
    (show (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
      a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im) by ring)
  one_mul a := qgauss_ext (show 1 * a.re - 0 * a.im = a.re by ring)
    (show 1 * a.im + 0 * a.re = a.im by ring)
  mul_one a := qgauss_ext (show a.re * 1 - a.im * 0 = a.re by ring)
    (show a.re * 0 + a.im * 1 = a.im by ring)
  mul_comm a b := qgauss_ext (show a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im by ring)
    (show a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re by ring)
  left_distrib a b c := qgauss_ext
    (show a.re * (b.re + c.re) - a.im * (b.im + c.im) =
      (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im) by ring)
    (show a.re * (b.im + c.im) + a.im * (b.re + c.re) =
      (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re) by ring)
  right_distrib a b c := qgauss_ext
    (show (a.re + b.re) * c.re - (a.im + b.im) * c.im =
      (a.re * c.re - a.im * c.im) + (b.re * c.re - b.im * c.im) by ring)
    (show (a.re + b.re) * c.im + (a.im + b.im) * c.re =
      (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re) by ring)
  zero_mul a := qgauss_ext (show 0 * a.re - 0 * a.im = 0 by ring)
    (show 0 * a.im + 0 * a.re = 0 by ring)
  mul_zero a := qgauss_ext (show a.re * 0 - a.im * 0 = 0 by ring)
    (show a.re * 0 + a.im * 0 = 0 by ring)

def ziToQG : GaussianInt →+* QGauss where
  toFun z := ⟨z.re, z.im⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' x y := qgauss_ext (Int.cast_add x.re y.re) (Int.cast_add x.im y.im)
  map_mul' x y := qgauss_ext
    (by
      have h : (x * y).re = x.re * y.re - x.im * y.im := by simp [sub_eq_add_neg]
      change ((x * y).re : ℚ) = (x.re : ℚ) * y.re - (x.im : ℚ) * y.im
      rw [h]; push_cast; rfl)
    (by
      have h : (x * y).im = x.re * y.im + x.im * y.re := rfl
      change ((x * y).im : ℚ) = (x.re : ℚ) * y.im + (x.im : ℚ) * y.re
      rw [h]; push_cast; rfl)

lemma ziToQG_injective : Function.Injective ziToQG := fun _ _ h => by
  ext
  · exact Int.cast_injective (α := ℚ) (congrArg QGauss.re h)
  · exact Int.cast_injective (α := ℚ) (congrArg QGauss.im h)

lemma ziToQG_isUnit {z : GaussianInt} (hz : z ≠ 0) : IsUnit (ziToQG z) := by
  let a : ℚ := z.re
  let b : ℚ := z.im
  have hnorm : a * a + b * b ≠ 0 := by
    intro h0
    have ha : a = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
    have hb : b = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
    apply hz
    ext
    · exact Int.cast_injective (α := ℚ) (by simpa [a] using ha)
    · exact Int.cast_injective (α := ℚ) (by simpa [b] using hb)
  refine IsUnit.of_mul_eq_one (⟨a / (a * a + b * b), -b / (a * a + b * b)⟩ : QGauss)
    (qgauss_ext ?_ ?_)
  · show a * (a / (a * a + b * b)) - b * (-b / (a * a + b * b)) = 1
    calc a * (a / (a * a + b * b)) - b * (-b / (a * a + b * b))
        = (a * a + b * b) / (a * a + b * b) := by ring
      _ = 1 := div_self hnorm
  · show a * (-b / (a * a + b * b)) + b * (a / (a * a + b * b)) = 0
    ring

def qgToPairAdd : QGauss →+ ℚ × ℚ where
  toFun q := (q.re, q.im)
  map_zero' := rfl
  map_add' _ _ := rfl

def forgetCRToAb : CommRingCat.{0} ⥤ Ab.{0} :=
  forget₂ CommRingCat.{0} RingCat.{0} ⋙ forget₂ RingCat.{0} Ab.{0}

instance instPreservesFilteredColimitsForgetCRToAb :
    PreservesFilteredColimits forgetCRToAb :=
  comp_preservesFilteredColimits (forget₂ CommRingCat.{0} RingCat.{0})
    (forget₂ RingCat.{0} Ab.{0})

def stalkAbToCR (S : Scheme.{0}) (x : S.toPresheafedSpace.carrier) :
    TopCat.Presheaf.stalk (C := Ab.{0}) (abStructSheaf S).obj x ≅
      forgetCRToAb.obj (TopCat.Presheaf.stalk (C := CommRingCat.{0}) S.presheaf x) :=
  (preservesColimitIso forgetCRToAb ((OpenNhds.inclusion x).op ⋙ S.presheaf)).symm

lemma germ_stalkAbToCR (S : Scheme.{0}) (U : Opens S.toPresheafedSpace.carrier)
    (x : S.toPresheafedSpace.carrier) (hx : x ∈ U) :
    TopCat.Presheaf.germ (C := Ab.{0}) (abStructSheaf S).obj U x hx ≫ (stalkAbToCR S x).hom =
      forgetCRToAb.map (TopCat.Presheaf.germ (C := CommRingCat.{0}) S.presheaf U x hx) :=
  ι_preservesColimitIso_inv forgetCRToAb ((OpenNhds.inclusion x).op ⋙ S.presheaf) (op ⟨U, hx⟩)

def pullbackStalkLift {S T : TopCat.{0}} (g : S ⟶ T) (F : TopCat.Sheaf Ab.{0} T) (x : S)
    {M : Ab.{0}} (k : TopCat.Presheaf.stalk (C := Ab.{0}) F.obj (g x) ⟶ M) :
    TopCat.Presheaf.stalk (C := Ab.{0}) ((TopCat.Sheaf.pullback Ab.{0} g).obj F).obj x ⟶ M :=
  let toSkyT : F ⟶ skyscraperSheaf (g x) M :=
    ((stalkSkyscraperSheafAdjunction (p₀ := g x) (C := Ab.{0})).homEquiv F M) k
  let toPush : F ⟶ (TopCat.Sheaf.pushforward Ab.{0} g).obj (skyscraperSheaf x M) := toSkyT
  let toSkyS : (TopCat.Sheaf.pullback Ab.{0} g).obj F ⟶ skyscraperSheaf x M :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction Ab.{0} g).homEquiv F
      (skyscraperSheaf x M)).symm toPush
  ((stalkSkyscraperSheafAdjunction (p₀ := x) (C := Ab.{0})).homEquiv
    ((TopCat.Sheaf.pullback Ab.{0} g).obj F) M).symm toSkyS

def sheafStalkPullbackTo {S T : TopCat.{0}} (g : S ⟶ T) (F : TopCat.Sheaf Ab.{0} T) (x : S) :
    TopCat.Presheaf.stalk (C := Ab.{0}) ((TopCat.Sheaf.pullback Ab.{0} g).obj F).obj x ⟶
      TopCat.Presheaf.stalk (C := Ab.{0}) F.obj (g x) :=
  pullbackStalkLift g F x (𝟙 _)

def sheafStalkPullbackFrom {S T : TopCat.{0}} (g : S ⟶ T) (F : TopCat.Sheaf Ab.{0} T) (x : S) :
    TopCat.Presheaf.stalk (C := Ab.{0}) F.obj (g x) ⟶
      TopCat.Presheaf.stalk (C := Ab.{0}) ((TopCat.Sheaf.pullback Ab.{0} g).obj F).obj x :=
  let G := (TopCat.Sheaf.pullback Ab.{0} g).obj F
  let toSkyS : G ⟶ skyscraperSheaf x (TopCat.Presheaf.stalk (C := Ab.{0}) G.obj x) :=
    ((stalkSkyscraperSheafAdjunction (p₀ := x) (C := Ab.{0})).homEquiv G _) (𝟙 _)
  let toSkyT : F ⟶ skyscraperSheaf (g x) (TopCat.Presheaf.stalk (C := Ab.{0}) G.obj x) :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction Ab.{0} g).homEquiv F
      (skyscraperSheaf x _)) toSkyS
  ((stalkSkyscraperSheafAdjunction (p₀ := g x) (C := Ab.{0})).homEquiv F _).symm toSkyT

lemma sheafStalkPullbackTo_comp_from {S T : TopCat.{0}} (g : S ⟶ T)
    (F : TopCat.Sheaf Ab.{0} T) (x : S) :
    sheafStalkPullbackTo g F x ≫ sheafStalkPullbackFrom g F x = 𝟙 _ := by
  let adjP := TopCat.Sheaf.pullbackPushforwardAdjunction Ab.{0} g
  let adjS := stalkSkyscraperSheafAdjunction (p₀ := x) (C := Ab.{0})
  let adjT := stalkSkyscraperSheafAdjunction (p₀ := g x) (C := Ab.{0})
  let G := (TopCat.Sheaf.pullback Ab.{0} g).obj F
  let M := TopCat.Presheaf.stalk (C := Ab.{0}) G.obj x
  let α : G ⟶ skyscraperSheaf x M := (adjS.homEquiv G M) (𝟙 M)
  let β : F ⟶ skyscraperSheaf (g x) M := (adjP.homEquiv F (skyscraperSheaf x M)) α
  let N := TopCat.Presheaf.stalk (C := Ab.{0}) F.obj (g x)
  have h1 : (adjS.homEquiv G M) (sheafStalkPullbackTo g F x ≫ sheafStalkPullbackFrom g F x) =
      (adjS.homEquiv G M) (𝟙 M) := by
    let tId : F ⟶ (TopCat.Sheaf.pushforward Ab.{0} g).obj (skyscraperSheaf x N) :=
      (adjT.homEquiv F N) (𝟙 N)
    have hstep1 := Adjunction.homEquiv_naturality_right adjS
      (sheafStalkPullbackTo g F x) (sheafStalkPullbackFrom g F x)
    have hstep2 : (adjS.homEquiv G N) (sheafStalkPullbackTo g F x) =
        (adjP.homEquiv F (skyscraperSheaf x N)).symm tId :=
      Equiv.apply_symm_apply (adjS.homEquiv G N) _
    have hstep3 := (Adjunction.homEquiv_naturality_right_symm adjP tId
      ((skyscraperSheafFunctor x).map (sheafStalkPullbackFrom g F x))).symm
    have hstep4 : tId ≫ (TopCat.Sheaf.pushforward Ab.{0} g).map
          ((skyscraperSheafFunctor x).map (sheafStalkPullbackFrom g F x)) = β := by
      have hn := (Adjunction.homEquiv_naturality_right adjT (𝟙 N)
        (sheafStalkPullbackFrom g F x)).symm
      exact hn.trans ((congrArg (adjT.homEquiv F M) (Category.id_comp _)).trans
        (Equiv.apply_symm_apply (adjT.homEquiv F M) β))
    exact hstep1.trans ((congrArg (· ≫ _) hstep2).trans (hstep3.trans
      ((congrArg (adjP.homEquiv F (skyscraperSheaf x M)).symm hstep4).trans
        (Equiv.symm_apply_apply (adjP.homEquiv F (skyscraperSheaf x M)) α))))
  exact (adjS.homEquiv G M).injective h1

lemma unit_germ_sheafStalkPullbackTo {S T : TopCat.{0}} (g : S ⟶ T)
    (F : TopCat.Sheaf Ab.{0} T) (V : Opens T) (x : S) (hx : g x ∈ V) :
    (((TopCat.Sheaf.pullbackPushforwardAdjunction Ab.{0} g).unit.app F).1.app (op V) ≫
      TopCat.Presheaf.germ ((TopCat.Sheaf.pullback Ab.{0} g).obj F).obj
        ((Opens.map g).obj V) x hx) ≫ sheafStalkPullbackTo g F x =
      TopCat.Presheaf.germ F.obj V (g x) hx := by
  let adjP := TopCat.Sheaf.pullbackPushforwardAdjunction Ab.{0} g
  let adjS := stalkSkyscraperSheafAdjunction (p₀ := x) (C := Ab.{0})
  let adjT := stalkSkyscraperSheafAdjunction (p₀ := g x) (C := Ab.{0})
  let G := (TopCat.Sheaf.pullback Ab.{0} g).obj F
  let N := TopCat.Presheaf.stalk (C := Ab.{0}) F.obj (g x)
  let toSkyT : F ⟶ skyscraperSheaf (g x) N := (adjT.homEquiv F N) (𝟙 N)
  let toSkyS : G ⟶ skyscraperSheaf x N :=
    (adjP.homEquiv F (skyscraperSheaf x N)).symm toSkyT
  have hP : (adjP.homEquiv F (skyscraperSheaf x N)) toSkyS = toSkyT :=
    Equiv.apply_symm_apply _ toSkyT
  have hP_app : (adjP.unit.app F).1.app (op V) ≫ toSkyS.1.app (op ((Opens.map g).obj V)) =
      toSkyT.1.app (op V) :=
    congrArg (fun m => m.1.app (op V)) hP
  have hS : (adjS.homEquiv G N) (sheafStalkPullbackTo g F x) = toSkyS :=
    Equiv.apply_symm_apply _ toSkyS
  have hW : x ∈ (Opens.map g).obj V := hx
  let eSky : (skyscraperPresheaf (g x) N).obj (op V) ⟶ N := eqToHom (if_pos hx)
  have heq : ∀ {A B : Ab.{0}} (h₁ : A = B) (h₂ : B = A), eqToHom h₁ ≫ eqToHom h₂ = 𝟙 A :=
    fun h₁ h₂ => (eqToHom_trans h₁ h₂).trans (eqToHom_refl _ _)
  have heq2 : ∀ {X Y Z W U : Ab.{0}} (a : X ⟶ Y) (f : Y ⟶ W)
      (h₁ : Y = Z) (h₂ : Z = Y) (h₃ : W = U) (h₄ : U = W),
      ((a ≫ eqToHom h₁) ≫ eqToHom h₂ ≫ f ≫ eqToHom h₃) ≫ eqToHom h₄ = a ≫ f := by
    rintro _ _ _ _ _ a f rfl _ rfl _; simp
  have hS_app : toSkyS.1.app (op ((Opens.map g).obj V)) ≫ eSky =
      TopCat.Presheaf.germ G.obj ((Opens.map g).obj V) x hW ≫ sheafStalkPullbackTo g F x := by
    have hu : toSkyS = adjS.unit.app G ≫
        (skyscraperSheafFunctor x).map (sheafStalkPullbackTo g F x) :=
      hS.symm.trans (Adjunction.homEquiv_unit adjS G N (sheafStalkPullbackTo g F x))
    refine (congrArg (fun m => m.1.app (op ((Opens.map g).obj V)) ≫ eSky) hu).trans ?_
    change ((StalkSkyscraperPresheafAdjunctionAuxs.toSkyscraperPresheaf x (𝟙 _)).app
        (op ((Opens.map g).obj V)) ≫
      ((skyscraperPresheafFunctor x).map (sheafStalkPullbackTo g F x)).app
        (op ((Opens.map g).obj V))) ≫ eSky = _
    simp [eSky, hW]
    exact heq2 _ _ _ _ _ _
  have hT_app : toSkyT.1.app (op V) ≫ eSky = TopCat.Presheaf.germ F.obj V (g x) hx := by
    have hu : toSkyT = adjT.unit.app F :=
      (Adjunction.homEquiv_unit adjT F N (𝟙 N)).trans
        ((congrArg (adjT.unit.app F ≫ ·) ((skyscraperSheafFunctor (g x)).map_id N)).trans
          (Category.comp_id _))
    refine (congrArg (fun m => m.1.app (op V) ≫ eSky) hu).trans ?_
    change (StalkSkyscraperPresheafAdjunctionAuxs.toSkyscraperPresheaf (g x) (𝟙 N)).app (op V) ≫
      eSky = _
    simp [eSky, hx]
    exact (congrArg _ (heq _ _)).trans (Category.comp_id _)
  exact (Category.assoc ((adjP.unit.app F).1.app (op V))
    (TopCat.Presheaf.germ G.obj ((Opens.map g).obj V) x hW)
    (sheafStalkPullbackTo g F x)).trans
    ((congrArg ((adjP.unit.app F).1.app (op V) ≫ ·) hS_app.symm).trans
      ((Category.assoc _ _ eSky).symm.trans ((congrArg (· ≫ eSky) hP_app).trans hT_app)))

def etaPrime : PrimeSpectrum GaussianInt := ⟨⊥, Ideal.isPrime_bot⟩

def etaX : schX.toPresheafedSpace.carrier := etaPrime

def y0 : schY'.toPresheafedSpace.carrier :=
  (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (ZMod 5))

lemma y0_unique (y : schY'.toPresheafedSpace.carrier) : y = y0 :=
  PrimeSpectrum.ext ((Ideal.eq_bot_or_top _).resolve_right y.isPrime.ne_top)

abbrev specSheafZI : TopCat.Sheaf CommRingCat.{0} (PrimeSpectrum.Top GaussianInt) :=
  Spec.structureSheaf GaussianInt

def stalkEtaToQG :
    (TopCat.Presheaf.stalk (C := CommRingCat.{0}) specSheafZI.obj etaPrime : Type) →+* QGauss :=
  IsLocalization.lift (M := etaPrime.asIdeal.primeCompl) (g := ziToQG) fun s =>
    ziToQG_isUnit fun hs => s.2 (by simpa [etaPrime, Ideal.mem_bot] using hs)

def toOpenZI (U : Opens (PrimeSpectrum.Top GaussianInt)) :
    GaussianInt →+* (specSheafZI.obj.obj (op U) : Type) :=
  @algebraMap GaussianInt (specSheafZI.obj.obj (op U)) _ _
    (StructureSheaf.openAlgebra GaussianInt (op U))

lemma germ_toOpenZI (U : Opens (PrimeSpectrum.Top GaussianInt))
    (p : PrimeSpectrum GaussianInt) (hp : p ∈ U) (a : GaussianInt) :
    TopCat.Presheaf.germ (C := CommRingCat.{0}) schX.presheaf U p hp (toOpenZI U a) =
      algebraMap GaussianInt
        (TopCat.Presheaf.stalk (C := CommRingCat.{0}) specSheafZI.obj p) a := by
  have hres : toOpenZI U a =
      specSheafZI.obj.map (homOfLE (le_top : U ≤ ⊤)).op (toOpenZI ⊤ a) :=
    Subtype.ext rfl
  rw [hres]
  exact TopCat.Presheaf.germ_res_apply specSheafZI.obj (homOfLE (le_top : U ≤ ⊤)) p hp
    (toOpenZI ⊤ a)

def stalkEtaToPair :
    TopCat.Presheaf.stalk (C := Ab.{0}) (abStructSheaf schX).obj etaX ⟶
      AddCommGrpCat.of (ℚ × ℚ) :=
  (stalkAbToCR schX etaX).hom ≫
    AddCommGrpCat.ofHom (qgToPairAdd.comp stalkEtaToQG.toAddMonoidHom)

lemma lhs_embeds_in_rat_pair :
    ∃ φ : (((TopCat.Sheaf.pullback Ab.{0} morI.base).obj
        ((TopCat.Sheaf.pushforward Ab.{0} morF.base).obj
          (abStructSheaf schX))).obj.obj (op ⊤) : Type) →+ ℚ × ℚ,
      Function.Injective φ := by
  let F : AbSheaf schY := (TopCat.Sheaf.pushforward Ab.{0} morF.base).obj (abStructSheaf schX)
  let G : AbSheaf schY' := (TopCat.Sheaf.pullback Ab.{0} morI.base).obj F
  have hspec : morF.base etaX ⤳ morI.base y0 := by
    refine (PrimeSpectrum.le_iff_specializes (morF.base etaX) (morI.base y0)).mp ?_
    intro m hm
    have hm' : ziHom m ∈ (⊥ : Ideal GaussianInt) := hm
    have hm0 : ziHom m = 0 := Ideal.mem_bot.mp hm'
    have h0 : m = 0 := by simpa [ziHom] using congrArg Zsqrtd.re hm0
    rw [h0]; exact (morI.base y0).asIdeal.zero_mem
  let toStalkQ5 : G.obj.obj (op ⊤) ⟶ TopCat.Presheaf.stalk (C := Ab.{0}) F.obj (morI.base y0) :=
    TopCat.Presheaf.Γgerm G.obj y0 ≫ sheafStalkPullbackTo morI.base F y0
  let q5ToPair : TopCat.Presheaf.stalk (C := Ab.{0}) F.obj (morI.base y0) ⟶
      AddCommGrpCat.of (ℚ × ℚ) :=
    TopCat.Presheaf.stalkSpecializes F.obj hspec ≫
      TopCat.Presheaf.stalkPushforward Ab.{0} morF.base (abStructSheaf schX).obj etaX ≫
      stalkEtaToPair
  let total : G.obj.obj (op ⊤) ⟶ AddCommGrpCat.of (ℚ × ℚ) := toStalkQ5 ≫ q5ToPair
  refine ⟨total.hom, fun s₁ s₂ heq => ?_⟩
  have hsub : total (s₁ - s₂) = 0 := by rw [map_sub, sub_eq_zero]; exact heq
  suffices hzero : ∀ s : G.obj.obj (op ⊤), total s = 0 → s = 0 by
    exact sub_eq_zero.mp (hzero (s₁ - s₂) hsub)
  intro s hs
  have hq5_zero : toStalkQ5 s = 0 := by
    obtain ⟨U, hqU, u, hu⟩ := TopCat.Presheaf.exists_germ_eq F.obj (toStalkQ5 s)
    obtain ⟨_, ⟨n, rfl⟩, hqB, hBU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hqU U.2
    let V : Opens schY.toPresheafedSpace.carrier := PrimeSpectrum.basicOpen n
    have hVle : V ≤ U := hBU
    let v : F.obj.obj (op V) := F.obj.map (homOfLE hVle).op u
    have hv_germ : TopCat.Presheaf.germ F.obj V (morI.base y0) hqB v = toStalkQ5 s := by
      dsimp [v]
      rw [TopCat.Presheaf.germ_res_apply F.obj (homOfLE hVle) (morI.base y0) hqB, hu]
    have hn_ne : n ≠ 0 := fun h0 => by
      rw [h0] at hqB
      exact hqB (morI.base y0).asIdeal.zero_mem
    let W : Opens (PrimeSpectrum.Top GaussianInt) := PrimeSpectrum.basicOpen (ziHom n)
    have hetaW : etaPrime ∈ W := by
      change ziHom n ∉ (⊥ : Ideal GaussianInt)
      rw [Ideal.mem_bot]
      exact fun h0 => hn_ne (by simpa [ziHom] using congrArg Zsqrtd.re h0)
    have hv_img : q5ToPair (TopCat.Presheaf.germ F.obj V (morI.base y0) hqB v) = 0 := by
      rw [hv_germ]; exact hs
    have hcomm : TopCat.Presheaf.germ F.obj V (morI.base y0) hqB ≫ q5ToPair =
        TopCat.Presheaf.germ (abStructSheaf schX).obj W etaX hetaW ≫ stalkEtaToPair := by
      dsimp [q5ToPair]
      rw [TopCat.Presheaf.germ_stalkSpecializes_assoc]
      exact TopCat.Presheaf.stalkPushforward_germ_assoc Ab.{0} morF.base
        (abStructSheaf schX).obj V etaX hetaW stalkEtaToPair
    have hcr_zero : stalkEtaToQG
        (TopCat.Presheaf.germ (C := CommRingCat.{0}) schX.presheaf W etaX hetaW v) = 0 := by
      have h1 : (TopCat.Presheaf.germ (abStructSheaf schX).obj W etaX hetaW ≫ stalkEtaToPair) v =
          0 := (ConcreteCategory.congr_hom hcomm v).symm.trans hv_img
      have h2 := ConcreteCategory.congr_hom (germ_stalkAbToCR schX W etaX hetaW) v
      have h3 : qgToPairAdd (stalkEtaToQG
          (TopCat.Presheaf.germ (C := CommRingCat.{0}) schX.presheaf W etaX hetaW v)) = 0 := by
        have hcomp : TopCat.Presheaf.germ (abStructSheaf schX).obj W etaX hetaW ≫ stalkEtaToPair =
            (TopCat.Presheaf.germ (abStructSheaf schX).obj W etaX hetaW ≫
              (stalkAbToCR schX etaX).hom) ≫
            AddCommGrpCat.ofHom (qgToPairAdd.comp stalkEtaToQG.toAddMonoidHom) :=
          (Category.assoc _ _ _).symm
        have h4 := (ConcreteCategory.congr_hom hcomp v).symm.trans h1
        change qgToPairAdd (stalkEtaToQG
          ((TopCat.Presheaf.germ (abStructSheaf schX).obj W etaX hetaW ≫
            (stalkAbToCR schX etaX).hom) v)) = 0 at h4
        rw [h2] at h4
        exact h4
      exact qgauss_ext (congrArg Prod.fst h3) (congrArg Prod.snd h3)
    let _ : Algebra GaussianInt (specSheafZI.obj.obj (op W)) :=
      StructureSheaf.openAlgebra GaussianInt (op W)
    have hLoc : IsLocalization.Away (ziHom n) (specSheafZI.obj.obj (op W)) :=
      StructureSheaf.IsLocalization.to_basicOpen GaussianInt (ziHom n)
    let vR : specSheafZI.obj.obj (op W) := v
    obtain ⟨⟨z, sPow⟩, hmk⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers (ziHom n)) vR
    dsimp only at hmk
    have halg : ∀ a : GaussianInt,
        stalkEtaToQG (TopCat.Presheaf.germ (C := CommRingCat.{0}) schX.presheaf W etaX hetaW
          (toOpenZI W a)) = ziToQG a := fun a =>
      (congrArg stalkEtaToQG (germ_toOpenZI W etaPrime hetaW a)).trans
        (IsLocalization.lift_eq (M := etaPrime.asIdeal.primeCompl) _ a)
    have hz_eq : ziToQG z = 0 := by
      have hmul : toOpenZI W sPow.1 * vR = toOpenZI W z := by
        rw [← hmk]
        exact IsLocalization.mk'_spec' (specSheafZI.obj.obj (op W)) z sPow
      let gHom : (specSheafZI.obj.obj (op W) : Type) →+* QGauss :=
        stalkEtaToQG.comp (TopCat.Presheaf.germ (C := CommRingCat.{0})
          specSheafZI.obj W etaPrime hetaW).hom
      have hmap := (map_mul gHom (toOpenZI W sPow.1) vR).symm.trans (congrArg gHom hmul)
      have hvz : gHom vR = 0 := hcr_zero
      have hgz : gHom (toOpenZI W z) = ziToQG z := halg z
      rw [hvz, mul_zero, hgz] at hmap
      exact hmap.symm
    have hz0 : z = 0 := ziToQG_injective (hz_eq.trans (map_zero ziToQG).symm)
    have hv0 : vR = 0 := by
      rw [← hmk, hz0, IsLocalization.mk'_zero]
    rw [← hv_germ]
    exact (congrArg (TopCat.Presheaf.germ F.obj V (morI.base y0) hqB) hv0).trans (map_zero _)
  have hgerm_zero : TopCat.Presheaf.Γgerm G.obj y0 s = 0 := by
    have h1 := congrArg (sheafStalkPullbackFrom morI.base F y0) hq5_zero
    rw [map_zero] at h1
    have h2 := ConcreteCategory.congr_hom (sheafStalkPullbackTo_comp_from morI.base F y0)
      (TopCat.Presheaf.Γgerm G.obj y0 s)
    exact h2.symm.trans h1
  refine TopCat.Presheaf.section_ext G ⊤ s 0 fun y hy => ?_
  obtain rfl := y0_unique y
  exact hgerm_zero.trans (map_zero _).symm

def ptX'1 : schX'.toPresheafedSpace.carrier :=
  PrimeSpectrum.comap (RingHom.fst (ZMod 5) (ZMod 5)) ⟨⊥, Ideal.isPrime_bot⟩

def ptX'2 : schX'.toPresheafedSpace.carrier :=
  PrimeSpectrum.comap (RingHom.snd (ZMod 5) (ZMod 5)) ⟨⊥, Ideal.isPrime_bot⟩

def openU1 : Opens schX'.toPresheafedSpace.carrier :=
  PrimeSpectrum.basicOpen ((1, 0) : ZMod 5 × ZMod 5)

def openU2 : Opens schX'.toPresheafedSpace.carrier :=
  PrimeSpectrum.basicOpen ((0, 1) : ZMod 5 × ZMod 5)

lemma openU_cover : openU1 ⊔ openU2 = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  by_contra hnot
  have h1 : ((1, 0) : ZMod 5 × ZMod 5) ∈ x.asIdeal :=
    Classical.not_not.mp fun h => hnot (Or.inl h)
  have h2 : ((0, 1) : ZMod 5 × ZMod 5) ∈ x.asIdeal :=
    Classical.not_not.mp fun h => hnot (Or.inr h)
  have hone : ((1, 1) : ZMod 5 × ZMod 5) ∈ x.asIdeal := by
    simpa using x.asIdeal.add_mem h1 h2
  exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem x.asIdeal hone isUnit_one)

lemma openU_disj : openU1 ⊓ openU2 = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨h1, h2⟩
  have hprod : ((1, 0) : ZMod 5 × ZMod 5) * (0, 1) ∉ x.asIdeal :=
    x.isPrime.mul_notMem h1 h2
  have hzero : ((1, 0) : ZMod 5 × ZMod 5) * (0, 1) = 0 := by ext <;> simp
  rw [hzero] at hprod
  exact hprod x.asIdeal.zero_mem

lemma ptX'1_mem_U1 : ptX'1 ∈ openU1 := by
  change (1 : ZMod 5) ∉ (⊥ : Ideal (ZMod 5))
  rw [Ideal.mem_bot]; exact one_ne_zero

lemma ptX'2_mem_U2 : ptX'2 ∈ openU2 := by
  change (1 : ZMod 5) ∉ (⊥ : Ideal (ZMod 5))
  rw [Ideal.mem_bot]; exact one_ne_zero

lemma toStalk_gaussianInt_injective (p : PrimeSpectrum GaussianInt) :
    Function.Injective
      (algebraMap GaussianInt
        (TopCat.Presheaf.stalk (C := CommRingCat.{0}) specSheafZI.obj p)) :=
  IsLocalization.injective _ p.asIdeal.primeCompl_le_nonZeroDivisors

lemma rhs_contains_z4 :
    ∃ ψ : (Fin 4 → ℤ) →+
        (((TopCat.Sheaf.pushforward Ab.{0} morF'.base).obj
          ((TopCat.Sheaf.pullback Ab.{0} morI'.base).obj
            (abStructSheaf schX))).obj.obj (op ⊤) : Type),
      Function.Injective ψ := by
  let H : AbSheaf schX' := (TopCat.Sheaf.pullback Ab.{0} morI'.base).obj (abStructSheaf schX)
  let toTop : GaussianInt →+* (schX.presheaf.obj (op ⊤) : Type) := toOpenZI ⊤
  let unitTop : (abStructSheaf schX).obj.obj (op ⊤) ⟶ H.obj.obj (op ⊤) :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction Ab.{0} morI'.base).unit.app
      (abStructSheaf schX)).1.app (op ⊤)
  let pullZI : GaussianInt →+ (H.obj.obj (op ⊤) : Type) :=
    unitTop.hom.comp toTop.toAddMonoidHom
  let ev (x : schX'.toPresheafedSpace.carrier) :
      (H.obj.obj (op ⊤) : Type) →+
        (TopCat.Presheaf.stalk (C := Ab.{0}) (abStructSheaf schX).obj (morI'.base x) : Type) :=
    (TopCat.Presheaf.Γgerm H.obj x ≫ sheafStalkPullbackTo morI'.base (abStructSheaf schX) x).hom
  have hev_pull : ∀ (x : schX'.toPresheafedSpace.carrier) (z : GaussianInt),
      ev x (pullZI z) =
        TopCat.Presheaf.Γgerm (abStructSheaf schX).obj (morI'.base x) (toTop z) := fun x z =>
    ConcreteCategory.congr_hom
      (unit_germ_sheafStalkPullbackTo morI'.base (abStructSheaf schX) ⊤ x trivial) (toTop z)
  let fam : Bool → Opens schX'.toPresheafedSpace.carrier := fun b => cond b openU1 openU2
  have hsup : iSup fam = ⊤ := by
    rw [← openU_cover]
    exact le_antisymm
      (iSup_le fun b => by cases b <;> simp [fam, le_sup_left, le_sup_right])
      (sup_le (le_iSup fam true) (le_iSup fam false))
  have hbot_sub : Subsingleton (H.obj.obj (op ⊥)) := by
    have hterm : IsTerminal (H.obj.obj (op ⊥)) :=
      TopCat.Sheaf.isTerminalOfEmpty H
    refine ⟨fun a b => ?_⟩
    have h := ConcreteCategory.congr_hom
      (hterm.hom_ext (AddCommGrpCat.ofHom (zmultiplesHom (H.obj.obj (op ⊥)) a))
        (AddCommGrpCat.ofHom (zmultiplesHom (H.obj.obj (op ⊥)) b))) (1 : ℤ)
    simpa using h
  have hglue : ∀ (z₁ z₂ : GaussianInt),
      ∃! s : H.obj.obj (op ⊤),
        H.obj.map (homOfLE (le_top : openU1 ≤ ⊤)).op s =
          H.obj.map (homOfLE (le_top : openU1 ≤ ⊤)).op (pullZI z₁) ∧
        H.obj.map (homOfLE (le_top : openU2 ≤ ⊤)).op s =
          H.obj.map (homOfLE (le_top : openU2 ≤ ⊤)).op (pullZI z₂) := by
    intro z₁ z₂
    let sf : ∀ b : Bool, H.obj.obj (op (fam b)) := fun b =>
      match b with
      | true => H.obj.map (homOfLE (le_top : openU1 ≤ ⊤)).op (pullZI z₁)
      | false => H.obj.map (homOfLE (le_top : openU2 ≤ ⊤)).op (pullZI z₂)
    have hcompat : TopCat.Presheaf.IsCompatible H.obj fam sf := by
      intro b₁ b₂
      cases b₁ <;> cases b₂
      · rfl
      · have he : fam false ⊓ fam true = ⊥ := by
          change openU2 ⊓ openU1 = ⊥; rw [inf_comm]; exact openU_disj
        let eIso : H.obj.obj (op (fam false ⊓ fam true)) ≅ H.obj.obj (op ⊥) :=
          H.obj.mapIso (eqToIso he.symm).op
        exact eIso.addCommGroupIsoToAddEquiv.injective (Subsingleton.elim _ _)
      · have he : fam true ⊓ fam false = ⊥ := openU_disj
        let eIso : H.obj.obj (op (fam true ⊓ fam false)) ≅ H.obj.obj (op ⊥) :=
          H.obj.mapIso (eqToIso he.symm).op
        exact eIso.addCommGroupIsoToAddEquiv.injective (Subsingleton.elim _ _)
      · rfl
    obtain ⟨s₀, hs₀, huniq⟩ := TopCat.Sheaf.existsUnique_gluing' H fam ⊤
      (fun _ => homOfLE le_top) hsup.ge sf hcompat
    refine ⟨s₀, ⟨hs₀ true, hs₀ false⟩, fun s' ⟨h1, h2⟩ => huniq s' fun b => ?_⟩
    cases b
    · exact h2
    · exact h1
  let pairFn (z₁ z₂ : GaussianInt) : H.obj.obj (op ⊤) := (hglue z₁ z₂).choose
  have hpair1 : ∀ z₁ z₂, H.obj.map (homOfLE (le_top : openU1 ≤ ⊤)).op (pairFn z₁ z₂) =
      H.obj.map (homOfLE (le_top : openU1 ≤ ⊤)).op (pullZI z₁) :=
    fun z₁ z₂ => (hglue z₁ z₂).choose_spec.1.1
  have hpair2 : ∀ z₁ z₂, H.obj.map (homOfLE (le_top : openU2 ≤ ⊤)).op (pairFn z₁ z₂) =
      H.obj.map (homOfLE (le_top : openU2 ≤ ⊤)).op (pullZI z₂) :=
    fun z₁ z₂ => (hglue z₁ z₂).choose_spec.1.2
  let ψ : (Fin 4 → ℤ) →+ (H.obj.obj (op ⊤) : Type) :=
    { toFun := fun v => pairFn ⟨v 0, v 1⟩ ⟨v 2, v 3⟩
      map_zero' := ((hglue 0 0).choose_spec.2 0 ⟨by simp, by simp⟩).symm
      map_add' := fun v w =>
        ((hglue (⟨v 0, v 1⟩ + ⟨w 0, w 1⟩) (⟨v 2, v 3⟩ + ⟨w 2, w 3⟩)).choose_spec.2
          (pairFn ⟨v 0, v 1⟩ ⟨v 2, v 3⟩ + pairFn ⟨w 0, w 1⟩ ⟨w 2, w 3⟩)
          ⟨by rw [map_add, hpair1, hpair1, map_add, map_add],
           by rw [map_add, hpair2, hpair2, map_add, map_add]⟩).symm }
  refine ⟨ψ, fun v w hvw => ?_⟩
  have hdiff : ψ (v - w) = 0 := by rw [map_sub, sub_eq_zero]; exact hvw
  have hgerm_inj : ∀ (p : PrimeSpectrum GaussianInt) (z : GaussianInt),
      TopCat.Presheaf.Γgerm (abStructSheaf schX).obj p (toTop z) = 0 → z = 0 := by
    intro p z hz
    have h1 := congrArg (stalkAbToCR schX p).hom hz
    rw [map_zero] at h1
    have h2 := (ConcreteCategory.congr_hom (germ_stalkAbToCR schX ⊤ p trivial) (toTop z)).symm.trans
      h1
    have h3 : algebraMap GaussianInt
        (TopCat.Presheaf.stalk (C := CommRingCat.{0}) specSheafZI.obj p) z = 0 := by
      rw [← germ_toOpenZI ⊤ p trivial z]; exact h2
    exact toStalk_gaussianInt_injective p (h3.trans (map_zero _).symm)
  let d := v - w
  have hd1 : (⟨d 0, d 1⟩ : GaussianInt) = 0 := by
    apply hgerm_inj (morI'.base ptX'1)
    rw [← hev_pull ptX'1]
    have hres : TopCat.Presheaf.Γgerm H.obj ptX'1 (pairFn ⟨d 0, d 1⟩ ⟨d 2, d 3⟩) =
        TopCat.Presheaf.Γgerm H.obj ptX'1 (pullZI ⟨d 0, d 1⟩) := by
      have hg1 := TopCat.Presheaf.germ_res_apply H.obj (homOfLE (le_top : openU1 ≤ ⊤))
        ptX'1 ptX'1_mem_U1 (pairFn ⟨d 0, d 1⟩ ⟨d 2, d 3⟩)
      have hg2 := TopCat.Presheaf.germ_res_apply H.obj (homOfLE (le_top : openU1 ≤ ⊤))
        ptX'1 ptX'1_mem_U1 (pullZI ⟨d 0, d 1⟩)
      exact hg1.symm.trans ((congrArg _ (hpair1 _ _)).trans hg2)
    have hev_eq : ev ptX'1 (ψ d) = ev ptX'1 (pullZI ⟨d 0, d 1⟩) :=
      congrArg (sheafStalkPullbackTo morI'.base (abStructSheaf schX) ptX'1) hres
    rw [← hev_eq, hdiff, map_zero]
  have hd2 : (⟨d 2, d 3⟩ : GaussianInt) = 0 := by
    apply hgerm_inj (morI'.base ptX'2)
    rw [← hev_pull ptX'2]
    have hres : TopCat.Presheaf.Γgerm H.obj ptX'2 (pairFn ⟨d 0, d 1⟩ ⟨d 2, d 3⟩) =
        TopCat.Presheaf.Γgerm H.obj ptX'2 (pullZI ⟨d 2, d 3⟩) := by
      have hg1 := TopCat.Presheaf.germ_res_apply H.obj (homOfLE (le_top : openU2 ≤ ⊤))
        ptX'2 ptX'2_mem_U2 (pairFn ⟨d 0, d 1⟩ ⟨d 2, d 3⟩)
      have hg2 := TopCat.Presheaf.germ_res_apply H.obj (homOfLE (le_top : openU2 ≤ ⊤))
        ptX'2 ptX'2_mem_U2 (pullZI ⟨d 2, d 3⟩)
      exact hg1.symm.trans ((congrArg _ (hpair2 _ _)).trans hg2)
    have hev_eq : ev ptX'2 (ψ d) = ev ptX'2 (pullZI ⟨d 2, d 3⟩) :=
      congrArg (sheafStalkPullbackTo morI'.base (abStructSheaf schX) ptX'2) hres
    rw [← hev_eq, hdiff, map_zero]
  ext j
  have hdj : d j = 0 := by
    fin_cases j
    · exact congrArg Zsqrtd.re hd1
    · exact congrArg Zsqrtd.im hd1
    · exact congrArg Zsqrtd.re hd2
    · exact congrArg Zsqrtd.im hd2
  exact sub_eq_zero.mp hdj

lemma no_injective_z4_to_rat_pair (θ : (Fin 4 → ℤ) →+ ℚ × ℚ) : ¬ Function.Injective θ := by
  intro hinj
  let Φ : (Fin 4 → ℚ) →ₗ[ℚ] ℚ × ℚ :=
    { toFun := fun v => ∑ j : Fin 4, v j • θ (Pi.single j 1)
      map_add' := fun _ _ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, ← Finset.smul_sum] }
  have hΦ_int : ∀ w : Fin 4 → ℤ, Φ (fun j => (w j : ℚ)) = θ w := by
    intro w
    have hw : w = ∑ j : Fin 4, w j • (Pi.single j 1 : Fin 4 → ℤ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw]
    rw [map_sum θ (fun j : Fin 4 => w j • (Pi.single j 1 : Fin 4 → ℤ)) Finset.univ]
    change ∑ j : Fin 4, (w j : ℚ) • θ (Pi.single j 1) =
      ∑ j : Fin 4, θ (w j • (Pi.single j 1 : Fin 4 → ℤ))
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul θ]
    let p : ℚ × ℚ := θ (Pi.single j 1)
    exact Prod.ext (zsmul_eq_mul p.1 (w j)).symm (zsmul_eq_mul p.2 (w j)).symm
  have hnot_inj : ¬ Function.Injective Φ := by
    intro hΦ
    have hle := LinearMap.finrank_le_finrank_of_injective hΦ
    have h4 : Module.finrank ℚ (Fin 4 → ℚ) = 4 := Module.finrank_fin_fun ℚ
    have h2 : Module.finrank ℚ (ℚ × ℚ) = 2 := by simp
    omega
  have hex : ∃ v : Fin 4 → ℚ, v ≠ 0 ∧ Φ v = 0 := by
    by_contra hall
    push Not at hall
    refine hnot_inj fun u₁ u₂ hu => ?_
    by_contra hne
    exact hall (u₁ - u₂) (sub_ne_zero.mpr hne) (by rw [map_sub, hu, sub_self])
  obtain ⟨v, hv_ne, hv0⟩ := hex
  let D : ℕ := ∏ j : Fin 4, (v j).den
  have hD_pos : 0 < D := Finset.prod_pos fun j _ => (v j).pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos)
  let w : Fin 4 → ℤ := fun j =>
    (v j).num * ((∏ k ∈ Finset.univ.erase j, (v k).den : ℕ) : ℤ)
  have hw_cast : (fun j : Fin 4 => (w j : ℚ)) = (D : ℚ) • v := by
    ext j
    have hprod : ((v j).den : ℚ) *
        ((∏ k ∈ Finset.univ.erase j, (v k).den : ℕ) : ℚ) = (D : ℚ) := by
      exact_mod_cast Finset.mul_prod_erase Finset.univ (fun k : Fin 4 => (v k).den)
        (Finset.mem_univ j)
    have hdv : ((v j).num : ℚ) = v j * ((v j).den : ℚ) := (Rat.mul_den_eq_num (v j)).symm
    simp only [w, Int.cast_mul, Int.cast_natCast, Pi.smul_apply, smul_eq_mul]
    rw [hdv, mul_assoc, hprod, mul_comm]
  have hθw : θ w = 0 := by
    rw [← hΦ_int w, hw_cast, map_smul, hv0, smul_zero]
  have hw0 : w = 0 := hinj (hθw.trans (map_zero θ).symm)
  apply hv_ne
  ext j
  have := congrFun hw_cast j
  rw [hw0] at this
  simp only [Pi.zero_apply, Int.cast_zero, Pi.smul_apply, smul_eq_mul] at this
  exact (mul_eq_zero.mp this.symm).resolve_left hD_ne

theorem disproof : ¬ (type_of% @OMA.S_mo_222290.main) := by
  intro hmain
  let hDX : HasDerivedCategory.{1} (AbSheaf schX) := HasDerivedCategory.standard _
  let hDY : HasDerivedCategory.{1} (AbSheaf schY) := HasDerivedCategory.standard _
  let hDY' : HasDerivedCategory.{1} (AbSheaf schY') := HasDerivedCategory.standard _
  let hDX' : HasDerivedCategory.{1} (AbSheaf schX') := HasDerivedCategory.standard _
  obtain ⟨eD⟩ := @hmain schX schY schY' schX' _ _ _ _ _ _ _ _ hDX hDY hDY' hDX'
    morF _ _ morI _ morF' morI' scheme_isPullback
  obtain ⟨eRF_L⟩ := homologyZeroRightDerivedPlusSingleIso
    (TopCat.Sheaf.pushforward Ab.{0} morF.base) (abStructSheaf schX)
  obtain ⟨eRHS⟩ := homologyZeroRightDerivedPlusSingleIso
    (TopCat.Sheaf.pushforward Ab.{0} morF'.base)
    ((TopCat.Sheaf.pullback Ab.{0} morI'.base).obj (abStructSheaf schX))
  let eLHS := homologyZeroMapDerivedIso (TopCat.Sheaf.pullback Ab.{0} morI.base) _ ≪≫
    (TopCat.Sheaf.pullback Ab.{0} morI.base).mapIso eRF_L
  let eSheaf := eLHS.symm ≪≫ (DerivedCategory.homologyFunctor (AbSheaf schY') 0).mapIso eD ≪≫ eRHS
  let eSec :
      (((TopCat.Sheaf.pullback Ab.{0} morI.base).obj
        ((TopCat.Sheaf.pushforward Ab.{0} morF.base).obj
          (abStructSheaf schX))).obj.obj (op ⊤)) ≅
      (((TopCat.Sheaf.pushforward Ab.{0} morF'.base).obj
        ((TopCat.Sheaf.pullback Ab.{0} morI'.base).obj
          (abStructSheaf schX))).obj.obj (op ⊤)) :=
    ((TopCat.Sheaf.forget Ab.{0} schY'.toPresheafedSpace.carrier).mapIso eSheaf).app (op ⊤)
  obtain ⟨φ, hφ⟩ := lhs_embeds_in_rat_pair
  obtain ⟨ψ, hψ⟩ := rhs_contains_z4
  let θ : (Fin 4 → ℤ) →+ ℚ × ℚ := φ.comp (eSec.inv.hom.comp ψ)
  have hθ : Function.Injective θ :=
    hφ.comp (eSec.addCommGroupIsoToAddEquiv.symm.injective.comp hψ)
  exact no_injective_z4_to_rat_pair θ hθ

end

end Mo222290

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_222290.main) := Mo222290.disproof
