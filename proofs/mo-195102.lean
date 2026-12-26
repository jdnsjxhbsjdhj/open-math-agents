import OMAStatements.S_mo_195102
import Mathlib.Algebra.Category.Grp.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.LinearAlgebra.FreeModule.PID

open _root_.PrimeSpectrum renaming basicOpen → bOp, isBasis_basic_opens → bBs,
  zeroLocus_subset_zeroLocus_iff → zSb
open CommRingCat renaming of → cOf
open _root_ renaming DerivedCategory → dCt, CochainComplex → cCh,
  HomologicalComplex → hCx0
open CategoryTheory renaming shiftFunctor → shF, shiftFunctorZero → shZ,
  shiftFunctorAdd → shd, shiftFunctorAdd' → shA
open DerivedCategory renaming singleFunctor → dSg, Q → dQ, homologyFunctor → dHm
open AlgebraicGeometry renaming modulesSpecToSheaf → mSS
open AlgebraicGeometry.Scheme.Modules renaming restrictFunctor → sRf, pushforward → sPf,
  fromTildeΓ → fTG
open AlgebraicGeometry.tilde renaming toOpen → tOp, toOpen_res → tOR
open AlgebraicGeometry.IsOpenImmersion renaming isoOfRangeEq → iRE,
  isoOfRangeEq_inv_fac → iRI, isoOfRangeEq_hom_fac → iRH
open _root_.SheafOfModules renaming unit → sUn, isFinitePresentation → iFP,
  IsFinitePresentation → IFP, QuasicoherentData → QcD
open _root_.SheafOfModules.Hom renaming ext → sEx
open _root_.PresheafOfModules.Hom renaming ext → pEx
open MvPolynomial renaming X → mvX, C → mvC, monomial → mvM, isHomogeneous_X → mvHX,
  isHomogeneous_C → mvHC, isHomogeneous_monomial → mvHM, homogeneousSubmodule → hSb,
  gradedAlgebra → grA
open Polynomial renaming X → pX, C → pC
open HomogeneousLocalization renaming awayMap → awM, fromZeroRingHom → fZR,
  NumDenSameDeg → NDS
open IsLocalizedModule renaming mk' → lMk, mk'_surjective → lSj, mk'_cancel' → lCn,
  mk'_eq_iff → lEI, mk'_eq_mk'_iff → lEM, mk'_eq_zero' → lE0
open DirectSum renaming decompose_of_mem_same → dSm, decompose_of_mem_ne → dNe
open ModuleCat renaming of → mOf, ofHom → mHm, restrictScalars → rSc, hom_ext → mEx
open LinearMap renaming ext → lEx
open Subtype renaming ext → sEt
open Submonoid renaming powers → sPw
open Function renaming Injective → fIn, Surjective → fSj, Bijective → fBj
open CategoryTheory.Category renaming assoc → cAs, id_comp → idC, comp_id → cId
open CategoryTheory.Limits renaming IsZero → IsZ, HasZeroObject → HZO,
  HasZeroMorphisms → HZM
open CategoryTheory.Pretriangulated.Triangle renaming mk → tMk
open CategoryTheory.ShortComplex renaming mk → sMk, ShortExact → SEx
open CategoryTheory.ObjectProperty renaming FullSubcategory → FSub, homMk → oHM
open CochainComplex renaming mappingCone → mCn
open ComplexShape renaming up → cUp
open _root_ renaming inf_le_left → ilL, inf_le_right → ilR, inf_le_inf_left → iiL,
  neg_add_cancel → naC, add_neg_cancel → anC
open CategoryTheory renaming homOfLE → hLE
open OMA.S_mo_195102 renaming ProjectiveLine → pLn, stdOpen → sOp
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Pretriangulated TopologicalSpace Opposite
namespace S1
universe u
section GodementAndFlasque
variable {X : Scheme.{u}}
def Flq (M : X.Modules) : Prop := ∀ {U V : X.Opens} (h : V ≤ U), fSj (M.presheaf.map (hLE h).op)
abbrev crToAdd : CommRingCat.{u} ⥤ AddCommGrpCat.{u} :=
  forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat
lemma mHNat {M N : X.Modules} (φ : M ⟶ N) {U V : X.Opens} (h : V ≤ U) (m : Γ(M, U)) :
    (φ.app V).hom (M.presheaf.map (hLE h).op m) = N.presheaf.map (hLE h).op ((φ.app U).hom m) :=
  congrArg (fun q => q.hom m) (((Scheme.Modules.toPresheaf X).map φ).naturality (hLE h).op)
lemma rMpCmp {U V W : X.Opens} (h₁ : W ≤ V) (h₂ : V ≤ U) (r : Γ(X, U)) :
    X.presheaf.map (hLE h₁).op (X.presheaf.map (hLE h₂).op r) =
      X.presheaf.map (hLE (h₁.trans h₂)).op r := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
lemma mMpCmp (M : X.Modules) {U V W : X.Opens} (h₁ : W ≤ V) (h₂ : V ≤ U) (m : Γ(M, U)) :
    M.presheaf.map (hLE h₁).op (M.presheaf.map (hLE h₂).op m) =
      M.presheaf.map (hLE (h₁.trans h₂)).op m := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
abbrev rAddPsh (X : Scheme.{u}) : TopCat.Presheaf AddCommGrpCat.{u} X := X.presheaf ⋙ crToAdd
def stSmS (M : X.Modules) (x : X) (V : X.Opens) (hxV : x ∈ V) (mV : Γ(M, V)) :
    (rAddPsh X).stalk x ⟶ M.presheaf.stalk x :=
  colimit.desc ((OpenNhds.inclusion x).op ⋙ rAddPsh X)
    { pt := M.presheaf.stalk x
      ι :=
        { app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.mk'
            (fun (rU : Γ(X, (unop U).1)) =>
              (M.presheaf.germ ((unop U).1 ⊓ V) x ⟨(unop U).2, hxV⟩).hom
                (X.presheaf.map (hLE (ilL : (unop U).1 ⊓ V ≤ (unop U).1)).op rU •
                  M.presheaf.map (hLE (ilR : (unop U).1 ⊓ V ≤ V)).op mV))
            (fun (r₁ r₂ : Γ(X, (unop U).1)) => by
              let W : X.Opens := (unop U).1
              let ρ := X.presheaf.map (hLE (ilL : W ⊓ V ≤ W)).op
              let μ := M.presheaf.map (hLE (ilR : W ⊓ V ≤ V)).op mV
              change (M.presheaf.germ (W ⊓ V) x ⟨(unop U).2, hxV⟩).hom (ρ (r₁ + r₂) • μ) =
                (M.presheaf.germ (W ⊓ V) x ⟨(unop U).2, hxV⟩).hom (ρ r₁ • μ) +
                  (M.presheaf.germ (W ⊓ V) x ⟨(unop U).2, hxV⟩).hom (ρ r₂ • μ)
              rw [show ρ (r₁ + r₂) = ρ r₁ + ρ r₂ from map_add ρ.hom r₁ r₂, add_smul, map_add]))
          naturality := fun {U₁ U₂} i => by
            ext (rU : Γ(X, (unop U₁).1))
            let W₁ : X.Opens := (unop U₁).1
            let W₂ : X.Opens := (unop U₂).1
            have hi : W₂ ≤ W₁ := leOfHom i.unop
            have hle : W₂ ⊓ V ≤ W₁ ⊓ V := inf_le_inf_right V hi
            change (M.presheaf.germ (W₂ ⊓ V) x ⟨(unop U₂).2, hxV⟩).hom
              (X.presheaf.map (hLE (ilL : W₂ ⊓ V ≤ W₂)).op (X.presheaf.map (hLE hi).op rU) •
                M.presheaf.map (hLE (ilR : W₂ ⊓ V ≤ V)).op mV) =
              (M.presheaf.germ (W₁ ⊓ V) x ⟨(unop U₁).2, hxV⟩).hom
                (X.presheaf.map (hLE (ilL : W₁ ⊓ V ≤ W₁)).op rU •
                  M.presheaf.map (hLE (ilR : W₁ ⊓ V ≤ V)).op mV)
            rw [rMpCmp (ilL : W₂ ⊓ V ≤ W₂) hi rU, ← rMpCmp hle (ilL : W₁ ⊓ V ≤ W₁) rU,
              ← mMpCmp M hle (ilR : W₁ ⊓ V ≤ V) mV,
              ← Scheme.Modules.map_smul]
            exact M.presheaf.germ_res_apply (hLE hle) x ⟨(unop U₂).2, hxV⟩ _ } }
def rStAdd (X : Scheme.{u}) (x : X) : X.presheaf.stalk x →+ (rAddPsh X).stalk x :=
  (preservesColimitIso crToAdd ((OpenNhds.inclusion x).op ⋙ X.presheaf)).hom.hom
lemma rStA_g (x : X) (U : X.Opens) (hxU : x ∈ U) (rU : Γ(X, U)) :
    rStAdd X x ((X.presheaf.germ U x hxU).hom rU) = ((rAddPsh X).germ U x hxU).hom rU := by
  let e := preservesColimitIso crToAdd ((OpenNhds.inclusion x).op ⋙ X.presheaf)
  have h := ι_preservesColimitIso_inv crToAdd
    ((OpenNhds.inclusion x).op ⋙ X.presheaf) (op (⟨U, hxU⟩ : OpenNhds x))
  have h' : crToAdd.map (colimit.ι ((OpenNhds.inclusion x).op ⋙ X.presheaf)
      (op (⟨U, hxU⟩ : OpenNhds x))) ≫ e.hom =
      colimit.ι (((OpenNhds.inclusion x).op ⋙ X.presheaf) ⋙ crToAdd)
        (op (⟨U, hxU⟩ : OpenNhds x)) := by
    rw [← h, cAs, e.inv_hom_id, cId]
  exact congrArg (fun q => q.hom rU) h'
lemma stSmS_g (M : X.Modules) (x : X) (U : X.Opens) (hxU : x ∈ U) (rU : Γ(X, U))
    (V : X.Opens) (hxV : x ∈ V) (mV : Γ(M, V)) :
    (stSmS M x V hxV mV).hom (rStAdd X x ((X.presheaf.germ U x hxU).hom rU)) =
      (M.presheaf.germ (U ⊓ V) x ⟨hxU, hxV⟩).hom (X.presheaf.map (hLE (ilL : U ⊓ V ≤ U)).op rU •
          M.presheaf.map (hLE (ilR : U ⊓ V ≤ V)).op mV) := by
  rw [rStA_g]
  unfold stSmS
  exact ConcreteCategory.congr_hom (colimit.ι_desc (F := (OpenNhds.inclusion x).op ⋙ rAddPsh X) _
      (op (⟨U, hxU⟩ : OpenNhds x))) rU
lemma stSmS_a (M : X.Modules) (x : X) (V : X.Opens) (hxV : x ∈ V)
    (m₁ m₂ : Γ(M, V)) (r : X.presheaf.stalk x) :
    (stSmS M x V hxV (m₁ + m₂)).hom (rStAdd X x r) = (stSmS M x V hxV m₁).hom (rStAdd X x r) +
        (stSmS M x V hxV m₂).hom (rStAdd X x r) := by
  obtain ⟨U, hxU, rU, rfl⟩ := X.presheaf.exists_germ_eq r
  change (stSmS M x V hxV (m₁ + m₂)).hom
      (rStAdd X x ((X.presheaf.germ U x hxU).hom rU)) =
    (stSmS M x V hxV m₁).hom (rStAdd X x ((X.presheaf.germ U x hxU).hom rU)) +
      (stSmS M x V hxV m₂).hom (rStAdd X x ((X.presheaf.germ U x hxU).hom rU))
  rw [stSmS_g, stSmS_g, stSmS_g]
  have hm : M.presheaf.map (hLE (ilR : U ⊓ V ≤ V)).op (m₁ + m₂) =
      M.presheaf.map (hLE (ilR : U ⊓ V ≤ V)).op m₁ +
        M.presheaf.map (hLE (ilR : U ⊓ V ≤ V)).op m₂ :=
    map_add (M.presheaf.map (hLE (ilR : U ⊓ V ≤ V)).op).hom m₁ m₂
  rw [hm, smul_add, map_add]
def stSm (M : X.Modules) (x : X) (r : X.presheaf.stalk x) :
    M.presheaf.stalk x ⟶ M.presheaf.stalk x :=
  colimit.desc ((OpenNhds.inclusion x).op ⋙ M.presheaf)
    { pt := M.presheaf.stalk x
      ι :=
        { app := fun V => AddCommGrpCat.ofHom (AddMonoidHom.mk'
            (fun mV => (stSmS M x V.unop.1 V.unop.2 mV).hom (rStAdd X x r))
            (fun m₁ m₂ => stSmS_a M x V.unop.1 V.unop.2 m₁ m₂ r))
          naturality := fun {V₁ V₂} j => by
            obtain ⟨U, hxU, rU, rfl⟩ := X.presheaf.exists_germ_eq r
            ext mV
            let W₁ : X.Opens := (unop V₁).1
            let W₂ : X.Opens := (unop V₂).1
            have hj : W₂ ≤ W₁ := leOfHom j.unop
            have hle : U ⊓ W₂ ≤ U ⊓ W₁ := iiL U hj
            change (stSmS M x W₂ (unop V₂).2 (M.presheaf.map (hLE hj).op mV)).hom
                (rStAdd X x ((X.presheaf.germ U x hxU).hom rU)) =
              (stSmS M x W₁ (unop V₁).2 mV).hom (rStAdd X x ((X.presheaf.germ U x hxU).hom rU))
            refine (stSmS_g M x U hxU rU W₂ (unop V₂).2 _).trans
              (Eq.trans ?_ (stSmS_g M x U hxU rU W₁ (unop V₁).2 mV).symm)
            rw [mMpCmp M (ilR : U ⊓ W₂ ≤ W₂) hj mV, ← mMpCmp M hle (ilR : U ⊓ W₁ ≤ W₁) mV,
              ← rMpCmp hle (ilL : U ⊓ W₁ ≤ U) rU,
              ← Scheme.Modules.map_smul]
            exact M.presheaf.germ_res_apply (hLE hle) x ⟨hxU, (unop V₂).2⟩ _ } }
lemma stSm_g (M : X.Modules) (x : X) (U : X.Opens) (hxU : x ∈ U) (rU : Γ(X, U)) (mU : Γ(M, U)) :
    (stSm M x ((X.presheaf.germ U x hxU).hom rU)).hom ((M.presheaf.germ U x hxU).hom mU) =
      (M.presheaf.germ U x hxU).hom (rU • mU) := by
  have h0 : (stSm M x ((X.presheaf.germ U x hxU).hom rU)).hom ((M.presheaf.germ U x hxU).hom mU) =
      (stSmS M x U hxU mU).hom (rStAdd X x ((X.presheaf.germ U x hxU).hom rU)) := by
    unfold stSm
    exact ConcreteCategory.congr_hom
      (colimit.ι_desc (F := (OpenNhds.inclusion x).op ⋙ M.presheaf) _
        (op (⟨U, hxU⟩ : OpenNhds x))) mU
  refine h0.trans ?_
  rw [stSmS_g]
  have hle : U ≤ U ⊓ U := le_inf le_rfl le_rfl
  rw [← M.presheaf.germ_res_apply (hLE hle) x hxU, Scheme.Modules.map_smul,
    rMpCmp hle ilL rU, mMpCmp M hle ilR mU]
  have hr : X.presheaf.map (hLE (le_rfl : U ≤ U)).op rU = rU := by
    change X.presheaf.map (𝟙 (op U)) rU = rU; rw [X.presheaf.map_id]; rfl
  have hm : M.presheaf.map (hLE (le_rfl : U ≤ U)).op mU = mU := by
    change M.presheaf.map (𝟙 (op U)) mU = mU; rw [M.presheaf.map_id]; rfl
  rw [hr, hm]
lemma stSm_al (M : X.Modules) (x : X) (r₁ r₂ : X.presheaf.stalk x) (m : M.presheaf.stalk x) :
    (stSm M x (r₁ + r₂)).hom m = (stSm M x r₁).hom m + (stSm M x r₂).hom m := by
  obtain ⟨V, hxV, mV, rfl⟩ := M.presheaf.exists_germ_eq m
  have h1 : ∀ r, (stSm M x r).hom ((M.presheaf.germ V x hxV).hom mV) =
      (stSmS M x V hxV mV).hom (rStAdd X x r) := fun r => by
    unfold stSm
    exact ConcreteCategory.congr_hom
      (colimit.ι_desc (F := (OpenNhds.inclusion x).op ⋙ M.presheaf) _
        (op (⟨V, hxV⟩ : OpenNhds x))) mV
  change (stSm M x (r₁ + r₂)).hom ((M.presheaf.germ V x hxV).hom mV) =
    (stSm M x r₁).hom ((M.presheaf.germ V x hxV).hom mV) +
      (stSm M x r₂).hom ((M.presheaf.germ V x hxV).hom mV)
  rw [h1, h1, h1, map_add, map_add]
lemma stSm_1 (M : X.Modules) (x : X) (m : M.presheaf.stalk x) :
    (stSm M x 1).hom m = m := by
  obtain ⟨V, hxV, mV, rfl⟩ := M.presheaf.exists_germ_eq m
  rw [show (1 : X.presheaf.stalk x) = (X.presheaf.germ V x hxV).hom 1 from
    (map_one (X.presheaf.germ V x hxV).hom).symm, stSm_g, one_smul]
lemma stSm_m (M : X.Modules) (x : X) (r s : X.presheaf.stalk x) (m : M.presheaf.stalk x) :
    (stSm M x (r * s)).hom m = (stSm M x r).hom ((stSm M x s).hom m) := by
  obtain ⟨U₁, hx₁, r₁, rfl⟩ := X.presheaf.exists_germ_eq r
  obtain ⟨U₂, hx₂, r₂, rfl⟩ := X.presheaf.exists_germ_eq s
  obtain ⟨U₃, hx₃, m₃, rfl⟩ := M.presheaf.exists_germ_eq m
  let W : X.Opens := U₁ ⊓ U₂ ⊓ U₃
  have hxW : x ∈ W := ⟨⟨hx₁, hx₂⟩, hx₃⟩
  rw [← X.presheaf.germ_res_apply (hLE (ilL.trans ilL : W ≤ U₁)) x hxW r₁,
    ← X.presheaf.germ_res_apply (hLE (ilL.trans ilR : W ≤ U₂)) x hxW r₂,
    ← M.presheaf.germ_res_apply (hLE (ilR : W ≤ U₃)) x hxW m₃,
    ← map_mul (X.presheaf.germ W x hxW).hom, stSm_g, stSm_g, stSm_g,
    mul_smul]
def mStMap {M N : X.Modules} (φ : M ⟶ N) (x : X) : M.presheaf.stalk x ⟶ N.presheaf.stalk x :=
  (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map ((Scheme.Modules.toPresheaf X).map φ)
lemma mStM_g {M N : X.Modules} (φ : M ⟶ N) (x : X) (U : X.Opens) (hxU : x ∈ U) (m : Γ(M, U)) :
    (mStMap φ x).hom ((M.presheaf.germ U x hxU).hom m) =
      (N.presheaf.germ U x hxU).hom ((φ.app U).hom m) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU ((Scheme.Modules.toPresheaf X).map φ) m
lemma stSm_n {M N : X.Modules} (φ : M ⟶ N) (x : X) (r : X.presheaf.stalk x)
    (m : M.presheaf.stalk x) :
    (mStMap φ x).hom ((stSm M x r).hom m) = (stSm N x r).hom ((mStMap φ x).hom m) := by
  obtain ⟨U, hxU, rU, rfl⟩ := X.presheaf.exists_germ_eq r
  obtain ⟨V, hxV, mV, rfl⟩ := M.presheaf.exists_germ_eq m
  let W : X.Opens := U ⊓ V
  have hxW : x ∈ W := ⟨hxU, hxV⟩
  rw [← X.presheaf.germ_res_apply (hLE (ilL : W ≤ U)) x hxW rU,
    ← M.presheaf.germ_res_apply (hLE (ilR : W ≤ V)) x hxW mV,
    stSm_g, mStM_g, mStM_g, stSm_g]
  exact congrArg (N.presheaf.germ W x hxW).hom (map_smul (φ.val.app (op W)).hom _ _)
lemma kerAppEx {S : ShortComplex X.Modules} (hS : S.Exact) [hf : Mono S.f]
    (W : X.Opens) (b : Γ(S.X₂, W)) (hb : (S.g.app W).hom b = 0) :
    ∃ a : Γ(S.X₁, W), (S.f.app W).hom a = b := by
  let ev := SheafOfModules.evaluation X.ringCatSheaf (op W)
  have hcomp0 : S.f.val.app (op W) ≫ S.g.val.app (op W) = 0 :=
    (ev.map_comp S.f S.g).symm.trans (congrArg ev.map S.zero)
  let S' : ShortComplex (SheafOfModules X.ringCatSheaf) := S
  have hS' : S'.Exact := hS
  have : Mono S'.f := hf
  let d : parallelPair S'.g 0 ⋙ ev ≅ parallelPair (ev.map S'.g) 0 :=
    parallelPair.ext (Iso.refl _) (Iso.refl _)
      (by change 𝟙 (ev.obj S'.X₂) ≫ ev.map S'.g = ev.map S'.g ≫ 𝟙 (ev.obj S'.X₃); simp)
      (by change 𝟙 (ev.obj S'.X₂) ≫ ev.map (0 : S'.X₂ ⟶ S'.X₃) =
        (0 : ev.obj S'.X₂ ⟶ ev.obj S'.X₃) ≫ 𝟙 (ev.obj S'.X₃)
          rw [idC, cId]; rfl)
  let lim1 := isLimitOfPreserves ev hS'.fIsKernel
  let lim2 : IsLimit ((Cone.postcompose d.hom).obj (ev.mapCone _)) :=
    (IsLimit.postcomposeHomEquiv d _).symm lim1
  let R := X.ringCatSheaf.obj.obj (op W)
  let b' : S.X₂.val.obj (op W) := b
  let kHom : mOf R R ⟶ S.X₂.val.obj (op W) := mHm
      { toFun := fun r => r • b'
        map_add' := fun r₁ r₂ => add_smul r₁ r₂ b'
        map_smul' := fun r₁ r₂ => mul_smul r₁ r₂ b' }
  have hk0 : kHom ≫ ev.map S.g = 0 := by
    apply mEx; apply lEx; intro r; change (S.g.val.app (op W)).hom (r • b') = 0
    rw [map_smul, show (S.g.val.app (op W)).hom b' = 0 from hb, smul_zero]
  let l : mOf R R ⟶ S.X₁.val.obj (op W) := lim2.lift (KernelFork.ofι kHom hk0)
  refine ⟨l.hom (1 : R), ?_⟩
  have hfac : l ≫ S.f.val.app (op W) = kHom := by
    have hf0 : l ≫ S.f.val.app (op W) ≫ 𝟙 (S.X₂.val.obj (op W)) = kHom :=
      lim2.fac (KernelFork.ofι kHom hk0) WalkingParallelPair.zero
    rwa [cId] at hf0
  have hl := congrArg (fun q => (ModuleCat.Hom.hom q) (1 : R)) hfac
  change (S.f.val.app (op W)).hom (l.hom (1 : R)) = (1 : R) • b' at hl
  exact hl.trans (one_smul R b')
lemma injAppM {M N : X.Modules} (φ : M ⟶ N) [Mono φ] (W : X.Opens) :
    fIn (φ.app W).hom := by
  intro a₁ a₂ h
  have h0 : (φ.app W).hom (a₁ - a₂) = 0 := by rw [map_sub, h, sub_self]
  let S : ShortComplex X.Modules := sMk (kernel.ι φ) φ (kernel.condition φ)
  have hS : S.Exact := ShortComplex.exact_of_f_is_kernel S (kernelIsKernel φ)
  obtain ⟨z, hz⟩ := kerAppEx hS W (a₁ - a₂) h0
  have hki : kernel.ι φ = 0 := (cancel_mono φ).mp (by rw [kernel.condition, zero_comp])
  have hfz : (S.f.app W).hom z = 0 := by
    change ((kernel.ι φ).app W).hom z = 0; rw [hki]; rfl
  exact sub_eq_zero.mp (hz.symm.trans hfz)
lemma monoStM {M N : X.Modules} (φ : M ⟶ N) [Mono φ] (x : X) :
    Mono (mStMap φ x) := by
  rw [AddCommGrpCat.mono_iff_injective]; intro y₁ y₂ hy
  obtain ⟨U₁, hx₁, m₁, rfl⟩ := M.presheaf.exists_germ_eq y₁
  obtain ⟨U₂, hx₂, m₂, rfl⟩ := M.presheaf.exists_germ_eq y₂
  let U : X.Opens := U₁ ⊓ U₂
  have hxU : x ∈ U := ⟨hx₁, hx₂⟩
  rw [← M.presheaf.germ_res_apply (hLE (ilL : U ≤ U₁)) x hxU m₁,
    ← M.presheaf.germ_res_apply (hLE (ilR : U ≤ U₂)) x hxU m₂] at hy ⊢
  rw [mStM_g, mStM_g] at hy; obtain ⟨W, hxW, i₁, i₂, heq⟩ := N.presheaf.germ_eq x hxU hxU _ _ hy
  have hi : i₁ = i₂ := Subsingleton.elim _ _
  subst hi; rw [← M.presheaf.germ_res_apply i₁ x hxW, ← M.presheaf.germ_res_apply i₁ x hxW]
  congr 1
  apply injAppM φ W; exact (mHNat φ (leOfHom i₁) _).trans (heq.trans (mHNat φ (leOfHom i₁) _).symm)
def GodSec (X : Scheme.{u}) (D : X → AddCommGrpCat.{u}) (U : X.Opensᵒᵖ) : Type u :=
  ∀ x : U.unop, X.presheaf.stalk x.1 →+ D x.1
private instance (D : X → AddCommGrpCat.{u}) (U : X.Opensᵒᵖ) : AddCommGroup (GodSec X D U) :=
  let _ := fun x : U.unop => (inferInstance : AddCommGroup (X.presheaf.stalk x.1 →+ D x.1))
  Pi.addCommGroup
private instance (D : X → AddCommGrpCat.{u}) (U : X.Opensᵒᵖ) :
    Module (X.ringCatSheaf.obj.obj U) (GodSec X D U) where
  smul r f x := AddMonoidHom.mk' (fun s => f x ((X.presheaf.germ U.unop x.1 x.2).hom r * s))
    (fun s₁ s₂ => by rw [mul_add, map_add])
  one_smul f := by
    funext x; apply AddMonoidHom.ext; intro s
    let g := (X.presheaf.germ U.unop x.1 x.2).hom
    change f x (g 1 * s) = f x s; rw [map_one g, one_mul]
  mul_smul r₁ r₂ f := by
    funext x; apply AddMonoidHom.ext; intro s
    let g := (X.presheaf.germ U.unop x.1 x.2).hom
    have hmul : g (r₁ * r₂) = g r₁ * g r₂ := map_mul g r₁ r₂
    change f x (g (r₁ * r₂) * s) = f x (g r₂ * (g r₁ * s))
    rw [hmul, mul_comm (g r₁) (g r₂), mul_assoc]
  smul_zero _ := by funext x; apply AddMonoidHom.ext; intro s; rfl
  smul_add _ _ _ := by funext x; apply AddMonoidHom.ext; intro s; rfl
  add_smul r₁ r₂ f := by
    funext x; apply AddMonoidHom.ext; intro s
    let g := (X.presheaf.germ U.unop x.1 x.2).hom
    have hadd : g (r₁ + r₂) = g r₁ + g r₂ := map_add g r₁ r₂
    change f x (g (r₁ + r₂) * s) = f x (g r₁ * s) + f x (g r₂ * s)
    rw [hadd, add_mul, map_add]
  zero_smul f := by
    funext x; apply AddMonoidHom.ext; intro s
    let g := (X.presheaf.germ U.unop x.1 x.2).hom
    change f x (g 0 * s) = 0; rw [map_zero g, zero_mul, map_zero]
def godSh (D : X → AddCommGrpCat.{u}) : X.Modules where
  val :=
    { obj := fun U => mOf (X.ringCatSheaf.obj.obj U) (GodSec X D U)
      map := fun {U V} i => mHm (X := mOf (X.ringCatSheaf.obj.obj U) (GodSec X D U))
        (Y := (rSc (X.ringCatSheaf.obj.map i).hom).obj
          (mOf (X.ringCatSheaf.obj.obj V) (GodSec X D V)))
        { toFun := fun (f : GodSec X D U) =>
            (fun x => f ⟨x.1, leOfHom i.unop x.2⟩ : GodSec X D V)
          map_add' := fun _ _ => rfl
          map_smul' := fun r (f : GodSec X D U) => by
            funext x; apply AddMonoidHom.ext; intro s
            have hgr := X.presheaf.germ_res_apply i.unop x.1 x.2 r
            exact congrArg (fun z => f ⟨x.1, leOfHom i.unop x.2⟩ (z * s)) hgr.symm }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  isSheaf :=
    (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr <| by
    intro ι V sf hcompat
    let gl : GodSec X D (op (iSup V)) := fun x =>
      let j := (Opens.mem_iSup.mp x.2).choose
      sf j ⟨x.1, (Opens.mem_iSup.mp x.2).choose_spec⟩
    refine ⟨gl, fun j => ?_, fun g hg => ?_⟩
    · funext x
      let j₀ := (Opens.mem_iSup.mp (le_iSup V j x.2)).choose
      have hj₀ : x.1 ∈ V j₀ := (Opens.mem_iSup.mp (le_iSup V j x.2)).choose_spec
      exact congrFun (hcompat j₀ j) ⟨x.1, ⟨hj₀, x.2⟩⟩
    · funext x
      let j₀ := (Opens.mem_iSup.mp x.2).choose
      have hj₀ : x.1 ∈ V j₀ := (Opens.mem_iSup.mp x.2).choose_spec
      exact congrFun (hg j₀) ⟨x.1, hj₀⟩
lemma flqGodSh (D : X → AddCommGrpCat.{u}) : Flq (godSh D) := by
  classical
  intro U V h f
  let f' : GodSec X D (op V) := f
  let g' : GodSec X D (op U) := fun x => if hx : x.1 ∈ V then f' ⟨x.1, hx⟩ else 0
  refine ⟨g', ?_⟩
  funext x; exact dif_pos x.2
def godEv {D : X → AddCommGrpCat.{u}} {U : X.Opens}
    (f : Γ(godSh D, U)) (x : U) (s : X.presheaf.stalk x.1) : D x.1 :=
  (show GodSec X D (op U) from f) x s
def toGod (M : X.Modules) (D : X → AddCommGrpCat.{u})
    (g : ∀ x : X, M.presheaf.stalk x ⟶ D x) : M ⟶ godSh D where
  val :=
    { app := fun U => mHm
        { toFun := fun (m : M.val.obj U) => (fun x => AddMonoidHom.mk'
            (fun s => (g x.1).hom ((stSm M x.1 s).hom ((M.presheaf.germ U.unop x.1 x.2).hom m)))
            (fun s₁ s₂ => by rw [stSm_al, map_add]) : GodSec X D U)
          map_add' := fun (m₁ m₂ : Γ(M, U.unop)) => by
            funext x; apply AddMonoidHom.ext; intro s; change (g x.1).hom ((stSm M x.1 s).hom
              ((M.presheaf.germ U.unop x.1 x.2).hom (m₁ + m₂))) = _
            rw [map_add, map_add, map_add]; rfl
          map_smul' := fun r m => by
            funext x; apply AddMonoidHom.ext; intro s
            have h1 := stSm_g M x.1 U.unop x.2 r m
            have h2 := stSm_m M x.1 s ((X.presheaf.germ U.unop x.1 x.2).hom r)
              ((M.presheaf.germ U.unop x.1 x.2).hom m)
            have h3 : s * (X.presheaf.germ U.unop x.1 x.2).hom r =
                (X.presheaf.germ U.unop x.1 x.2).hom r * s := mul_comm _ _
            have h4 : (stSm M x.1 s).hom ((M.presheaf.germ U.unop x.1 x.2).hom (r • m)) =
                (stSm M x.1 ((X.presheaf.germ U.unop x.1 x.2).hom r * s)).hom
                  ((M.presheaf.germ U.unop x.1 x.2).hom m) :=
              (congrArg (stSm M x.1 s).hom h1.symm).trans
                (h2.symm.trans (congrArg (fun z => (stSm M x.1 z).hom _) h3))
            exact congrArg (g x.1).hom h4 }
      naturality := fun {U V} i => by
        apply mEx; apply lEx; intro m; funext x; apply AddMonoidHom.ext; intro s
        have hgr := M.presheaf.germ_res_apply i.unop x.1 x.2 m
        exact congrArg (fun z => (g x.1).hom ((stSm M x.1 s).hom z)) hgr }
def frGod {M : X.Modules} {D : X → AddCommGrpCat.{u}}
    (α : M ⟶ godSh D) (x : X) : M.presheaf.stalk x ⟶ D x :=
  colimit.desc ((OpenNhds.inclusion x).op ⋙ M.presheaf)
    { pt := D x
      ι :=
        { app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.mk'
            (fun m => godEv ((α.app U.unop.1).hom m) ⟨x, U.unop.2⟩ 1)
            (fun (m₁ m₂ : M.val.obj (op (unop U).1)) => by
              have ha := map_add (α.val.app (op (unop U).1)).hom m₁ m₂
              exact congrArg (fun z => godEv z ⟨x, (unop U).2⟩ 1) ha))
          naturality := fun {U V} i => by
            ext m
            exact congrArg (fun z => godEv z ⟨x, (unop V).2⟩ 1) (mHNat α (leOfHom i.unop) m) } }
lemma toFromGod {M : X.Modules} {D : X → AddCommGrpCat.{u}}
    (α : M ⟶ godSh D) : toGod M D (frGod α) = α := by
  ext U m : 3; change (show GodSec X D (op U) from ((toGod M D (frGod α)).app U).hom m) =
    (show GodSec X D (op U) from ((α.app U).hom m))
  funext x; apply AddMonoidHom.ext; intro s
  obtain ⟨V, hxV, rV, rfl⟩ := X.presheaf.exists_germ_eq s
  let W : X.Opens := U ⊓ V
  have hxW : x.1 ∈ W := ⟨x.2, hxV⟩
  change (frGod α x.1).hom ((stSm M x.1 ((X.presheaf.germ V x.1 hxV).hom rV)).hom
      ((M.presheaf.germ U x.1 x.2).hom m)) =
    godEv ((α.app U).hom m) x ((X.presheaf.germ V x.1 hxV).hom rV)
  rw [← X.presheaf.germ_res_apply (hLE (ilR : W ≤ V)) x.1 hxW rV,
    ← M.presheaf.germ_res_apply (hLE (ilL : W ≤ U)) x.1 hxW m, stSm_g]
  let rm : Γ(M, W) := X.presheaf.map (hLE (ilR : W ≤ V)).op rV •
    M.presheaf.map (hLE (ilL : W ≤ U)).op m
  have hfg : (frGod α x.1).hom ((M.presheaf.germ W x.1 hxW).hom rm) =
      godEv ((α.app W).hom rm) ⟨x.1, hxW⟩ 1 := by
    unfold frGod
    exact ConcreteCategory.congr_hom
      (colimit.ι_desc (F := (OpenNhds.inclusion x.1).op ⋙ M.presheaf) _
        (op (⟨W, hxW⟩ : OpenNhds x.1))) rm
  refine hfg.trans ?_
  have hsm : (α.app W).hom rm = X.presheaf.map (hLE (ilR : W ≤ V)).op rV •
      (α.app W).hom (M.presheaf.map (hLE (ilL : W ≤ U)).op m) :=
    map_smul (α.val.app (op W)).hom _ _
  rw [hsm, mHNat α (ilL : W ≤ U) m]; change godEv ((godSh D).presheaf.map (hLE (ilL : W ≤ U)).op
      ((α.app U).hom m)) ⟨x.1, hxW⟩
      ((X.presheaf.germ W x.1 hxW).hom (X.presheaf.map (hLE (ilR : W ≤ V)).op rV) * 1) = _
  rw [mul_one]; rfl
lemma injGodSh (D : X → AddCommGrpCat.{u}) [∀ x, Injective (D x)] :
    Injective (godSh D) where
  factors {M N} α φ _ := by
    refine ⟨toGod N D fun x =>
      letI := monoStM φ x
      Injective.factorThru (frGod α x) (mStMap φ x), ?_⟩
    have hcomp : ∀ (g : ∀ x, N.presheaf.stalk x ⟶ D x),
        φ ≫ toGod N D g = toGod M D (fun x => mStMap φ x ≫ g x) := by
      intro g; ext U m : 3
      change (show GodSec X D (op U) from _) = (show GodSec X D (op U) from _)
      funext x; apply AddMonoidHom.ext; intro s; change (g x.1).hom ((stSm N x.1 s).hom
          ((N.presheaf.germ U x.1 x.2).hom ((φ.app U).hom m))) =
        (g x.1).hom ((mStMap φ x.1).hom ((stSm M x.1 s).hom ((M.presheaf.germ U x.1 x.2).hom m)))
      rw [stSm_n, mStM_g]
    rw [hcomp]
    have hfac : (fun x => mStMap φ x ≫
        (letI := monoStM φ x; Injective.factorThru (frGod α x) (mStMap φ x))) =
        frGod α := by
      funext x
      let := monoStM φ x
      exact Injective.comp_factorThru (frGod α x) (mStMap φ x)
    rw [hfac, toFromGod]
def godObj (M : X.Modules) : X.Modules := godSh fun x : X => Injective.under (M.presheaf.stalk x)
def godEmb (M : X.Modules) : M ⟶ godObj M :=
  toGod M _ fun x : X => Injective.ι (M.presheaf.stalk x)
private instance injGodObj (M : X.Modules) : Injective (godObj M) := injGodSh _
lemma flqGodObj (M : X.Modules) : Flq (godObj M) := flqGodSh _
private instance mnGodE (M : X.Modules) : Mono (godEmb M) := by
  rw [Preadditive.mono_iff_cancel_zero]; intro L f hf; ext U a : 3
  refine TopCat.Presheaf.section_ext ⟨M.presheaf, M.isSheaf⟩ U _ 0 fun x hx => ?_
  rw [map_zero]
  have hev : godEv (((f ≫ godEmb M).app U).hom a) ⟨x, hx⟩ 1 = 0 := by
    rw [hf]; rfl
  change (Injective.ι (M.presheaf.stalk x)).hom
    ((stSm M x 1).hom ((M.presheaf.germ U x hx).hom ((f.app U).hom a))) = 0 at hev
  rw [stSm_1] at hev
  exact ((AddCommGrpCat.mono_iff_injective (Injective.ι (M.presheaf.stalk x))).mp inferInstance)
    (by simpa using hev)
private instance enInjMod (X : Scheme.{u}) :
    EnoughInjectives X.Modules where
  presentation M := ⟨{ J := godObj M, injective := inferInstance,
                       f := godEmb M, mono := inferInstance }⟩
def LocIm {M N : X.Modules} (g : M ⟶ N) (V : X.Opens) (a : Γ(N, V)) : Prop :=
  ∀ y ∈ V, ∃ (W : X.Opens) (hWV : W ≤ V), y ∈ W ∧
    ∃ t : Γ(M, W), (g.app W).hom t = N.presheaf.map (hLE hWV).op a
def locImSb {M N : X.Modules} (g : M ⟶ N) (V : X.Opensᵒᵖ) :
    Submodule (X.ringCatSheaf.obj.obj V) (N.val.obj V) where
  carrier := { a : N.val.obj V | LocIm g V.unop a }
  zero_mem' y hy := ⟨V.unop, le_rfl, hy, 0, by
    rw [map_zero]; exact (map_zero (N.presheaf.map (hLE le_rfl).op).hom).symm⟩
  add_mem' {a b} ha hb y hy := by
    obtain ⟨W₁, h₁, hy₁, t₁, ht₁⟩ := ha y hy
    obtain ⟨W₂, h₂, hy₂, t₂, ht₂⟩ := hb y hy
    let W : X.Opens := W₁ ⊓ W₂
    refine ⟨W, ilL.trans h₁, ⟨hy₁, hy₂⟩, M.presheaf.map (hLE (ilL : W ≤ W₁)).op t₁ +
        M.presheaf.map (hLE (ilR : W ≤ W₂)).op t₂, ?_⟩
    have e₁ : (g.app W).hom (M.presheaf.map (hLE (ilL : W ≤ W₁)).op t₁) =
        N.presheaf.map (hLE (ilL.trans h₁)).op a :=
      (mHNat g ilL t₁).trans ((congrArg _ ht₁).trans (mMpCmp N ilL h₁ a))
    have e₂ : (g.app W).hom (M.presheaf.map (hLE (ilR : W ≤ W₂)).op t₂) =
        N.presheaf.map (hLE (ilL.trans h₁)).op b := by
      have p1 := mHNat g (ilR : W ≤ W₂) t₂
      have p2 : N.presheaf.map (hLE (ilR : W ≤ W₂)).op ((g.app W₂).hom t₂) =
          N.presheaf.map (hLE (ilR : W ≤ W₂)).op (N.presheaf.map (hLE h₂).op b) :=
        congrArg (N.presheaf.map (hLE (ilR : W ≤ W₂)).op) ht₂
      have p3 : N.presheaf.map (hLE (ilR : W ≤ W₂)).op (N.presheaf.map (hLE h₂).op b) =
          N.presheaf.map (hLE (ilR.trans h₂ : W ≤ V.unop)).op b :=
        mMpCmp N (ilR : W ≤ W₂) h₂ b
      exact p1.trans (p2.trans p3)
    have hadd : N.presheaf.map (hLE (ilL.trans h₁ : W ≤ V.unop)).op (a + b) =
        N.presheaf.map (hLE (ilL.trans h₁ : W ≤ V.unop)).op a +
          N.presheaf.map (hLE (ilL.trans h₁ : W ≤ V.unop)).op b :=
      map_add (N.val.map (hLE (ilL.trans h₁ : W ≤ V.unop)).op).hom a b
    rw [map_add, e₁, e₂, hadd]
  smul_mem' r {a} ha y hy := by
    obtain ⟨W, hWV, hyW, t, ht⟩ := ha y hy
    refine ⟨W, hWV, hyW, X.presheaf.map (hLE hWV).op r • t, ?_⟩
    have hs : (g.app W).hom (X.presheaf.map (hLE hWV).op r • t) =
        X.presheaf.map (hLE hWV).op r • (g.app W).hom t :=
      map_smul (g.val.app (op W)).hom _ _
    have hns : N.presheaf.map (hLE hWV).op (r • a) =
        X.presheaf.map (hLE hWV).op r • N.presheaf.map (hLE hWV).op a :=
      map_smul (N.val.map (hLE hWV).op).hom r a
    exact hs.trans ((congrArg _ ht).trans hns.symm)
lemma locIm_r {M N : X.Modules} (g : M ⟶ N) {V₁ V₂ : X.Opensᵒᵖ} (i : V₁ ⟶ V₂)
    {a : N.val.obj V₁} (ha : LocIm g V₁.unop a) :
    LocIm g V₂.unop ((N.val.map i).hom a) := by
  intro y hy; obtain ⟨W, hW, hyW, t, ht⟩ := ha y (leOfHom i.unop hy)
  let W' : X.Opens := W ⊓ V₂.unop
  refine ⟨W', ilR, ⟨hyW, hy⟩, M.presheaf.map (hLE (ilL : W' ≤ W)).op t, ?_⟩
  refine (mHNat g ilL t).trans ((congrArg _ ht).trans ((mMpCmp N ilL hW a).trans ?_))
  exact (mMpCmp N ilR (leOfHom i.unop) a).symm
def locImMp {M N : X.Modules} (g : M ⟶ N) {V₁ V₂ : X.Opensᵒᵖ} (i : V₁ ⟶ V₂) :
    mOf (X.ringCatSheaf.obj.obj V₁) (locImSb g V₁) ⟶ (rSc (X.ringCatSheaf.obj.map i).hom).obj
        (mOf (X.ringCatSheaf.obj.obj V₂) (locImSb g V₂)) :=
  mHm (X := mOf (X.ringCatSheaf.obj.obj V₁) (locImSb g V₁))
    (Y := (rSc (X.ringCatSheaf.obj.map i).hom).obj
      (mOf (X.ringCatSheaf.obj.obj V₂) (locImSb g V₂)))
    { toFun := fun (a : locImSb g V₁) =>
        (⟨(N.val.map i).hom a.1, locIm_r g i a.2⟩ : locImSb g V₂)
      map_add' := fun a b => sEt (map_add (N.val.map i).hom a.1 b.1)
      map_smul' := fun r a => sEt (map_smul (N.val.map i).hom r a.1) }
def locImSh {M N : X.Modules} (g : M ⟶ N) : X.Modules where
  val :=
    { obj := fun V => mOf (X.ringCatSheaf.obj.obj V) (locImSb g V)
      map := fun i => locImMp g i
      map_id := fun V => by
        apply mEx; apply lEx; intro a; apply sEt
        exact congrArg (fun q => (ModuleCat.Hom.hom q) a.1) (N.val.map_id V)
      map_comp := fun i j => by
        apply mEx; apply lEx; intro a; apply sEt
        exact congrArg (fun q => (ModuleCat.Hom.hom q) a.1) (N.val.map_comp i j) }
  isSheaf :=
    (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr <| by
    intro ι V sf hcompat
    have hcN : TopCat.Presheaf.IsCompatible N.presheaf V (fun j => (sf j).1) :=
      fun j₁ j₂ => congrArg Subtype.val (hcompat j₁ j₂)
    obtain ⟨gl, hgl, huniq⟩ :=
      (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing N.presheaf).mp N.isSheaf
        V (fun j => (sf j).1) hcN
    refine ⟨⟨gl, fun y hy => ?_⟩, fun j => sEt (hgl j),
      fun gl' hgl' => sEt (huniq gl'.1 fun j => congrArg Subtype.val (hgl' j))⟩
    obtain ⟨j, hyj⟩ := Opens.mem_iSup.mp hy
    obtain ⟨W, hWV, hyW, t, ht⟩ := (sf j).2 y hyj
    refine ⟨W, hWV.trans (le_iSup V j), hyW, t, ht.trans ?_⟩
    exact (congrArg (N.presheaf.map (hLE hWV).op) (hgl j).symm).trans
      (mMpCmp N hWV (le_iSup V j) gl)
lemma locSurjEpi {M N : X.Modules} (g : M ⟶ N) [Epi g]
    (U : X.Opens) (s : Γ(N, U)) (x : X) (hx : x ∈ U) :
    ∃ (W : X.Opens) (hWU : W ≤ U), x ∈ W ∧
      ∃ t : Γ(M, W), (g.app W).hom t = N.presheaf.map (hLE hWU).op s := by
  let ι : locImSh g ⟶ N :=
    { val :=
        { app := fun V => mHm (locImSb g V).subtype
          naturality := fun _ => by apply mEx; apply lEx; intro a; rfl } }
  let g' : M ⟶ locImSh g :=
    { val :=
        { app := fun V => mHm
            { toFun := fun t => ⟨(g.val.app V).hom t, fun y hy =>
                ⟨V.unop, le_rfl, hy, t, by
                  change (g.app V.unop).hom t = N.presheaf.map (𝟙 V) ((g.app V.unop).hom t)
                  rw [N.presheaf.map_id]; rfl⟩⟩
              map_add' := fun t₁ t₂ => sEt (map_add (g.val.app V).hom t₁ t₂)
              map_smul' := fun r t => sEt (map_smul (g.val.app V).hom r t) }
          naturality := fun {V₁ V₂} i => by
            apply mEx; apply lEx; intro t; apply sEt
            exact congrArg (fun q => (ModuleCat.Hom.hom q) t) (g.val.naturality i) } }
  have hfac : g' ≫ ι = g := by ext V t : 3; rfl
  have hmono : Mono ι := by
    rw [Preadditive.mono_iff_cancel_zero]; intro L f hf; ext V a : 3; apply sEt
    exact congrArg (fun q => (q.val.app (op V)).hom a) hf
  have hepi : Epi ι := by
    have : Epi (g' ≫ ι) := hfac.symm ▸ inferInstance
    exact epi_of_epi g' ι
  have hiso : IsIso ι := isIso_of_mono_of_epi ι
  let a : locImSb g (op U) := ((inv ι).val.app (op U)).hom s
  have ha : a.1 = s := congrArg (fun q => (q.val.app (op U)).hom s) (IsIso.inv_hom_id ι)
  exact (ha ▸ a.2) x hx
lemma surjAppFlq {S : ShortComplex X.Modules} (hS : S.ShortExact) (hfl : Flq S.X₁) (U : X.Opens) :
    fSj (S.g.app U).hom := by
  intro s
  have hepi : Epi S.g := hS.epi_g
  have hloc : ∀ x ∈ U, ∃ (W : X.Opens) (hWU : W ≤ U), x ∈ W ∧
      ∃ t : Γ(S.X₂, W), (S.g.app W).hom t = S.X₃.presheaf.map (hLE hWU).op s :=
    fun x hx => locSurjEpi S.g U s x hx
  let P := { p : Σ W : X.Opens, Γ(S.X₂, W) //
    ∃ h : p.1 ≤ U, (S.g.app p.1).hom p.2 = S.X₃.presheaf.map (hLE h).op s }
  let rel : P → P → Prop := fun p q =>
    ∃ h : p.1.1 ≤ q.1.1, S.X₂.presheaf.map (hLE h).op q.1.2 = p.1.2
  have hchain : ∀ c : Set P, IsChain rel c → ∃ ub : P, ∀ a ∈ c, rel a ub := by
    intro c hc
    let W : X.Opens := ⨆ a : c, a.1.1.1
    have hWU : W ≤ U := iSup_le fun a => a.1.2.choose
    have hcomp : TopCat.Presheaf.IsCompatible S.X₂.presheaf (fun a : c => a.1.1.1)
        (fun a : c => a.1.1.2) := by
      intro a b
      rcases eq_or_ne a b with rfl | hab
      · rfl
      · rcases hc a.2 b.2 (Subtype.coe_ne_coe.mpr hab) with ⟨hab', heq⟩ | ⟨hba', heq⟩
        · exact (congrArg _ heq.symm).trans (mMpCmp S.X₂ ilL hab' b.1.1.2)
        · exact ((congrArg _ heq.symm).trans (mMpCmp S.X₂ ilR hba' a.1.1.2)).symm
    obtain ⟨t, ht, _⟩ :=
      (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing S.X₂.presheaf).mp S.X₂.isSheaf
        (fun a : c => a.1.1.1) (fun a : c => a.1.1.2) hcomp
    have hgt : (S.g.app W).hom t = S.X₃.presheaf.map (hLE hWU).op s := by
      refine TopCat.Presheaf.section_ext ⟨S.X₃.presheaf, S.X₃.isSheaf⟩ W _ _ fun x hx => ?_
      obtain ⟨a, hxa⟩ := Opens.mem_iSup.mp hx
      have hle : a.1.1.1 ≤ W := le_iSup (fun b : c => b.1.1.1) a
      rw [← S.X₃.presheaf.germ_res_apply (hLE hle) x hxa,
        ← S.X₃.presheaf.germ_res_apply (hLE hle) x hxa]
      congr 1
      have hn := congrArg (fun q => q.hom t)
        (((Scheme.Modules.toPresheaf X).map S.g).naturality (hLE hle).op)
      exact hn.symm.trans ((congrArg (S.g.app a.1.1.1).hom (ht a)).trans
        (a.1.2.choose_spec.trans (by rw [← Functor.map_comp_apply]; rfl)))
    exact ⟨⟨⟨W, t⟩, hWU, hgt⟩, fun a ha => ⟨le_iSup (fun b : c => b.1.1.1) ⟨a, ha⟩, ht ⟨a, ha⟩⟩⟩
  have htrans : ∀ (a b c : P), rel a b → rel b c → rel a c := fun _ _ _ ⟨h1, e1⟩ ⟨h2, e2⟩ =>
      ⟨h1.trans h2, by rw [← e1, ← e2, ← Functor.map_comp_apply]; rfl⟩
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded hchain fun {a b c} => htrans a b c
  have hmU : m.1.1 = U := by
    refine le_antisymm m.2.choose fun x hxU => ?_
    by_contra hxm
    obtain ⟨W, hWU, hxW, tW, htW⟩ := hloc x hxU
    let I : X.Opens := m.1.1 ⊓ W
    let diff : Γ(S.X₂, I) := S.X₂.presheaf.map (hLE (ilL : I ≤ m.1.1)).op m.1.2 -
        S.X₂.presheaf.map (hLE (ilR : I ≤ W)).op tW
    have hdiff0 : (S.g.app I).hom diff = 0 := by
      simp only [diff, map_sub]
      have e1 : (S.g.app I).hom (S.X₂.presheaf.map (hLE (ilL : I ≤ m.1.1)).op m.1.2) =
          S.X₃.presheaf.map (hLE (ilL.trans m.2.choose : I ≤ U)).op s :=
        (mHNat S.g ilL m.1.2).trans
          ((congrArg _ m.2.choose_spec).trans (mMpCmp S.X₃ ilL m.2.choose s))
      have e2 : (S.g.app I).hom (S.X₂.presheaf.map (hLE (ilR : I ≤ W)).op tW) =
          S.X₃.presheaf.map (hLE (ilR.trans hWU : I ≤ U)).op s :=
        (mHNat S.g ilR tW).trans ((congrArg _ htW).trans (mMpCmp S.X₃ ilR hWU s))
      rw [e1, e2, sub_self]
    have hker : ∃ uI : Γ(S.X₁, I), (S.f.app I).hom uI = diff := by
      have : Mono S.f := hS.mono_f
      exact kerAppEx hS.exact I diff hdiff0
    obtain ⟨uI, huI⟩ := hker
    obtain ⟨uW, huW⟩ := hfl (ilR : I ≤ W) uI
    let tW' : Γ(S.X₂, W) := tW + (S.f.app W).hom uW
    let F2 : ULift.{u} Bool → X.Opens := fun b => match b.down with | false => m.1.1 | true => W
    let sf2 : ∀ b : ULift.{u} Bool, Γ(S.X₂, F2 b) := fun b =>
      match b with | ⟨false⟩ => m.1.2 | ⟨true⟩ => tW'
    have hcomp2 : TopCat.Presheaf.IsCompatible S.X₂.presheaf F2 sf2 := by
      rintro ⟨i⟩ ⟨j⟩
      cases i <;> cases j
      · rfl
      · change S.X₂.presheaf.map (hLE (ilL : I ≤ m.1.1)).op m.1.2 =
          S.X₂.presheaf.map (hLE (ilR : I ≤ W)).op (tW + (S.f.app W).hom uW)
        have hadd := map_add (S.X₂.presheaf.map (hLE (ilR : I ≤ W)).op).hom tW ((S.f.app W).hom uW)
        rw [hadd, ← mHNat S.f ilR uW, huW, huI]; exact (add_sub_cancel _ _).symm
      · let J : X.Opens := W ⊓ m.1.1
        have hle : J ≤ I := le_inf ilR ilL
        change S.X₂.presheaf.map (hLE (ilL : J ≤ W)).op (tW + (S.f.app W).hom uW) =
          S.X₂.presheaf.map (hLE (ilR : J ≤ m.1.1)).op m.1.2
        have hadd := map_add (S.X₂.presheaf.map (hLE (ilL : J ≤ W)).op).hom tW ((S.f.app W).hom uW)
        have huW' : S.X₁.presheaf.map (hLE (ilL : J ≤ W)).op uW =
            S.X₁.presheaf.map (hLE hle).op uI := by
          rw [← huW]; exact (mMpCmp S.X₁ hle ilR uW).symm
        rw [hadd, ← mHNat S.f ilL uW, huW', mHNat S.f hle uI, huI]
        have hsub := map_sub (S.X₂.presheaf.map (hLE hle).op).hom
          (S.X₂.presheaf.map (hLE (ilL : I ≤ m.1.1)).op m.1.2)
          (S.X₂.presheaf.map (hLE (ilR : I ≤ W)).op tW)
        rw [hsub, mMpCmp, mMpCmp]; exact add_sub_cancel _ _
      · rfl
    obtain ⟨tU, htU, _⟩ :=
      (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing S.X₂.presheaf).mp S.X₂.isSheaf F2 sf2 hcomp2
    have hF2U : iSup F2 ≤ U := iSup_le fun ⟨i⟩ => by
      cases i
      · exact m.2.choose
      · exact hWU
    have hgtU : (S.g.app (iSup F2)).hom tU = S.X₃.presheaf.map (hLE hF2U).op s := by
      refine TopCat.Presheaf.section_ext ⟨S.X₃.presheaf, S.X₃.isSheaf⟩ _ _ _ fun y hy => ?_
      obtain ⟨⟨i⟩, hyi⟩ := Opens.mem_iSup.mp hy
      have hle : F2 ⟨i⟩ ≤ iSup F2 := le_iSup F2 ⟨i⟩
      rw [← S.X₃.presheaf.germ_res_apply (hLE hle) y hyi,
        ← S.X₃.presheaf.germ_res_apply (hLE hle) y hyi]
      congr 1
      rw [← mHNat S.g hle tU,
        show S.X₂.presheaf.map (hLE hle).op tU = sf2 ⟨i⟩ from htU ⟨i⟩]
      cases i
      · change (S.g.app m.1.1).hom m.1.2 = _
        exact m.2.choose_spec.trans (mMpCmp S.X₃ (le_iSup F2 ⟨false⟩) hF2U s).symm
      · change (S.g.app W).hom (tW + (S.f.app W).hom uW) = _
        have hfg : (S.g.app W).hom ((S.f.app W).hom uW) = 0 := by
          change ((S.f ≫ S.g).app W).hom uW = 0; rw [S.zero]; rfl
        rw [map_add, hfg, add_zero, htW]; exact (mMpCmp S.X₃ (le_iSup F2 ⟨true⟩) hF2U s).symm
    let m' : P := ⟨⟨iSup F2, tU⟩, hF2U, hgtU⟩
    have hmm' : rel m m' := ⟨le_iSup F2 ⟨false⟩, htU ⟨false⟩⟩
    have hm'm : rel m' m := hm m' hmm'
    exact hxm (hm'm.choose (Opens.mem_iSup.mpr ⟨⟨true⟩, hxW⟩))
  rcases m with ⟨⟨W, t⟩, hWU, hgm⟩
  dsimp at hmU; subst hmU; refine ⟨t, hgm.trans ?_⟩
  change S.X₃.presheaf.map (𝟙 (op W)) s = s
  rw [S.X₃.presheaf.map_id]; rfl
lemma flqOfSes {S : ShortComplex X.Modules} (hS : S.ShortExact) (h₁ : Flq S.X₁) (h₂ : Flq S.X₂) :
    Flq S.X₃ := by
  intro U V h s; obtain ⟨tV, rfl⟩ := surjAppFlq hS h₁ V s
  obtain ⟨tU, rfl⟩ := h₂ h tV
  refine ⟨(S.g.app U).hom tU, ?_⟩
  exact (congrArg (fun q => q.hom tU)
    (((Scheme.Modules.toPresheaf X).map S.g).naturality (hLE h).op)).symm
lemma sesOfApp (S : ShortComplex X.Modules) (hinj : ∀ U : X.Opens, fIn (S.f.app U).hom)
    (hex : ∀ (U : X.Opens) (b : Γ(S.X₂, U)),
      (S.g.app U).hom b = 0 → ∃ a : Γ(S.X₁, U), (S.f.app U).hom a = b)
    (hsurj : ∀ U : X.Opens, fSj (S.g.app U).hom) :
    S.ShortExact where
  mono_f := by
    rw [Preadditive.mono_iff_cancel_zero]; intro L w hw; ext U x : 3; apply hinj U
    change (S.f.app U).hom ((w.app U).hom x) = (S.f.app U).hom 0
    rw [map_zero]; exact congrArg (fun q => (q.app U).hom x) hw
  epi_g := by
    rw [Preadditive.epi_iff_cancel_zero]; intro L w hw; ext U y : 3; obtain ⟨b, rfl⟩ := hsurj U y
    exact congrArg (fun q => (q.app U).hom b) hw
  exact := by
    refine ShortComplex.exact_of_f_is_kernel S (KernelFork.IsLimit.ofι _ S.zero (fun {T} k hk =>
          have hl : ∀ (U : X.Opensᵒᵖ) (x : T.val.obj U),
              ∃ a : S.X₁.val.obj U, (S.f.val.app U).hom a = (k.val.app U).hom x :=
            fun U x => hex U.unop _ (congrArg (fun q => (q.app U.unop).hom x) hk)
          { val :=
              { app := fun U => mHm
                  { toFun := fun x => (hl U x).choose
                    map_add' := fun x y => hinj U.unop (by
                      change (S.f.val.app U).hom _ = (S.f.val.app U).hom (_ + _)
                      rw [map_add (S.f.val.app U).hom, (hl U (x + y)).choose_spec,
                        (hl U x).choose_spec, (hl U y).choose_spec, map_add])
                    map_smul' := fun r x => hinj U.unop (by
                      change (S.f.val.app U).hom _ = (S.f.val.app U).hom (r • _)
                      rw [map_smul (S.f.val.app U).hom, (hl U (r • x)).choose_spec,
                        (hl U x).choose_spec, map_smul]) }
                naturality := fun {U V} i => by
                  apply mEx; ext x : 1; apply hinj V.unop
                  have nf : (S.f.val.app V).hom ((S.X₁.val.map i).hom (hl U x).choose) =
                      (S.X₂.val.map i).hom ((S.f.val.app U).hom (hl U x).choose) :=
                    congrArg (fun q => q.hom (hl U x).choose) (S.f.val.naturality i)
                  have ni : (k.val.app V).hom ((T.val.map i).hom x) =
                      (S.X₂.val.map i).hom ((k.val.app U).hom x) :=
                    congrArg (fun q => q.hom x) (k.val.naturality i)
                  exact (hl V ((T.val.map i).hom x)).choose_spec.trans
                    (ni.trans ((congrArg (S.X₂.val.map i).hom
                      (hl U x).choose_spec).symm.trans nf.symm)) } })
        (fun {T} k hk => by
          ext U x : 3; exact (hex U _ (congrArg (fun q => (q.app U).hom x) hk)).choose_spec)
        (fun {T} k hk m hm => by
          ext U x : 3; apply hinj U; exact (congrArg (fun q => (q.app U).hom x) hm).trans
            (hex U _ (congrArg (fun q => (q.app U).hom x) hk)).choose_spec.symm))
lemma flqPf {Y : Scheme.{u}} (j : Y ⟶ X) {M : Y.Modules} (hM : Flq M) :
    Flq ((sPf j).obj M) := by
  intro U V h s; exact hM (leOfHom ((Opens.map j.base).map (hLE h))) s
lemma liftUnitTop {M N : X.Modules} (g : M ⟶ N) (hsurj : fSj (g.app ⊤).hom)
    (α : (sUn X.ringCatSheaf : X.Modules) ⟶ N) :
    ∃ β : (sUn X.ringCatSheaf : X.Modules) ⟶ M, β ≫ g = α := by
  obtain ⟨m, hm⟩ := hsurj ((Scheme.Modules.Hom.app α ⊤).hom (1 : X.ringCatSheaf.obj.obj (op ⊤)))
  refine ⟨{ val :=
    { app := fun U => mHm
        { toFun := fun (r : X.ringCatSheaf.obj.obj U) =>
            r • (M.val.map (hLE (le_top : U.unop ≤ ⊤)).op).hom m
          map_add' := fun r₁ r₂ => add_smul r₁ r₂ _
          map_smul' := fun r₁ r₂ => mul_smul r₁ r₂ _ }
      naturality := fun {U V} i => by
        apply mEx; apply lEx; intro (r : X.ringCatSheaf.obj.obj U)
        have hsm := map_smul (M.val.map i).hom r ((M.val.map (hLE (le_top : U.unop ≤ ⊤)).op).hom m)
        have hmc : (M.val.map i).hom ((M.val.map (hLE (le_top : U.unop ≤ ⊤)).op).hom m) =
            (M.val.map (hLE (le_top : V.unop ≤ ⊤)).op).hom m :=
          (mMpCmp M (leOfHom i.unop) le_top m)
        exact (congrArg _ hmc.symm).trans hsm.symm } },
    ?_⟩
  ext U : 3; apply lEx; intro (r : X.ringCatSheaf.obj.obj U)
  have h1 : (α.val.app U).hom r =
      r • (α.val.app U).hom (1 : X.ringCatSheaf.obj.obj U) := by
    have hs := map_smul (α.val.app U).hom r (1 : X.ringCatSheaf.obj.obj U)
    have hr : (r • (1 : X.ringCatSheaf.obj.obj U) : (sUn X.ringCatSheaf).val.obj U)
        = r := mul_one r
    exact (congrArg (α.val.app U).hom hr.symm).trans hs
  have h2 : (g.val.app U).hom (r • (M.val.map (hLE (le_top : U.unop ≤ ⊤)).op).hom m) =
      r • (g.val.app U).hom ((M.val.map (hLE (le_top : U.unop ≤ ⊤)).op).hom m) :=
    map_smul (g.val.app U).hom r ((M.val.map (hLE (le_top : U.unop ≤ ⊤)).op).hom m)
  refine h2.trans (Eq.trans (congrArg (r • ·) ?_) h1.symm)
  have ng : (g.val.app U).hom ((M.val.map (hLE (le_top : U.unop ≤ ⊤)).op).hom m) =
      (N.val.map (hLE (le_top : U.unop ≤ ⊤)).op).hom ((g.val.app (op ⊤)).hom m) :=
    congrArg (fun q => (ModuleCat.Hom.hom q) m) (g.val.naturality (hLE (le_top : U.unop ≤ ⊤)).op)
  have na : (α.val.app U).hom ((X.ringCatSheaf.obj.map (hLE (le_top : U.unop ≤ ⊤)).op).hom 1) =
      (N.val.map (hLE (le_top : U.unop ≤ ⊤)).op).hom
        ((α.val.app (op ⊤)).hom (1 : X.ringCatSheaf.obj.obj (op ⊤))) :=
    congrArg (fun q => (ModuleCat.Hom.hom q) (1 : X.ringCatSheaf.obj.obj (op ⊤)))
      (α.val.naturality (hLE (le_top : U.unop ≤ ⊤)).op)
  refine ng.trans ((congrArg (N.val.map (hLE (le_top : U.unop ≤ ⊤)).op).hom hm).trans
    (na.symm.trans ?_))
  exact congrArg (α.val.app U).hom
    (map_one (X.ringCatSheaf.obj.map (hLE (le_top : U.unop ≤ ⊤)).op).hom)
lemma singleSesDT {C : Type (u + 1)} [Category.{u} C] [Abelian C]
    [HasDerivedCategory.{u + 1} C] {S : ShortComplex C} (hS : S.ShortExact) :
    ∃ δ : (dSg C 0).obj S.X₃ ⟶ ((dSg C 0).obj S.X₁)⟦(1 : ℤ)⟧, tMk ((dSg C 0).map S.f)
        ((dSg C 0).map S.g) δ ∈
        distTriang (dCt C) := by
  let F0 := CochainComplex.singleFunctor C (0 : ℤ)
  let SC : ShortComplex (cCh C ℤ) := S.map F0
  have : Mono S.f := hS.mono_f
  have : Epi S.g := hS.epi_g
  let e1 := HomologicalComplex.singleObjXSelf (cUp ℤ) (0 : ℤ) S.X₁
  let e2 := HomologicalComplex.singleObjXSelf (cUp ℤ) (0 : ℤ) S.X₂
  let e3 := HomologicalComplex.singleObjXSelf (cUp ℤ) (0 : ℤ) S.X₃
  have hf0 : SC.f.f 0 = e1.hom ≫ S.f ≫ e2.inv := HomologicalComplex.single_map_f_self (cUp ℤ) 0 S.f
  have hg0 : SC.g.f 0 = e2.hom ≫ S.g ≫ e3.inv := HomologicalComplex.single_map_f_self (cUp ℤ) 0 S.g
  have hmf : Mono SC.f := by
    rw [Preadditive.mono_iff_cancel_zero]; intro K w hw; ext n
    by_cases hn : n = 0
    · subst hn
      have h0 : w.f 0 ≫ SC.f.f 0 = 0 := by
        simpa using HomologicalComplex.congr_hom hw 0
      rw [hf0] at h0
      have : Mono (e1.hom ≫ S.f ≫ e2.inv) := mono_comp _ _
      exact (cancel_mono (e1.hom ≫ S.f ≫ e2.inv)).mp (h0.trans (zero_comp).symm)
    · exact (HomologicalComplex.isZero_single_obj_X (cUp ℤ) 0 S.X₁ n hn).eq_of_tgt _ _
  have heg : Epi SC.g := by
    rw [Preadditive.epi_iff_cancel_zero]; intro K w hw; ext n
    by_cases hn : n = 0
    · subst hn
      have h0 : (e2.hom ≫ S.g ≫ e3.inv) ≫ w.f 0 = 0 :=
        hg0 ▸ (by simpa using HomologicalComplex.congr_hom hw 0 : SC.g.f 0 ≫ w.f 0 = 0)
      have : Epi (e2.hom ≫ S.g ≫ e3.inv) := epi_comp _ _
      exact (cancel_epi (e2.hom ≫ S.g ≫ e3.inv)).mp (h0.trans (comp_zero).symm)
    · exact (HomologicalComplex.isZero_single_obj_X (cUp ℤ) 0 S.X₃ n hn).eq_of_src _ _
  let e1' : SC.X₁.X 0 ≅ S.X₁ := e1
  let e2' : SC.X₂.X 0 ≅ S.X₂ := e2
  let e3' : SC.X₃.X 0 ≅ S.X₃ := e3
  have hf0' : SC.f.f 0 = e1'.hom ≫ S.f ≫ e2'.inv := hf0
  have hg0' : SC.g.f 0 = e2'.hom ≫ S.g ≫ e3'.inv := hg0
  let lift0 : ∀ {A : C} (a : A ⟶ SC.X₂.X 0),
      a ≫ SC.g.f 0 = 0 → { l : A ⟶ S.X₁ // l ≫ S.f = a ≫ e2'.hom } := fun {A} a ha =>
    have ha' : (a ≫ e2'.hom) ≫ S.g = 0 := (cancel_mono e3'.inv).mp (by
      rw [zero_comp, cAs, cAs, ← hg0']; exact ha)
    ⟨hS.exact.lift (a ≫ e2'.hom) ha', hS.exact.lift_f (a ≫ e2'.hom) ha'⟩
  let liftFn : ∀ {K : cCh C ℤ} (k : K ⟶ SC.X₂), k ≫ SC.g = 0 → (K ⟶ SC.X₁) := fun {K} k hk =>
      have hk0 : k.f 0 ≫ SC.g.f 0 = 0 := by simpa using HomologicalComplex.congr_hom hk 0
      let l := lift0 (k.f 0) hk0
      { f := fun n =>
          if hn : n = 0 then
            eqToHom (congrArg K.X hn) ≫ l.1 ≫ e1'.inv ≫ eqToHom (congrArg SC.X₁.X hn.symm)
          else 0
        comm' := fun i j hij => by
          by_cases hi : i = 0
          · have hj : j ≠ 0 := by change i + 1 = j at hij; omega
            exact (HomologicalComplex.isZero_single_obj_X (cUp ℤ) 0 S.X₁ j hj).eq_of_tgt _ _
          · rw [dif_neg hi, zero_comp]
            by_cases hj : j = 0
            · subst hj
              rw [dif_pos rfl, eqToHom_refl, eqToHom_refl, idC, cId]
              have hdk : K.d i 0 ≫ k.f 0 = 0 := by
                have hc := (k.comm i 0).symm
                have hki : k.f i = 0 := (HomologicalComplex.isZero_single_obj_X (cUp ℤ) 0 S.X₂ i
                    hi).eq_of_tgt _ _
                rw [hki, zero_comp] at hc; exact hc
              exact (cancel_mono (e1'.hom ≫ S.f)).mp (by
                rw [zero_comp, cAs, cAs, Iso.inv_hom_id_assoc, l.2, ← cAs, hdk, zero_comp])
            · rw [dif_neg hj, comp_zero] }
  have hlift : ∀ {K : cCh C ℤ} (k : K ⟶ SC.X₂) (hk : k ≫ SC.g = 0),
      liftFn k hk ≫ SC.f = k := by
    intro K k hk; ext n
    by_cases hn : n = 0
    · subst hn
      have hk0 : k.f 0 ≫ SC.g.f 0 = 0 := by simpa using HomologicalComplex.congr_hom hk 0
      have hl0 : (liftFn k hk).f 0 = (lift0 (k.f 0) hk0).1 ≫ e1'.inv := by
        simp [liftFn]
      change (liftFn k hk).f 0 ≫ SC.f.f 0 = k.f 0
      rw [hl0, hf0']
      exact (cancel_mono e2'.hom).mp (by
        simp only [cAs, Iso.inv_hom_id_assoc, Iso.inv_hom_id, cId]; exact (lift0 (k.f 0) hk0).2)
    · exact (HomologicalComplex.isZero_single_obj_X (cUp ℤ) 0 S.X₂ n hn).eq_of_tgt _ _
  have hSC : SC.ShortExact :=
    { mono_f := hmf
      epi_g := heg
      exact := ShortComplex.exact_of_f_is_kernel SC
        (KernelFork.IsLimit.ofι _ SC.zero (fun k hk => liftFn k hk) (fun k hk => hlift k hk)
          (fun k hk m hm => (cancel_mono SC.f).mp (hm.trans (hlift k hk).symm))) }
  have hd := DerivedCategory.triangleOfSES_distinguished hSC
  let e := DerivedCategory.singleFunctorIsoCompQ C 0
  let δ₀ : DerivedCategory.Q.obj (F0.obj S.X₃) ⟶ (DerivedCategory.Q.obj (F0.obj S.X₁))⟦(1 : ℤ)⟧ :=
    DerivedCategory.triangleOfSESδ hSC
  refine ⟨e.hom.app S.X₃ ≫ δ₀ ≫ (e.inv.app S.X₁)⟦(1 : ℤ)⟧', ?_⟩
  refine isomorphic_distinguished _ hd _ ?_
  refine Triangle.isoMk _ _ (e.app S.X₁) (e.app S.X₂) (e.app S.X₃)
    (e.hom.naturality S.f) (e.hom.naturality S.g) ?_
  change (e.hom.app S.X₃ ≫ δ₀ ≫ (e.inv.app S.X₁)⟦(1 : ℤ)⟧') ≫ (e.hom.app S.X₁)⟦(1 : ℤ)⟧' =
    e.hom.app S.X₃ ≫ δ₀
  have hid : (shF (dCt C) (1 : ℤ)).map (𝟙 (DerivedCategory.Q.obj (F0.obj S.X₁))) = 𝟙 _ :=
    (shF (dCt C) (1 : ℤ)).map_id _
  rw [cAs, cAs, ← Functor.map_comp, Iso.inv_hom_id_app]
  exact congrArg (fun q => e.hom.app S.X₃ ≫ q) ((congrArg (δ₀ ≫ ·) hid).trans (cId _))
lemma dHomNeg {C : Type (u + 1)} [Category.{u} C] [Abelian C]
    [HasDerivedCategory.{u + 1} C] (M N : C) {m : ℤ} (hm : m < 0)
    (f : (dSg C 0).obj M ⟶ ((dSg C 0).obj N)⟦m⟧) : f = 0 := by
  exact DerivedCategory.TStructure.t.zero_of_isLE_of_isGE f 0 (-m) (by omega) inferInstance
    (DerivedCategory.TStructure.t.isGE_shift _ 0 m (-m) (by omega))
lemma dHomInjPos {C : Type (u + 1)} [Category.{u} C] [Abelian C]
    [HasDerivedCategory.{u + 1} C] (M J : C) [Injective J] {m : ℤ} (hm : 0 < m)
    (f : (dSg C 0).obj M ⟶ ((dSg C 0).obj J)⟦m⟧) : f = 0 := by
  let e0 := DerivedCategory.singleFunctorIsoCompQ C 0
  let sC : (((CochainComplex.singleFunctor C (0 : ℤ)).obj J)⟦m⟧) ≅
      (CochainComplex.singleFunctor C (-m)).obj J :=
    HomologicalComplex.Hom.isoOfComponents (fun i =>
        if hi : i = -m then
          (((CochainComplex.singleFunctor C (0 : ℤ)).obj J).shiftFunctorObjXIso m i 0 (by omega)) ≪≫
            HomologicalComplex.singleObjXSelf (cUp ℤ) 0 J ≪≫
            (HomologicalComplex.singleObjXSelf (cUp ℤ) (-m) J).symm ≪≫
            eqToIso (congrArg ((CochainComplex.singleFunctor C (-m)).obj J).X hi.symm)
        else
          (HomologicalComplex.isZero_single_obj_X (cUp ℤ) 0 J (i + m) (by omega)).iso
            (HomologicalComplex.isZero_single_obj_X (cUp ℤ) (-m) J i hi))
      (fun i j hij => by
        by_cases hj : j = -m
        · exact (HomologicalComplex.isZero_single_obj_X (cUp ℤ) 0 J (i + m)
            (by change i + 1 = j at hij; omega)).eq_of_src _ _
        · exact (HomologicalComplex.isZero_single_obj_X (cUp ℤ) (-m) J j hj).eq_of_tgt _ _)
  let eShift : ((dSg C 0).obj J)⟦m⟧ ≅
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor C (-m)).obj J) :=
    (shF (dCt C) m).mapIso (e0.app J) ≪≫ (DerivedCategory.Q.commShiftIso m).symm.app _ ≪≫
      DerivedCategory.Q.mapIso sC
  let φ : DerivedCategory.Q.obj ((CochainComplex.singleFunctor C 0).obj M) ⟶
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor C (-m)).obj J) :=
    e0.inv.app M ≫ f ≫ eShift.hom
  have h0 : φ = 0 := DerivedCategory.to_singleFunctor_obj_eq_zero_of_injective φ 0 (by omega)
  simpa [φ] using congrArg (fun q => e0.hom.app M ≫ q ≫ eShift.inv) h0
lemma dHomLiftDT {D : Type (u + 1)} [Category.{u + 1} D] [Preadditive D]
    [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shF D n).Additive] [Pretriangulated D]
    {X Y Z : D} {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : tMk u v w ∈ distTriang D) (A : D) (n m : ℤ) (hnm : 1 + n = m)
    {g : A ⟶ X⟦m⟧} (hg : g ≫ u⟦m⟧' = 0) :
    ∃ h : A ⟶ Z⟦n⟧, h ≫ w⟦n⟧' ≫ (shA D 1 n m hnm).inv.app X = g := by
  let T2 := (tMk u v w).rotate.rotate
  have hT2 : T2 ∈ distTriang D := rot_of_distTriang _ (rot_of_distTriang _ hT)
  have hTn := Triangle.shift_distinguished _ hT2 n
  let eAdd := shA D 1 n m hnm
  have hg' : (g ≫ eAdd.hom.app X) ≫ ((Triangle.shiftFunctor D n).obj T2).mor₂ = 0 := by
    change (g ≫ eAdd.hom.app X) ≫ (n.negOnePow • ((-u⟦(1 : ℤ)⟧')⟦n⟧')) = 0
    rw [Units.smul_def, Functor.map_neg, smul_neg, Preadditive.comp_neg, Preadditive.comp_zsmul,
      neg_eq_zero]
    have hnat := eAdd.hom.naturality u
    dsimp at hnat; rw [cAs, ← hnat, ← cAs, hg, zero_comp, smul_zero]
  obtain ⟨h, hh⟩ := Triangle.coyoneda_exact₂ _ hTn (g ≫ eAdd.hom.app X) hg'
  let h' : A ⟶ Z⟦n⟧ := h
  refine ⟨(n.negOnePow : ℤ) • h', ?_⟩
  have hh' : g ≫ eAdd.hom.app X = ((n.negOnePow : ℤ) • h') ≫ w⟦n⟧' := by
    have h0 : g ≫ eAdd.hom.app X = h' ≫ (n.negOnePow • (w⟦n⟧')) := hh
    rw [h0, Units.smul_def, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  rw [← cAs, ← hh', cAs, eAdd.hom_inv_id_app, cId]
lemma dHomUnitFlq [HasDerivedCategory.{u + 1} X.Modules]
    {M : X.Modules} (hM : Flq M) {m : ℤ} (hm : m ≠ 0)
    (f : (dSg X.Modules 0).obj (sUn X.ringCatSheaf) ⟶ ((dSg X.Modules 0).obj M)⟦m⟧) : f = 0 := by
  rcases lt_or_gt_of_ne hm with hneg | hpos
  · exact dHomNeg _ _ hneg f
  · have hnat : ∀ (k : ℕ) {N : X.Modules}, Flq N → ∀ g : (dSg X.Modules 0).obj
            (sUn X.ringCatSheaf) ⟶
          ((dSg X.Modules 0).obj N)⟦((k : ℤ) + 1)⟧, g = 0 := by
      intro k
      induction k with
      | zero =>
        intro N hN g
        let S : ShortComplex X.Modules := sMk (godEmb N) (cokernel.π (godEmb N))
            (cokernel.condition _)
        have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel (godEmb N) }
        obtain ⟨δ, hT⟩ := singleSesDT hS
        have hT2 := rot_of_distTriang _ (rot_of_distTriang _ hT)
        have hg0 : g ≫ (-(((dSg X.Modules 0).map S.f)⟦(1 : ℤ)⟧')) = 0 := by
          rw [Preadditive.comp_neg, neg_eq_zero]; exact dHomInjPos _ (godObj N) zero_lt_one _
        obtain ⟨h, hh⟩ := Triangle.coyoneda_exact₂ _ hT2 g hg0
        have hh' : g = h ≫ δ := hh
        obtain ⟨α, rfl⟩ := (dSg X.Modules 0).map_surjective h
        obtain ⟨β, rfl⟩ := liftUnitTop S.g (surjAppFlq hS hN ⊤) α
        have h23 : (dSg X.Modules 0).map S.g ≫ δ = 0 :=
          comp_distTriang_mor_zero₂₃ _ hT
        have hmc := (dSg X.Modules 0).map_comp β S.g
        exact hh'.trans ((congrArg (· ≫ δ) hmc).trans (by rw [cAs, h23, comp_zero]))
      | succ k ih =>
        intro N hN g
        let S : ShortComplex X.Modules := sMk (godEmb N) (cokernel.π (godEmb N))
            (cokernel.condition _)
        have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel (godEmb N) }
        have hQ : Flq S.X₃ := flqOfSes hS hN (flqGodObj N)
        obtain ⟨δ, hT⟩ := singleSesDT hS
        have hgJ : g ≫ ((dSg X.Modules 0).map S.f)⟦_⟧' = 0 := dHomInjPos _ (godObj N) (by omega) _
        obtain ⟨h, rfl⟩ := dHomLiftDT hT _ ((k : ℤ) + 1) _ (by omega) hgJ
        rw [ih hQ h, zero_comp]
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) + 1 := ⟨(m - 1).toNat, by omega⟩
    exact hnat k hM f
lemma dHomUnitSesFlq [HasDerivedCategory.{u + 1} X.Modules]
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h₂ : Flq S.X₂) (h₃ : Flq S.X₃)
    (htop : fSj (S.g.app ⊤).hom) {m : ℤ} (hm : m ≠ 0)
    (f : (dSg X.Modules 0).obj (sUn X.ringCatSheaf) ⟶
      ((dSg X.Modules 0).obj S.X₁)⟦m⟧) : f = 0 := by
  rcases lt_or_gt_of_ne hm with hneg | hpos
  · exact dHomNeg _ _ hneg f
  · obtain ⟨δ, hT⟩ := singleSesDT hS
    by_cases hm1 : m = 1
    · subst hm1
      have hT2 := rot_of_distTriang _ (rot_of_distTriang _ hT)
      have hg0 : f ≫ (-(((dSg X.Modules 0).map S.f)⟦(1 : ℤ)⟧')) = 0 := by
        rw [Preadditive.comp_neg, neg_eq_zero]; exact dHomUnitFlq h₂ one_ne_zero _
      obtain ⟨h, hf⟩ := Triangle.coyoneda_exact₂ _ hT2 f hg0
      have hf' : f = h ≫ δ := hf
      obtain ⟨α, rfl⟩ := (dSg X.Modules 0).map_surjective h
      obtain ⟨β, rfl⟩ := liftUnitTop S.g htop α
      have h23 : (dSg X.Modules 0).map S.g ≫ δ = 0 :=
        comp_distTriang_mor_zero₂₃ _ hT
      have hmc := (dSg X.Modules 0).map_comp β S.g
      exact hf'.trans ((congrArg (· ≫ δ) hmc).trans (by rw [cAs, h23, comp_zero]))
    · have hg2 : f ≫ ((dSg X.Modules 0).map S.f)⟦m⟧' = 0 := dHomUnitFlq h₂ hm _
      obtain ⟨h, rfl⟩ := dHomLiftDT hT _ (m - 1) m (by omega) hg2
      rw [dHomUnitFlq h₃ (by omega) h, zero_comp]
lemma pidBO {R : CommRingCat.{u}} [IsPrincipalIdealRing R] (W : (Spec R).Opens) :
    ∃ a : R, W = bOp a := by
  let S : Set (PrimeSpectrum R) := W.1
  obtain ⟨s, hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Sᶜ).mp W.isOpen.isClosed_compl
  obtain ⟨a, rfl⟩ := IsPrincipalIdealRing.principal s
  refine ⟨a, Opens.ext ?_⟩
  have h1 : S = (PrimeSpectrum.zeroLocus ({a} : Set R))ᶜ := by
    rw [← PrimeSpectrum.zeroLocus_span {a}, ← hs, compl_compl]
  exact h1.trans (PrimeSpectrum.basicOpen_eq_zeroLocus_compl a).symm
lemma dHomUnitPfPid {R : CommRingCat.{u}} [IsDomain R] [IsPrincipalIdealRing R]
    [HasDerivedCategory.{u + 1} X.Modules] (j : Spec R ⟶ X)
    {m : ℤ} (hm : m ≠ 0)
    (f : (dSg X.Modules 0).obj (sUn X.ringCatSheaf) ⟶ ((dSg X.Modules 0).obj ((sPf j).obj
          (sUn (Spec R).ringCatSheaf)))⟦m⟧) : f = 0 := by
  let K := FractionRing R
  let MA : ModuleCat.{u} R := mOf R R
  let MK : ModuleCat.{u} R := mOf R K
  let ι : R →ₗ[R] K := Algebra.linearMap R K
  let Q := K ⧸ LinearMap.range ι
  let MQ : ModuleCat.{u} R := mOf R Q
  let π : K →ₗ[R] Q := Submodule.mkQ (LinearMap.range ι)
  have hι_inj : fIn ι := IsFractionRing.injective R K
  have hπ_surj : fSj π := Submodule.mkQ_surjective _
  let ιHom : MA ⟶ MK := mHm ι
  let πHom : MK ⟶ MQ := mHm π
  let F := tilde.functor (R := R)
  let jF := F ⋙ sPf j
  have hcomp0 : jF.map ιHom ≫ jF.map πHom = 0 := by
    rw [← jF.map_comp]
    have hz : ιHom ≫ πHom = 0 := by
      apply mEx; apply lEx; intro a; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, rfl⟩
    rw [hz]; ext U x : 3; change ((F.map (0 : MA ⟶ MQ)).app ((Opens.map j.base).obj U)).hom x = 0
    rw [F.map_zero]; rfl
  let S : ShortComplex X.Modules := sMk (jF.map ιHom) (jF.map πHom) hcomp0
  have hloc : ∀ (M : ModuleCat.{u} R) (a : R), IsLocalizedModule (sPw a)
        (tOp M (bOp a)).hom := fun M a => inferInstance
  have hK_bij : ∀ {a : R}, a ≠ 0 →
      fBj (tOp MK (bOp a)).hom := by
    intro a ha
    have hunit : ∀ s : sPw a,
        fBj (DistribSMul.toLinearMap R K s.1) := by
      intro s; obtain ⟨n, hn⟩ := s.2
      have hne : algebraMap R K s.1 ≠ 0 := by
        rw [← hn]; exact fun h0 => pow_ne_zero n ha ((injective_iff_map_eq_zero ι).mp hι_inj _ h0)
      refine ⟨fun x y h => mul_left_cancel₀ hne (by simpa [Algebra.smul_def] using h),
        fun y => ⟨(algebraMap R K s.1)⁻¹ * y, by
          change s.1 • ((algebraMap R K s.1)⁻¹ * y) = y
          rw [Algebra.smul_def, mul_inv_cancel_left₀ hne]⟩⟩
    have : IsLocalizedModule (sPw a) (LinearMap.id : K →ₗ[R] K) :=
      ⟨fun s => (Module.End.isUnit_iff _).mpr (hunit s), fun x => ⟨(x, 1), one_smul R x⟩,
        fun {x y} h => ⟨1, by simpa using h⟩⟩
    have := hloc MK a
    let eqv := IsLocalizedModule.linearEquiv (sPw a) (LinearMap.id : K →ₗ[R] K)
      (tOp MK (bOp a)).hom
    have heqv : (eqv : K → _) = (tOp MK (bOp a)).hom := by
      funext x; exact IsLocalizedModule.linearEquiv_apply _ _ _ x
    exact heqv ▸ eqv.bijective
  have hK_fl : Flq (F.obj MK) := by
    intro U V h s; obtain ⟨a, rfl⟩ := pidBO V
    have := hloc MK a
    by_cases ha : a = 0
    · have hz0 : (0 : R) ∈ sPw a := ⟨1, by change a ^ 1 = 0; rw [pow_one, ha]⟩
      let s' : (mSS.obj (tilde MK)).presheaf.obj (op (bOp a)) := s
      have hu := (Module.End.isUnit_iff _).mp
        (IsLocalizedModule.map_units (tOp MK (bOp a)).hom ⟨0, hz0⟩)
      have hs0 : s' = 0 := hu.1 (by
        change (0 : R) • s' = (0 : R) • (0 : _)
        rw [zero_smul, zero_smul])
      exact ⟨0, by
        change _ = s'
        rw [hs0]; exact map_zero ((F.obj MK).presheaf.map (hLE h).op).hom⟩
    · obtain ⟨x, rfl⟩ := (hK_bij ha).2 s
      refine ⟨(tOp MK U).hom x, ?_⟩
      exact congrArg (fun q => (ModuleCat.Hom.hom q) x) (tOR MK U (bOp a) (hLE h))
  have hW_exact : ∀ W : (Spec R).Opens, fIn (((F.map ιHom).app W).hom) ∧
      (∀ b, ((F.map πHom).app W).hom b = 0 → ∃ c, ((F.map ιHom).app W).hom c = b) ∧
      fSj (((F.map πHom).app W).hom) := by
    intro W; obtain ⟨a, rfl⟩ := pidBO W
    let bO : (Spec R).Opens := bOp a
    have := hloc MA a; have := hloc MK a; have := hloc MQ a
    let SA := (mSS.obj (tilde MA)).presheaf.obj (op bO)
    let SK := (mSS.obj (tilde MK)).presheaf.obj (op bO)
    let SQ := (mSS.obj (tilde MQ)).presheaf.obj (op bO)
    let mι : SA →ₗ[R] SK := ((mSS.map (tilde.map ιHom)).hom.app (op bO)).hom
    let mπ : SK →ₗ[R] SQ := ((mSS.map (tilde.map πHom)).hom.app (op bO)).hom
    have hcommι : ∀ x : MA, mι ((tOp MA bO).hom x) = (tOp MK bO).hom (ι x) :=
      fun x => congrArg (fun q => (ModuleCat.Hom.hom q) x) (tilde.toOpen_map_app ιHom bO)
    have hcommπ : ∀ x : MK, mπ ((tOp MK bO).hom x) = (tOp MQ bO).hom (π x) :=
      fun x => congrArg (fun q => (ModuleCat.Hom.hom q) x) (tilde.toOpen_map_app πHom bO)
    refine ⟨?_, ?_, ?_⟩
    · intro (u₁ : SA) (u₂ : SA) hu
      have h0 : mι (u₁ - u₂) = 0 := by rw [map_sub, show mι u₁ = mι u₂ from hu, sub_self]
      obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalizedModule.surj (sPw a) (tOp MA bO).hom (u₁ - u₂)
      have hxs' : s.1 • (u₁ - u₂) = (tOp MA bO).hom x := hxs
      have hsx : (tOp MK bO).hom (ι x) = 0 := by
        rw [← hcommι, ← hxs', map_smul mι, h0, smul_zero]
      obtain ⟨s', hs'⟩ := (IsLocalizedModule.eq_zero_iff (sPw a) (tOp MK bO).hom).mp hsx
      have hx0 : s'.1 • x = 0 := hι_inj (by rw [map_smul ι, ← Submonoid.smul_def, hs', map_zero])
      have hsu : (s' * s).1 • (u₁ - u₂) = 0 := by
        rw [Submonoid.coe_mul, mul_smul, hxs', ← map_smul (tOp MA bO).hom, hx0, map_zero]
      exact sub_eq_zero.mp (((Module.End.isUnit_iff _).mp
        (IsLocalizedModule.map_units (tOp MA bO).hom (s' * s))).1
        (by change (s' * s).1 • (u₁ - u₂) = (s' * s).1 • (0 : SA); rw [hsu, smul_zero]))
    · intro (b : SK) hb
      obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalizedModule.surj (sPw a) (tOp MK bO).hom b
      have hxs' : s.1 • b = (tOp MK bO).hom x := hxs
      have hpx : (tOp MQ bO).hom (π x) = 0 := by
        rw [← hcommπ, ← hxs', map_smul mπ, show mπ b = 0 from hb, smul_zero]
      obtain ⟨s', hs'⟩ := (IsLocalizedModule.eq_zero_iff (sPw a) (tOp MQ bO).hom).mp hpx
      have hs'' : π (s'.1 • x) = 0 := by rw [map_smul π, ← Submonoid.smul_def, hs']
      obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp hs''
      let uA := ((Module.End.isUnit_iff _).mp
        (IsLocalizedModule.map_units (tOp MA bO).hom (s' * s))).2
        ((tOp MA bO).hom y)
      refine ⟨uA.choose, ?_⟩
      apply ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units (tOp MK bO).hom (s' * s))).1
      have huA : (s' * s).1 • (uA.choose : SA) = (tOp MA bO).hom y := uA.choose_spec
      change (s' * s).1 • mι uA.choose = (s' * s).1 • b
      rw [← map_smul mι, huA, hcommι, hy, map_smul, ← hxs', Submonoid.coe_mul, mul_smul]
    · intro (z : SQ)
      obtain ⟨⟨q, s⟩, hqs⟩ := IsLocalizedModule.surj (sPw a) (tOp MQ bO).hom z
      have hqs' : s.1 • z = (tOp MQ bO).hom q := hqs
      obtain ⟨x, rfl⟩ := hπ_surj q
      let uK := ((Module.End.isUnit_iff _).mp
        (IsLocalizedModule.map_units (tOp MK bO).hom s)).2 ((tOp MK bO).hom x)
      refine ⟨uK.choose, ?_⟩
      apply ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units (tOp MQ bO).hom s)).1
      have huK : s.1 • (uK.choose : SK) = (tOp MK bO).hom x := uK.choose_spec
      change s.1 • mπ uK.choose = s.1 • z
      rw [← map_smul mπ, huK, hcommπ, hqs']
  have hQ_fl : Flq (F.obj MQ) := by
    intro U V h s; obtain ⟨bV, rfl⟩ := (hW_exact V).2.2 s
    obtain ⟨bU, rfl⟩ := hK_fl h bV
    exact ⟨((F.map πHom).app U).hom bU, (mHNat (F.map πHom) h bU).symm⟩
  have hS : S.ShortExact := sesOfApp S (fun U => (hW_exact ((Opens.map j.base).obj U)).1)
    (fun U => (hW_exact ((Opens.map j.base).obj U)).2.1)
    (fun U => (hW_exact ((Opens.map j.base).obj U)).2.2)
  exact dHomUnitSesFlq hS (flqPf j hK_fl) (flqPf j hQ_fl)
    (hW_exact ((Opens.map j.base).obj ⊤)).2.2 hm f
end GodementAndFlasque
end S1
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
namespace S2a
open OMA.S_mo_195102
universe u
section P1Charts
variable (k : Type u) [Field k]
abbrev P1G := hSb (Fin 2) k
def iOp : (pLn k).Opens :=
  letI := grA (σ := Fin 2) (R := k)
  ProjectiveSpectrum.basicOpen (P1G k) (mvX (0 : Fin 2) * mvX (1 : Fin 2))
lemma iOp_eq : iOp k = sOp k 0 ⊓ sOp k 1 := by
  let := grA (σ := Fin 2) (R := k)
  exact ProjectiveSpectrum.basicOpen_mul (P1G k) _ _
lemma sOp_top : sOp k 0 ⊔ sOp k 1 = ⊤ := by
  let := grA (σ := Fin 2) (R := k)
  ext x; refine ⟨fun _ => trivial, fun _ => ?_⟩
  by_contra hnot
  have hx0 : mvX (0 : Fin 2) ∈ x.asHomogeneousIdeal := by
    by_contra h0; exact hnot (Or.inl h0)
  have hx1 : mvX (1 : Fin 2) ∈ x.asHomogeneousIdeal := by
    by_contra h1; exact hnot (Or.inr h1)
  refine x.not_irrelevant_le fun f hf => ?_
  have h0 : MvPolynomial.coeff 0 f = 0 := by
    have hp := (HomogeneousIdeal.mem_irrelevant_iff (P1G k) f).mp hf
    conv_lhs at hp => rw [f.as_sum]
    rw [map_sum] at hp
    have hsum : ∑ d ∈ f.support, GradedRing.proj (P1G k) 0 (mvM d (MvPolynomial.coeff d f)) =
        mvC (MvPolynomial.coeff 0 f) := by
      by_cases h0s : (0 : Fin 2 →₀ ℕ) ∈ f.support
      · rw [Finset.sum_eq_single 0]
        · have hm0 : mvM (0 : Fin 2 →₀ ℕ) (MvPolynomial.coeff 0 f) ∈ P1G k 0 := mvHM _ rfl
          exact (dSm (P1G k) hm0).trans rfl
        · intro d _ hd0
          have hmd : mvM d (MvPolynomial.coeff d f) ∈ P1G k (Finsupp.degree d) := mvHM _ rfl
          exact dNe (P1G k) hmd fun hw =>
            hd0 (by
              rw [Finsupp.degree_apply, Finset.sum_eq_zero_iff] at hw
              ext j; by_contra hj; exact hj (hw j (Finsupp.mem_support_iff.mpr hj)))
        · intro h; exact absurd h0s h
      · rw [MvPolynomial.notMem_support_iff.mp h0s, map_zero]
        refine Finset.sum_eq_zero fun d hd => ?_
        have hd0 : d ≠ 0 := fun h => h0s (h ▸ hd)
        have hmd : mvM d (MvPolynomial.coeff d f) ∈ P1G k (Finsupp.degree d) := mvHM _ rfl
        exact dNe (P1G k) hmd fun hw =>
          hd0 (by
            rw [Finsupp.degree_apply, Finset.sum_eq_zero_iff] at hw
            ext j; by_contra hj; exact hj (hw j (Finsupp.mem_support_iff.mpr hj)))
    rw [hsum] at hp; simpa [MvPolynomial.coeff_C] using congrArg (MvPolynomial.coeff 0) hp
  rw [f.as_sum]; refine x.asHomogeneousIdeal.toIdeal.sum_mem fun d hd => ?_
  have hd0 : d ≠ 0 := fun h => by
    subst h; exact (MvPolynomial.mem_support_iff.mp hd) h0
  have hne : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
    by_contra hall
    apply hd0; ext i; fin_cases i
    · exact not_not.mp fun h => hall (Or.inl h)
    · exact not_not.mp fun h => hall (Or.inr h)
  rcases hne with h0ne | h1ne
  · refine x.asHomogeneousIdeal.toIdeal.mem_of_dvd ?_ hx0
    refine ⟨mvM (d - Finsupp.single 0 1) (MvPolynomial.coeff d f), ?_⟩
    rw [mvX, MvPolynomial.monomial_mul, one_mul,
      add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h0ne))]
  · refine x.asHomogeneousIdeal.toIdeal.mem_of_dvd ?_ hx1
    refine ⟨mvM (d - Finsupp.single 1 1) (MvPolynomial.coeff d f), ?_⟩
    rw [mvX, MvPolynomial.monomial_mul, one_mul,
      add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h1ne))]
def bScH (U : (pLn k).Opens) : k →+* Γ(pLn k, U) :=
  letI := grA (σ := Fin 2) (R := k)
  let cHom : k →+* P1G k 0 :=
    { toFun := fun c => ⟨mvC c, mvHC (Fin 2) c⟩
      map_zero' := sEt (map_zero _)
      map_one' := sEt (map_one _)
      map_add' := fun a b => sEt (map_add _ a b)
      map_mul' := fun a b => sEt (map_mul _ a b) }
  ((pLn k).presheaf.map (hLE (le_top : U ≤ ⊤)).op).hom.comp
    (((Proj.toSpecZero (P1G k)).appTop).hom.comp
      (((Scheme.ΓSpecIso (cOf (P1G k 0))).inv).hom.comp cHom))
lemma baseScalarHom_apply (U : (pLn k).Opens) (c : k) : bScH k U c = baseScalar k U c := rfl
lemma baseScalar_res {U V : (pLn k).Opens} (h : V ≤ U) (c : k) :
    (pLn k).presheaf.map (hLE h).op (baseScalar k U c) = baseScalar k V c := by
  dsimp [baseScalar]; rw [← ConcreteCategory.comp_apply, ← (pLn k).presheaf.map_comp]; rfl
def bScR (U : ((pLn k).Opens)ᵒᵖ) (c : k) : (pLn k).ringCatSheaf.obj.obj U := baseScalar k U.unop c
abbrev p1HS {M N : (pLn k).Modules} (c : k) (f : M ⟶ N) : M ⟶ N :=
  { val :=
      { app := fun U => mHm
          { toFun := fun m => bScR k U c • (f.val.app U).hom m
            map_add' := fun m₁ m₂ => by rw [map_add, smul_add]
            map_smul' := fun (r : (pLn k).ringCatSheaf.obj.obj U) m => by
              let b : (pLn k).ringCatSheaf.obj.obj U := bScR k U c
              let b0 : Γ(pLn k, U.unop) := b
              let r0 : Γ(pLn k, U.unop) := r
              have hcomm : b * r = r * b := mul_comm b0 r0
              rw [map_smul, RingHom.id_apply]
              change b • (r • (f.val.app U).hom m) = r • (b • (f.val.app U).hom m)
              rw [smul_smul, smul_smul, hcomm] }
        naturality := fun {U V} i => by
          apply mEx; apply lEx; intro m
          have hn : (f.val.app V).hom ((M.val.map i).hom m) =
              (N.val.map i).hom ((f.val.app U).hom m) :=
            congrArg (fun q => (ModuleCat.Hom.hom q) m) (f.val.naturality i)
          have hc : ((pLn k).ringCatSheaf.obj.map i).hom (bScR k U c) =
              bScR k V c := baseScalar_res k (leOfHom i.unop) c
          change bScR k V c • (f.val.app V).hom ((M.val.map i).hom m) =
            (N.val.map i).hom (bScR k U c • (f.val.app U).hom m)
          rw [hn, ← hc]; exact (map_smul (N.val.map i).hom (bScR k U c) _).symm } }
abbrev p1HM (M N : (pLn k).Modules) : Module k (M ⟶ N) where
  smul := p1HS k
  one_smul f := by
    apply sEx; ext U m : 3
    have h1 : bScR k U 1 = 1 := map_one (bScH k U.unop)
    change bScR k U 1 • (f.val.app U).hom m = (f.val.app U).hom m
    rw [h1, one_smul]
  mul_smul a b f := by
    apply sEx; ext U m : 3
    have hm : bScR k U (a * b) = bScR k U a * bScR k U b := map_mul (bScH k U.unop) a b
    change bScR k U (a * b) • (f.val.app U).hom m =
      bScR k U a • (bScR k U b • (f.val.app U).hom m)
    rw [hm, mul_smul]
  smul_zero a := by
    apply sEx; ext U _ : 3; change bScR k U a • (0 : N.val.obj U) = 0
    exact smul_zero (bScR k U a)
  smul_add a f g := by
    apply sEx; ext U m : 3; exact smul_add (bScR k U a) ((f.val.app U).hom m) ((g.val.app U).hom m)
  add_smul a b f := by
    apply sEx; ext U m : 3
    have ha : bScR k U (a + b) = bScR k U a + bScR k U b := map_add (bScH k U.unop) a b
    change bScR k U (a + b) • (f.val.app U).hom m = _
    rw [ha]; exact add_smul _ _ _
  zero_smul f := by
    apply sEx; ext U m : 3
    have hz : bScR k U 0 = 0 := map_zero (bScH k U.unop)
    change bScR k U 0 • (f.val.app U).hom m = 0
    rw [hz, zero_smul]
abbrev p1Linear :
    letI : ∀ M N : (pLn k).Modules, Module k (M ⟶ N) := p1HM k
    Linear k (pLn k).Modules :=
  letI : ∀ M N : (pLn k).Modules, Module k (M ⟶ N) := p1HM k
  { smul_comp := fun M N L a f g => by
      apply sEx; ext U m : 3; exact map_smul (g.val.app U).hom (bScR k U a) ((f.val.app U).hom m)
    comp_smul := fun _ _ _ _ _ _ => rfl }
abbrev ChR (i : Fin 2) : Type u :=
  letI := grA (σ := Fin 2) (R := k)
  HomogeneousLocalization.Away (P1G k) (mvX i)
private instance chCR (i : Fin 2) : CommRing (ChR k i) := by
  letI := grA (σ := Fin 2) (R := k)
  unfold ChR; infer_instance
abbrev InR : Type u :=
  letI := grA (σ := Fin 2) (R := k)
  HomogeneousLocalization.Away (P1G k) (mvX (0 : Fin 2) * mvX (1 : Fin 2))
private instance inCR : CommRing (InR k) := by
  letI := grA (σ := Fin 2) (R := k)
  unfold InR; infer_instance
def cVar (i : Fin 2) : ChR k i :=
  letI := grA (σ := Fin 2) (R := k)
  HomogeneousLocalization.Away.mk (P1G k) (mvHX k i) 1 (mvX (1 - i))
    ((one_smul ℕ (1 : ℕ)).symm ▸ mvHX k (1 - i))
def cSc (i : Fin 2) : k →+* ChR k i :=
  letI := grA (σ := Fin 2) (R := k)
  (fZR (P1G k) (sPw (mvX i))).comp
    { toFun := fun c => ⟨mvC c, mvHC (Fin 2) c⟩
      map_zero' := sEt (map_zero _)
      map_one' := sEt (map_one _)
      map_add' := fun a b => sEt (map_add _ a b)
      map_mul' := fun a b => sEt (map_mul _ a b) }
def c2pH (i : Fin 2) : ChR k i →+* Polynomial k :=
  letI := grA (σ := Fin 2) (R := k)
  let dehom : MvPolynomial (Fin 2) k →+* Polynomial k :=
    MvPolynomial.eval₂Hom pC fun j : Fin 2 => if j = i then 1 else pX
  let locLift : Localization.Away (mvX i : MvPolynomial (Fin 2) k) →+* Polynomial k :=
    IsLocalization.Away.lift (mvX i) (by
      have : dehom (mvX i) = 1 := by simp [dehom]
      rw [this]; exact isUnit_one)
  { toFun := fun z => locLift z.val
    map_zero' := (congrArg locLift HomogeneousLocalization.val_zero).trans (map_zero locLift)
    map_one' := (congrArg locLift HomogeneousLocalization.val_one).trans (map_one locLift)
    map_add' := fun a b =>
      (congrArg locLift (HomogeneousLocalization.val_add a b)).trans (map_add locLift a.val b.val)
    map_mul' := fun a b =>
      (congrArg locLift (HomogeneousLocalization.val_mul a b)).trans (map_mul locLift a.val b.val) }
def p2cH (i : Fin 2) : Polynomial k →+* ChR k i := Polynomial.eval₂RingHom (cSc k i) (cVar k i)
def pEC (i : Fin 2) : Polynomial k ≃+* ChR k i := RingEquiv.ofRingHom (p2cH k i) (c2pH k i)
    (by
      let := grA (σ := Fin 2) (R := k)
      have hne : (1 - i : Fin 2) ≠ i := by fin_cases i <;> intro h <;> cases h
      let dehom : MvPolynomial (Fin 2) k →+* Polynomial k :=
        MvPolynomial.eval₂Hom pC fun j : Fin 2 => if j = i then 1 else pX
      have hXi : mvX i ∈ P1G k 1 := mvHX k i
      have hbwd_mk : ∀ (n : ℕ) (a : MvPolynomial (Fin 2) k) (ha : a ∈ P1G k (n • (1 : ℕ))),
          c2pH k i (HomogeneousLocalization.Away.mk (P1G k) hXi n a ha) =
            dehom a := fun n a ha => by
        let s : sPw (mvX i : MvPolynomial (Fin 2) k) := ⟨mvX i ^ n, ⟨n, rfl⟩⟩
        have hv : (HomogeneousLocalization.Away.mk (P1G k) hXi n a ha).val =
            IsLocalization.mk' (Localization.Away (mvX i)) a s :=
          (HomogeneousLocalization.Away.val_mk (P1G k) n hXi a ha).trans
            (Localization.mk_eq_mk' (R := MvPolynomial (Fin 2) k) (M := sPw (mvX i)) ▸ rfl)
        exact (congrArg _ hv).trans
          ((IsLocalization.lift_mk'_spec _ a (dehom a) s).mpr (by simp [s, dehom]))
      have hval_sum : ∀ (s : Finset (Fin 2 →₀ ℕ)) (g : (Fin 2 →₀ ℕ) → ChR k i),
          (∑ x ∈ s, g x).val = ∑ x ∈ s, (g x).val := fun s g =>
        map_sum (AddMonoidHom.mk' HomogeneousLocalization.val HomogeneousLocalization.val_add) g s
      apply RingHom.ext; intro z; simp only [RingHom.comp_apply, RingHom.id_apply]
      obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (P1G k) hXi z
      rw [hbwd_mk]
      have ha' : a.IsHomogeneous n := by simpa using ha
      apply HomogeneousLocalization.val_injective (sPw (mvX i))
      let sn : sPw (mvX i : MvPolynomial (Fin 2) k) := ⟨mvX i ^ n, ⟨n, rfl⟩⟩
      have hvrhs : (HomogeneousLocalization.Away.mk (P1G k) hXi n a ha).val =
          IsLocalization.mk' (Localization.Away (mvX i)) a sn :=
        (HomogeneousLocalization.Away.val_mk (P1G k) n hXi a ha).trans
          (Localization.mk_eq_mk' (R := MvPolynomial (Fin 2) k) (M := sPw (mvX i)) ▸ rfl)
      rw [hvrhs]
      have hlhs : (p2cH k i (dehom a)).val = ∑ d ∈ a.support,
            (p2cH k i (dehom (mvM d (MvPolynomial.coeff d a)))).val := by
        conv_lhs => rw [a.as_sum]
        rw [map_sum, map_sum, hval_sum]
      have hrhs : IsLocalization.mk' (Localization.Away (mvX (R := k) i)) a sn =
          ∑ d ∈ a.support, IsLocalization.mk' (Localization.Away (mvX (R := k) i))
            (mvM d (MvPolynomial.coeff d a)) sn := by
        symm; rw [IsLocalization.eq_mk'_iff_mul_eq, Finset.sum_mul]
        conv_rhs => rw [a.as_sum, map_sum]
        exact Finset.sum_congr rfl fun d _ =>
          IsLocalization.mk'_spec (Localization.Away (mvX (R := k) i)) _ sn
      rw [hlhs, hrhs]; refine Finset.sum_congr rfl fun d hd => ?_
      have hdeg : d i + d (1 - i) = n := by
        have htot := ha' (MvPolynomial.mem_support_iff.mp hd)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)] at htot
        fin_cases i <;> simpa [Fin.sum_univ_two, add_comm] using htot
      have hdm : dehom (mvM d (MvPolynomial.coeff d a)) =
          pC (MvPolynomial.coeff d a) * pX ^ (d (1 - i)) := by
        simp only [dehom, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _
          (fun _ => pow_zero _)]
        fin_cases i <;> simp [Fin.prod_univ_two]
      have hmon : mvM d (MvPolynomial.coeff d a) = mvC (MvPolynomial.coeff d a) *
            mvX i ^ d i * mvX (1 - i) ^ d (1 - i) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        fin_cases i <;> simp [Fin.prod_univ_two, mul_assoc, mul_left_comm, mul_comm]
      have hvpow : ∀ m : ℕ, (cVar k i ^ m).val = (cVar k i).val ^ m := by
        intro m; induction m with
        | zero => exact HomogeneousLocalization.val_one
        | succ m ih =>
          calc (cVar k i ^ (m + 1)).val
              = (cVar k i ^ m * cVar k i).val := congrArg _ (pow_succ _ m)
            _ = (cVar k i ^ m).val * (cVar k i).val := HomogeneousLocalization.val_mul _ _
            _ = (cVar k i).val ^ (m + 1) := by rw [ih, pow_succ]
      rw [hdm, p2cH, map_mul, map_pow, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, Polynomial.eval₂_X, HomogeneousLocalization.val_mul]
      refine (congrArg (_ * ·) (hvpow (d (1 - i)))).trans ?_
      have hsc : (cSc k i (MvPolynomial.coeff d a)).val =
          algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (mvX i))
            (mvC (MvPolynomial.coeff d a)) :=
        Localization.mk_one_eq_algebraMap (mvC (MvPolynomial.coeff d a))
      let s1 : sPw (mvX (R := k) i) := ⟨mvX i ^ 1, ⟨1, rfl⟩⟩
      have hvr : (cVar k i).val = IsLocalization.mk' (Localization.Away (mvX i))
            (mvX (1 - i)) s1 := by
        refine (HomogeneousLocalization.Away.val_mk _ _ _ _ _).trans ?_
        exact Localization.mk_eq_mk' (R := MvPolynomial (Fin 2) k) (M := sPw (mvX i)) ▸ rfl
      rw [hsc, hvr]
      let L := Localization.Away (mvX (R := k) i)
      let xL := algebraMap (MvPolynomial (Fin 2) k) L (mvC (MvPolynomial.coeff d a)) *
        IsLocalization.mk' L (mvX (1 - i)) s1 ^ d (1 - i)
      suffices heq : xL * algebraMap (MvPolynomial (Fin 2) k) L (sn : MvPolynomial (Fin 2) k) =
          algebraMap (MvPolynomial (Fin 2) k) L (mvM d (MvPolynomial.coeff d a)) by
        have hsp : IsLocalization.mk' L (mvM d (MvPolynomial.coeff d a)) sn *
            algebraMap (MvPolynomial (Fin 2) k) L (sn : MvPolynomial (Fin 2) k) =
            algebraMap (MvPolynomial (Fin 2) k) L (mvM d (MvPolynomial.coeff d a)) :=
          IsLocalization.mk'_spec L _ sn
        have hu : IsUnit (algebraMap (MvPolynomial (Fin 2) k) L (sn : MvPolynomial (Fin 2) k)) :=
          IsLocalization.map_units L sn
        exact hu.mul_right_cancel (heq.trans hsp.symm)
      dsimp only [xL]
      have hvrm : IsLocalization.mk' L (mvX (1 - i)) s1 ^ d (1 - i) *
          algebraMap (MvPolynomial (Fin 2) k) L (mvX i ^ d (1 - i)) =
          algebraMap (MvPolynomial (Fin 2) k) L (mvX (1 - i) ^ d (1 - i)) := by
        rw [map_pow, ← mul_pow]
        have h1 : IsLocalization.mk' L (mvX (1 - i)) s1 *
            algebraMap (MvPolynomial (Fin 2) k) L (s1 : MvPolynomial (Fin 2) k) =
            algebraMap (MvPolynomial (Fin 2) k) L (mvX (1 - i)) :=
          IsLocalization.mk'_spec L (mvX (1 - i)) s1
        change _ * algebraMap (MvPolynomial (Fin 2) k) L (mvX i ^ 1) = _ at h1
        rw [pow_one] at h1; rw [h1, map_pow]
      have hsn : algebraMap (MvPolynomial (Fin 2) k) L (sn : MvPolynomial (Fin 2) k) =
          algebraMap (MvPolynomial (Fin 2) k) L (mvX i ^ d (1 - i)) *
            algebraMap (MvPolynomial (Fin 2) k) L (mvX i ^ d i) := by
        change algebraMap (MvPolynomial (Fin 2) k) L (mvX i ^ n) = _
        rw [← map_mul, ← pow_add, add_comm, hdeg]
      rw [hsn, mul_assoc, ← mul_assoc (_ ^ d (1 - i)), hvrm, hmon, map_mul, map_mul]
      ring)
    (by
      let := grA (σ := Fin 2) (R := k)
      have hne : (1 - i : Fin 2) ≠ i := by fin_cases i <;> intro h <;> cases h
      let dehom : MvPolynomial (Fin 2) k →+* Polynomial k :=
        MvPolynomial.eval₂Hom pC fun j : Fin 2 => if j = i then 1 else pX
      have hXi : mvX i ∈ P1G k 1 := mvHX k i
      have hbwd_mk : ∀ (n : ℕ) (a : MvPolynomial (Fin 2) k) (ha : a ∈ P1G k (n • (1 : ℕ))),
          c2pH k i (HomogeneousLocalization.Away.mk (P1G k) hXi n a ha) =
            dehom a := fun n a ha => by
        let s : sPw (mvX i : MvPolynomial (Fin 2) k) := ⟨mvX i ^ n, ⟨n, rfl⟩⟩
        have hv : (HomogeneousLocalization.Away.mk (P1G k) hXi n a ha).val =
            IsLocalization.mk' (Localization.Away (mvX i)) a s :=
          (HomogeneousLocalization.Away.val_mk (P1G k) n hXi a ha).trans
            (Localization.mk_eq_mk' (R := MvPolynomial (Fin 2) k) (M := sPw (mvX i)) ▸ rfl)
        exact (congrArg _ hv).trans
          ((IsLocalization.lift_mk'_spec _ a (dehom a) s).mpr (by simp [s, dehom]))
      apply Polynomial.ringHom_ext
      · intro c
        change c2pH k i (p2cH k i (pC c)) = pC c
        rw [p2cH, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        have hcs : cSc k i c = HomogeneousLocalization.Away.mk (P1G k) hXi
            0 (mvC c) (by simp) := by
          apply HomogeneousLocalization.val_injective (sPw (mvX i))
          have h1 : (cSc k i c).val =
              algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (mvX i)) (mvC c) := rfl
          have h2 : (HomogeneousLocalization.Away.mk (P1G k) hXi 0 (mvC c) (by simp)).val =
              algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (mvX i)) (mvC c) := by
            rw [HomogeneousLocalization.Away.val_mk]
            have : (⟨mvX i ^ 0, ⟨0, rfl⟩⟩ : sPw (mvX i : MvPolynomial (Fin 2) k)) = 1 :=
              sEt (pow_zero _)
            rw [this, Localization.mk_one_eq_algebraMap]
          exact h1.trans h2.symm
        rw [hcs, hbwd_mk]; simp [dehom]
      · change c2pH k i (p2cH k i pX) = pX
        rw [p2cH, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, cVar, hbwd_mk]
        simp [dehom, hne])
lemma pEqX (i : Fin 2) : pEC k i pX = cVar k i := Polynomial.eval₂_X (cSc k i) (cVar k i)
lemma polyEquivChart_C (i : Fin 2) (c : k) : pEC k i (pC c) = cSc k i c :=
  Polynomial.eval₂_C (cSc k i) (cVar k i)
private instance chDom (i : Fin 2) : IsDomain (ChR k i) :=
  (pEC k i).symm.toMulEquiv.isDomain (Polynomial k)
private instance chPID (i : Fin 2) : IsPrincipalIdealRing (ChR k i) :=
  IsPrincipalIdealRing.of_surjective (pEC k i).toRingHom (pEC k i).surjective
def c0ToI : ChR k 0 →+* InR k :=
  letI := grA (σ := Fin 2) (R := k)
  awM (P1G k) (mvHX k (1 : Fin 2)) rfl
def c1ToI : ChR k 1 →+* InR k :=
  letI := grA (σ := Fin 2) (R := k)
  awM (P1G k) (mvHX k (0 : Fin 2)) (mul_comm _ _)
lemma cVarMul :
    c0ToI k (cVar k 0) * c1ToI k (cVar k 1) = 1 := by
  let := grA (σ := Fin 2) (R := k)
  let x01 : MvPolynomial (Fin 2) k := mvX (0 : Fin 2) * mvX (1 : Fin 2)
  apply HomogeneousLocalization.val_injective (sPw x01)
  have h1 : (c0ToI k (cVar k 0)).val = (Localization.mk (mvX (1 : Fin 2) * mvX (1 : Fin 2) ^ 1)
        ⟨x01 ^ 1, ⟨1, rfl⟩⟩ : Localization.Away x01) := by
    have hm := HomogeneousLocalization.awayMap_mk (𝒜 := P1G k) (d := 1) (hf := mvHX k (0 : Fin 2))
      (hg := mvHX k (1 : Fin 2))
      (hx := (rfl : x01 = _)) 1 (mvX (1 : Fin 2))
      ((one_smul ℕ (1 : ℕ)).symm ▸ mvHX k (1 : Fin 2))
    exact (congrArg HomogeneousLocalization.val hm).trans
      (HomogeneousLocalization.Away.val_mk _ _ _ _ _)
  have h2 : (c1ToI k (cVar k 1)).val = (Localization.mk (mvX (0 : Fin 2) * mvX (0 : Fin 2) ^ 1)
        ⟨x01 ^ 1, ⟨1, rfl⟩⟩ : Localization.Away x01) := by
    have hm := HomogeneousLocalization.awayMap_mk (𝒜 := P1G k) (d := 1) (hf := mvHX k (1 : Fin 2))
      (hg := mvHX k (0 : Fin 2))
      (hx := (mul_comm _ _ : x01 = _)) 1 (mvX (0 : Fin 2))
      ((one_smul ℕ (1 : ℕ)).symm ▸ mvHX k (0 : Fin 2))
    exact (congrArg HomogeneousLocalization.val hm).trans
      (HomogeneousLocalization.Away.val_mk _ _ _ _ _)
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one, h1, h2,
    Localization.mk_mul, Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul, one_mul]
  change algebraMap (MvPolynomial (Fin 2) k) (Localization.Away x01) _ =
    algebraMap (MvPolynomial (Fin 2) k) (Localization.Away x01) _
  congr 1; dsimp [x01]; ring
def l2iH : Localization.Away (pX : Polynomial k) →+* InR k :=
  IsLocalization.Away.lift (R := Polynomial k) pX (g := (c0ToI k).comp (pEC k 0).toRingHom)
    (by
      simpa [pEqX] using IsUnit.of_mul_eq_one _ (cVarMul k))
def laurEqI :
    Localization.Away (pX : Polynomial k) ≃+* InR k := by
  letI := grA (σ := Fin 2) (R := k)
  letI : Algebra (ChR k 0) (InR k) := (c0ToI k).toAlgebra
  have hloc0 : IsLocalization.Away (cVar k 0) (InR k) := by
    have h := HomogeneousLocalization.Away.isLocalization_mul
      (𝒜 := P1G k) (hf := mvHX k (0 : Fin 2))
      (hg := mvHX k (1 : Fin 2))
      (hx := (rfl : mvX (0 : Fin 2) * mvX (1 : Fin 2) = _)) one_ne_zero
    have helem : HomogeneousLocalization.Away.isLocalizationElem (𝒜 := P1G k) (mvHX k (0 : Fin 2))
        (mvHX k (1 : Fin 2)) = cVar k 0 := by
      apply HomogeneousLocalization.val_injective (sPw (mvX (0 : Fin 2)))
      have h1 := HomogeneousLocalization.Away.val_mk (P1G k) 1 (show mvX (0 : Fin 2) ∈ P1G k 1 from
          mvHX k (0 : Fin 2))
        (mvX (1 : Fin 2) ^ 1) (by simpa using mvHX k (1 : Fin 2))
      have h2 := HomogeneousLocalization.Away.val_mk (P1G k) 1 (show mvX (0 : Fin 2) ∈ P1G k 1 from
          mvHX k (0 : Fin 2))
        (mvX (1 : Fin 2))
        ((one_smul ℕ (1 : ℕ)).symm ▸ mvHX k (1 : Fin 2))
      exact h1.trans (by rw [pow_one]; exact h2.symm)
    rwa [helem] at h
  have hX_unit : IsUnit (((algebraMap (Polynomial k) (Localization.Away (pX : Polynomial k))).comp
      (pEC k 0).symm.toRingHom) (cVar k 0)) := by
    change IsUnit (algebraMap _ _ ((pEC k 0).symm (cVar k 0)))
    rw [← pEqX k 0, RingEquiv.symm_apply_apply]; exact IsLocalization.Away.algebraMap_isUnit pX
  let bwd : InR k →+* Localization.Away (pX : Polynomial k) :=
    IsLocalization.Away.lift (S := InR k) (cVar k 0) hX_unit
  refine RingEquiv.ofRingHom (l2iH k) bwd ?_ ?_
  · refine IsLocalization.ringHom_ext (R := ChR k 0) (sPw (cVar k 0)) ?_
    apply RingHom.ext; intro r; simp only [RingHom.comp_apply, RingHom.id_apply]
    have hb : bwd (algebraMap (ChR k 0) (InR k) r) =
        algebraMap (Polynomial k) _ ((pEC k 0).symm r) :=
      IsLocalization.Away.lift_eq (S := InR k) (cVar k 0) hX_unit r
    rw [hb, l2iH, IsLocalization.Away.lift_eq, RingHom.comp_apply]
    exact congrArg (c0ToI k) ((pEC k 0).apply_symm_apply r)
  · refine IsLocalization.ringHom_ext (sPw (pX : Polynomial k)) ?_
    apply RingHom.ext; intro p
    simp only [RingHom.comp_apply, RingHom.id_apply, l2iH, IsLocalization.Away.lift_eq]
    have hb : bwd (algebraMap (ChR k 0) (InR k) (pEC k 0 p)) =
        algebraMap (Polynomial k) _ ((pEC k 0).symm (pEC k 0 p)) :=
      IsLocalization.Away.lift_eq (S := InR k) (cVar k 0) hX_unit (pEC k 0 p)
    exact hb.trans (congrArg (algebraMap (Polynomial k) _) ((pEC k 0).symm_apply_apply p))
private instance inDom : IsDomain (InR k) := by
  have : IsDomain (Localization.Away (pX : Polynomial k)) := IsLocalization.isDomain_localization
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero))
  exact (laurEqI k).symm.toMulEquiv.isDomain _
lemma pidOfLoc {R : Type u} [CommRing R] [IsPrincipalIdealRing R]
    (M : Submonoid R) (S : Type u) [CommRing S] [Algebra R S] [IsLocalization M S] :
    IsPrincipalIdealRing S :=
  ⟨fun I => by
    obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal (I.comap (algebraMap R S))
    refine ⟨⟨algebraMap R S a, ?_⟩⟩
    ext z; rw [Ideal.mem_span_singleton]
    refine ⟨fun hz => ?_, fun ⟨u, hu⟩ => hu ▸ I.mul_mem_right u
      (show a ∈ I.comap (algebraMap R S) by rw [ha]; exact Ideal.subset_span rfl)⟩
    obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj M z
    have hr : r ∈ I.comap (algebraMap R S) := by
      change algebraMap R S r ∈ I; rw [← hrm]; exact I.mul_mem_right _ hz
    rw [ha, Ideal.mem_span_singleton] at hr
    rcases hr with ⟨b, rfl⟩
    refine ⟨IsLocalization.mk' S b m, ?_⟩
    apply (IsLocalization.map_units S m).mul_right_cancel
    rw [hrm, map_mul, mul_assoc, IsLocalization.mk'_spec]⟩
private instance inPID : IsPrincipalIdealRing (InR k) := by
  have : IsPrincipalIdealRing (Localization.Away (pX : Polynomial k)) :=
    pidOfLoc (sPw (pX : Polynomial k)) _
  exact IsPrincipalIdealRing.of_surjective (laurEqI k).toRingHom (laurEqI k).surjective
lemma laurentMvBij : fBj (fun pq : ChR k 0 × ChR k 1 =>
      c0ToI k (cVar k 0 * pq.1) - c1ToI k pq.2) := by
  let t : InR k := c0ToI k (cVar k 0)
  let s : InR k := c1ToI k (cVar k 1)
  have hts : t * s = 1 := cVarMul k
  have hscalar : ∀ c : k, c0ToI k (cSc k 0 c) =
      c1ToI k (cSc k 1 c) := fun c => by
    let := grA (σ := Fin 2) (R := k)
    let x01 : MvPolynomial (Fin 2) k := mvX (0 : Fin 2) * mvX (1 : Fin 2)
    apply HomogeneousLocalization.val_injective (sPw x01)
    have hc0 : (c0ToI k (cSc k 0 c)).val =
        (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away x01) (mvC c)) :=
      congrArg HomogeneousLocalization.val
        (HomogeneousLocalization.awayMap_fromZeroRingHom (𝒜 := P1G k)
          (hg := mvHX k (1 : Fin 2)) (hx := (rfl : x01 = _))
          ⟨mvC c, mvHC (Fin 2) c⟩)
    have hc1 : (c1ToI k (cSc k 1 c)).val =
        (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away x01) (mvC c)) :=
      congrArg HomogeneousLocalization.val
        (HomogeneousLocalization.awayMap_fromZeroRingHom (𝒜 := P1G k)
          (hg := mvHX k (0 : Fin 2)) (hx := (mul_comm _ _ : x01 = _))
          ⟨mvC c, mvHC (Fin 2) c⟩)
    exact hc0.trans hc1.symm
  let L := Localization.Away (pX : Polynomial k)
  let e := laurEqI k
  have he_c0 : ∀ p : Polynomial k,
      e.symm (c0ToI k (pEC k 0 p)) = algebraMap (Polynomial k) L p := fun p => by
    apply e.injective; rw [e.apply_symm_apply]
    change c0ToI k (pEC k 0 p) = l2iH k (algebraMap (Polynomial k) L p)
    dsimp only [l2iH]; exact (IsLocalization.lift_eq (M := sPw (pX : Polynomial k))
      (S := L) (g := (c0ToI k).comp (pEC k 0).toRingHom) _ p).symm
  have he_t : e.symm t = algebraMap (Polynomial k) L pX := by
    simpa [t, pEqX] using he_c0 pX
  have hX_inv : ∀ m : ℕ, e.symm (s ^ m) * algebraMap (Polynomial k) L (pX ^ m) = 1 := by
    intro m; rw [map_pow (algebraMap (Polynomial k) L), ← he_t, map_pow e.symm s m, ← mul_pow,
      ← map_mul e.symm, mul_comm s t, hts, map_one, one_pow]
  have he_c1_mul : ∀ (q : Polynomial k) (N : ℕ), q.natDegree ≤ N → e.symm (c1ToI k (pEC k 1 q)) *
        algebraMap (Polynomial k) L (pX ^ N) =
      algebraMap (Polynomial k) L (∑ j ∈ q.support, pC (q.coeff j) * pX ^ (N - j)) := by
    intro q N hN
    have hq1 : c1ToI k (pEC k 1 q) =
        ∑ j ∈ q.support, c0ToI k (cSc k 0 (q.coeff j)) * s ^ j := by
      conv_lhs => rw [q.as_sum_support_C_mul_X_pow]
      simp only [map_sum, map_mul, map_pow, polyEquivChart_C, pEqX, hscalar, s]
    rw [hq1, map_sum, Finset.sum_mul, map_sum]; refine Finset.sum_congr rfl fun j hj => ?_
    have hjN : j ≤ N := (Polynomial.le_natDegree_of_mem_supp j hj).trans hN
    have hpow : (pX : Polynomial k) ^ N =
        pX ^ j * pX ^ (N - j) := by rw [← pow_add, Nat.add_sub_of_le hjN]
    rw [map_mul, ← polyEquivChart_C k 0, he_c0, hpow, map_mul, mul_assoc,
      ← mul_assoc (e.symm (s ^ j)), hX_inv j, one_mul, ← map_mul]
  have halg_inj : fIn (algebraMap (Polynomial k) L) := IsLocalization.injective L
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero))
  refine ⟨?_, ?_⟩
  ·
    rintro ⟨r0, r1⟩ ⟨r0', r1'⟩ heq; obtain ⟨p, hp⟩ : ∃ p, pEC k 0 p = r0 - r0' :=
      ⟨(pEC k 0).symm (r0 - r0'), (pEC k 0).apply_symm_apply _⟩
    obtain ⟨q, hq⟩ : ∃ q, pEC k 1 q = r1 - r1' :=
      ⟨(pEC k 1).symm (r1 - r1'), (pEC k 1).apply_symm_apply _⟩
    have hsub : c0ToI k (pEC k 0 (pX * p)) =
        c1ToI k (pEC k 1 q) := by
      rw [map_mul, pEqX, hp, hq, mul_sub, map_sub, map_sub]
      exact sub_eq_sub_iff_sub_eq_sub.mp (sub_eq_zero.mp (by
        have := sub_eq_zero.mpr heq; ring_nf at this ⊢; exact this))
    let N := q.natDegree
    have hpoly : pX * p * pX ^ N =
        ∑ j ∈ q.support, pC (q.coeff j) * pX ^ (N - j) := by
      apply halg_inj; rw [map_mul, ← he_c0, hsub, he_c1_mul q N le_rfl]
    have hp0 : p = 0 := by
      ext m
      have hc := congrArg (fun f : Polynomial k => f.coeff (m + N + 1)) hpoly
      have hl : (pX * p * pX ^ N).coeff (m + N + 1) = p.coeff m := by
        rw [mul_comm (pX : Polynomial k) p, mul_assoc, ← pow_succ',
          show m + N + 1 = m + (N + 1) by omega, Polynomial.coeff_mul_X_pow]
      have hr : (∑ j ∈ q.support, pC (q.coeff j) * pX ^ (N - j)).coeff
          (m + N + 1) = 0 := by
        rw [Polynomial.finsetSum_coeff]; refine Finset.sum_eq_zero fun j _ => ?_
        rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
      exact hl.symm.trans (hc.trans hr)
    have hq0 : q = 0 := by
      ext j
      by_cases hj : j ∈ q.support
      · have hjN : j ≤ N := Polynomial.le_natDegree_of_mem_supp j hj
        have hc := congrArg (fun f : Polynomial k => f.coeff (N - j)) hpoly
        rw [hp0, mul_zero, zero_mul, Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc
        have hsum : ∑ i ∈ q.support,
            (pC (q.coeff i) * pX ^ (N - i)).coeff (N - j) = q.coeff j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro i hi hij
            have hiN : i ≤ N := Polynomial.le_natDegree_of_mem_supp i hi
            rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
          · intro hnj; exact absurd hj hnj
        exact (hc.trans hsum).symm
      · exact Polynomial.notMem_support_iff.mp hj
    have hr0 : r0 = r0' := sub_eq_zero.mp (by rw [← hp, hp0, map_zero])
    have hr1 : r1 = r1' := sub_eq_zero.mp (by rw [← hq, hq0, map_zero])
    exact Prod.ext hr0 hr1
  ·
    intro z; obtain ⟨f, ⟨_, N, rfl⟩, hf⟩ := IsLocalization.exists_mk'_eq
      (sPw (pX : Polynomial k)) (e.symm z)
    let p : Polynomial k := ∑ m ∈ f.support.filter (fun m => N + 1 ≤ m),
      pC (f.coeff m) * pX ^ (m - (N + 1))
    let q : Polynomial k := -(∑ m ∈ f.support.filter (fun m => m ≤ N),
      pC (f.coeff m) * pX ^ (N - m))
    refine ⟨(pEC k 0 p, pEC k 1 q), ?_⟩
    have hqN : q.natDegree ≤ N := by
      rw [Polynomial.natDegree_neg]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
      by_cases hc : f.coeff m = 0
      · simp [hc]
      · rw [Polynomial.natDegree_C_mul_X_pow _ _ hc]; omega
    apply e.symm.injective; apply (IsLocalization.map_units L
      (⟨pX ^ N, ⟨N, rfl⟩⟩ : sPw (pX : Polynomial k))).mul_right_cancel
    change (e.symm (c0ToI k (cVar k 0 * pEC k 0 p) -
        c1ToI k (pEC k 1 q))) * algebraMap (Polynomial k) L (pX ^ N) =
      e.symm z * algebraMap (Polynomial k) L (pX ^ N)
    have hzf : e.symm z * algebraMap (Polynomial k) L (pX ^ N) =
        algebraMap (Polynomial k) L f := by
      rw [← hf]; exact IsLocalization.mk'_spec L f (⟨pX ^ N, ⟨N, rfl⟩⟩ : sPw (pX : Polynomial k))
    rw [← pEqX k 0, ← map_mul, map_sub, sub_mul, he_c0, he_c1_mul q N hqN, hzf,
      ← map_mul, ← map_sub]
    congr 1
    ext m; simp only [Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
    have h1 : (∑ i ∈ f.support.filter (fun i => N + 1 ≤ i),
        (pX * (pC (f.coeff i) * pX ^ (i - (N + 1))) *
          pX ^ N).coeff m) = if N + 1 ≤ m then f.coeff m else 0 := by
      have hsimp : ∀ i ∈ f.support.filter (fun i => N + 1 ≤ i),
          (pX * (pC (f.coeff i) * pX ^ (i - (N + 1))) *
            pX ^ N).coeff m = if m = i then f.coeff i else 0 := by
        intro i hi
        have hiN : N + 1 ≤ i := (Finset.mem_filter.mp hi).2
        have hmul : pX * (pC (f.coeff i) * pX ^ (i - (N + 1))) *
            pX ^ N = pC (f.coeff i) * pX ^ i := by
          rw [mul_left_comm (pX : Polynomial k), mul_assoc, mul_assoc, ← pow_add,
            ← pow_succ', show i - (N + 1) + N + 1 = i by omega]
        rw [hmul, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_congr rfl hsimp]
      split_ifs with hm
      · by_cases hms : m ∈ f.support
        · rw [Finset.sum_eq_single m (fun i _ him => if_neg him.symm)
            (fun h => absurd (Finset.mem_filter.mpr ⟨hms, hm⟩) h), if_pos rfl]
        · rw [Polynomial.notMem_support_iff.mp hms]
          exact Finset.sum_eq_zero fun i hi =>
            if_neg (fun hmi : m = i => hms (hmi ▸ (Finset.mem_filter.mp hi).1))
      · exact Finset.sum_eq_zero fun i hi => if_neg (by have := (Finset.mem_filter.mp hi).2; omega)
    have h1' : (pX * p * pX ^ N).coeff m =
        if N + 1 ≤ m then f.coeff m else 0 := by
      simpa only [p, Finset.mul_sum, Finset.sum_mul, Polynomial.finsetSum_coeff] using h1
    have h2 : (∑ j ∈ q.support, (pC (q.coeff j) * pX ^ (N - j)).coeff m) =
        if m ≤ N then -f.coeff m else 0 := by
      have hqc : ∀ j ≤ N, q.coeff j = -f.coeff (N - j) := fun j hj => by
        simp only [q, Polynomial.coeff_neg, Polynomial.finsetSum_coeff,
          Polynomial.coeff_C_mul_X_pow, neg_inj]
        by_cases hs : N - j ∈ f.support
        · rw [Finset.sum_eq_single (N - j)]
          · rw [if_pos (by omega)]
          · intro i hi hij
            have hiN : i ≤ N := (Finset.mem_filter.mp hi).2
            rw [if_neg (by omega)]
          · intro h; exact absurd (Finset.mem_filter.mpr ⟨hs, by omega⟩) h
        · rw [Polynomial.notMem_support_iff.mp hs]
          refine Finset.sum_eq_zero fun i hi => if_neg fun hij => hs ?_
          have hiN : i ≤ N := (Finset.mem_filter.mp hi).2
          have : i = N - j := by omega
          exact this ▸ (Finset.mem_filter.mp hi).1
      split_ifs with hm
      · by_cases hjs : N - m ∈ q.support
        · rw [Finset.sum_eq_single (N - m)]
          · rw [Polynomial.coeff_C_mul_X_pow, if_pos (by omega), hqc (N - m) (by omega),
              show N - (N - m) = m by omega]
          · intro j hj hjm
            have hjN : j ≤ N := (Polynomial.le_natDegree_of_mem_supp j hj).trans hqN
            rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
          · intro h; exact absurd hjs h
        · have h0 : q.coeff (N - m) = 0 := Polynomial.notMem_support_iff.mp hjs
          rw [hqc (N - m) (by omega), show N - (N - m) = m by omega] at h0
          rw [h0]; refine Finset.sum_eq_zero fun j hj => ?_
          have hjN : j ≤ N := (Polynomial.le_natDegree_of_mem_supp j hj).trans hqN
          rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h => hjs (by
            have : j = N - m := by omega
            exact this ▸ hj))]
      · refine Finset.sum_eq_zero fun j _ => ?_
        rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
    rw [h1', h2]
    by_cases hm : m ≤ N
    · rw [if_pos hm, if_neg (by omega), zero_sub, neg_neg]
    · rw [if_neg hm, if_pos (by omega), sub_zero]
end P1Charts
end S2a
open AlgebraicGeometry CategoryTheory Limits Pretriangulated
open TopologicalSpace Opposite
namespace S2b
open OMA.S_mo_195102 S2a
universe u
section P1Cohomology
variable (k : Type u) [Field k]
def rRes {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) :
    X.ringCatSheaf.obj.obj (op U) →+* X.ringCatSheaf.obj.obj (op V) :=
  (X.ringCatSheaf.obj.map (hLE h).op).hom
def mRes {X : Scheme.{u}} (M : X.Modules) {U V : X.Opens} (h : V ≤ U)
    (m : M.val.obj (op U)) : M.val.obj (op V) :=
  (M.val.map (hLE h).op).hom m
lemma rRc {X : Scheme.{u}} {U V W : X.Opens} (hVW : W ≤ V) (hUV : V ≤ U)
    (r : X.ringCatSheaf.obj.obj (op U)) :
    rRes hVW (rRes hUV r) = rRes (hVW.trans hUV) r :=
  congrArg (fun φ => (RingCat.Hom.hom φ) r)
    (X.ringCatSheaf.obj.map_comp (hLE hUV).op (hLE hVW).op).symm
lemma mRc {X : Scheme.{u}} (M : X.Modules) {U V W : X.Opens} (hVW : W ≤ V) (hUV : V ≤ U)
    (m : M.val.obj (op U)) :
    mRes M hVW (mRes M hUV m) = mRes M (hVW.trans hUV) m :=
  congrArg (fun φ => (ModuleCat.Hom.hom φ) m) (M.val.map_comp (hLE hUV).op (hLE hVW).op).symm
lemma mRs {X : Scheme.{u}} (M : X.Modules) {U V : X.Opens} (h : V ≤ U)
    (r : X.ringCatSheaf.obj.obj (op U)) (m : M.val.obj (op U)) :
    mRes M h (r • m) = rRes h r • mRes M h m :=
  map_smul (M.val.map (hLE h).op).hom r m
lemma mRes_a {X : Scheme.{u}} (M : X.Modules) {U V : X.Opens} (h : V ≤ U)
    (a b : M.val.obj (op U)) : mRes M h (a + b) = mRes M h a + mRes M h b :=
  map_add (M.val.map (hLE h).op).hom a b
lemma mSmC {X : Scheme.{u}} (M : X.Modules) {W : X.Opens}
    (a b : X.ringCatSheaf.obj.obj (op W)) (m : M.val.obj (op W)) :
    a • (b • m) = b • (a • m) := by
  rw [← mul_smul, ← mul_smul]
  let a0 : Γ(X, W) := a; let b0 : Γ(X, W) := b
  exact congrArg (· • m) (mul_comm a0 b0)
lemma mRes_0 {X : Scheme.{u}} (M : X.Modules) {U V : X.Opens} (h : V ≤ U) : mRes M h 0 = 0 :=
  map_zero (M.val.map (hLE h).op).hom
lemma mHR {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N) {U V : X.Opens} (h : V ≤ U)
    (m : M.val.obj (op U)) :
    (f.val.app (op V)).hom (mRes M h m) = mRes N h ((f.val.app (op U)).hom m) :=
  congrArg (fun φ => (ModuleCat.Hom.hom φ) m) (f.val.naturality (hLE h).op)
lemma mEq2 {X : Scheme.{u}} (M : X.Modules) {U0 U1 W : X.Opens}
    (hcov : U0 ⊔ U1 = ⊤) {a b : M.val.obj (op W)}
    (h0 : mRes M ilR (U := W) (V := U0 ⊓ W) a = mRes M ilR b)
    (h1 : mRes M ilR (U := W) (V := U1 ⊓ W) a = mRes M ilR b) :
    a = b := by
  let F : ULift.{u} Bool → X.Opens := fun i => cond i.down (U1 ⊓ W) (U0 ⊓ W)
  have hsup : iSup F = W := by
    apply le_antisymm
    · refine iSup_le fun ⟨i⟩ => ?_; cases i <;> exact ilR
    · intro x hx
      have htop : x ∈ U0 ⊔ U1 := hcov.symm ▸ trivial
      rcases htop with hx0 | hx1
      · exact Opens.mem_iSup.mpr ⟨⟨false⟩, hx0, hx⟩
      · exact Opens.mem_iSup.mpr ⟨⟨true⟩, hx1, hx⟩
  let sf : ∀ i, M.presheaf.obj (op (F i)) := fun i => mRes M (le_iSup F i |>.trans hsup.le) a
  obtain ⟨g, _, huniq⟩ :=
    (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing M.presheaf).mp M.isSheaf F sf (fun _ _ => by
      change mRes M _ (mRes M _ a) = mRes M _ (mRes M _ a)
      rw [mRc, mRc])
  have ha : M.presheaf.IsGluing F sf (mRes M hsup.le a) := fun ⟨i⟩ => by
    change mRes M _ (mRes M _ a) = _; rw [mRc]
  have hb : M.presheaf.IsGluing F sf (mRes M hsup.le b) := fun ⟨i⟩ => by
    change mRes M _ (mRes M _ b) = _
    rw [mRc]; cases i
    · exact h0.symm
    · exact h1.symm
  have heq : mRes M hsup.le a = mRes M hsup.le b := (huniq _ ha).trans (huniq _ hb).symm
  have hid : ∀ z : M.val.obj (op W), mRes M hsup.ge (mRes M hsup.le z) = z := fun z => by
    rw [mRc]; exact congrArg (fun φ => (ModuleCat.Hom.hom φ) z) (M.val.map_id (op W))
  exact (hid a).symm.trans ((congrArg (mRes M hsup.ge) heq).trans (hid b))
lemma mod_glue_two_cover {X : Scheme.{u}} (M : X.Modules) {U0 U1 U01 W : X.Opens}
    (hcov : U0 ⊔ U1 = ⊤) (h01 : U01 = U0 ⊓ U1)
    (a0 : M.val.obj (op (U0 ⊓ W))) (a1 : M.val.obj (op (U1 ⊓ W)))
    (hcompat : mRes M (show U01 ⊓ W ≤ U0 ⊓ W by rw [h01]; exact inf_le_inf_right W ilL)
        a0 = mRes M (show U01 ⊓ W ≤ U1 ⊓ W by rw [h01]; exact inf_le_inf_right W ilR)
        a1) :
    ∃ a : M.val.obj (op W), mRes M (ilR : U0 ⊓ W ≤ W) a = a0 ∧
      mRes M (ilR : U1 ⊓ W ≤ W) a = a1 := by
  let F : ULift.{u} Bool → X.Opens := fun i => cond i.down (U1 ⊓ W) (U0 ⊓ W)
  have hsup : iSup F = W := by
    apply le_antisymm
    · refine iSup_le fun ⟨i⟩ => ?_; cases i <;> exact ilR
    · intro x hx
      have htop : x ∈ U0 ⊔ U1 := hcov.symm ▸ trivial
      rcases htop with hx0 | hx1
      · exact Opens.mem_iSup.mpr ⟨⟨false⟩, hx0, hx⟩
      · exact Opens.mem_iSup.mpr ⟨⟨true⟩, hx1, hx⟩
  let sf : ∀ i, M.presheaf.obj (op (F i)) := fun ⟨i⟩ =>
    match i with
    | false => a0
    | true => a1
  have hsf : M.presheaf.IsCompatible F sf := by
    rintro ⟨i⟩ ⟨j⟩
    cases i <;> cases j
    · rfl
    · have hle : (U0 ⊓ W) ⊓ (U1 ⊓ W) ≤ U01 ⊓ W := fun _ ⟨⟨hx0, hxW⟩, ⟨hx1, _⟩⟩ =>
        ⟨h01.symm ▸ ⟨hx0, hx1⟩, hxW⟩
      have hl : mRes M ilL a0 =
          mRes M hle (mRes M (by rw [h01]; exact inf_le_inf_right W ilL) a0) :=
        (mRc M hle _ a0).symm
      have hr : mRes M ilR a1 =
          mRes M hle (mRes M (by rw [h01]; exact inf_le_inf_right W ilR) a1) :=
        (mRc M hle _ a1).symm
      exact hl.trans ((congrArg (mRes M hle) hcompat).trans hr.symm)
    · have hle : (U1 ⊓ W) ⊓ (U0 ⊓ W) ≤ U01 ⊓ W := fun _ ⟨⟨hx1, hxW⟩, ⟨hx0, _⟩⟩ =>
        ⟨h01.symm ▸ ⟨hx0, hx1⟩, hxW⟩
      have hl : mRes M ilL a1 =
          mRes M hle (mRes M (by rw [h01]; exact inf_le_inf_right W ilR) a1) :=
        (mRc M hle _ a1).symm
      have hr : mRes M ilR a0 =
          mRes M hle (mRes M (by rw [h01]; exact inf_le_inf_right W ilL) a0) :=
        (mRc M hle _ a0).symm
      exact hl.trans ((congrArg (mRes M hle) hcompat.symm).trans hr.symm)
    · rfl
  obtain ⟨g, hg, _⟩ :=
    (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing M.presheaf).mp M.isSheaf F sf hsf
  refine ⟨mRes M hsup.ge g, ?_, ?_⟩
  · exact (mRc M ilR hsup.ge g).trans (hg ⟨false⟩)
  · exact (mRc M ilR hsup.ge g).trans (hg ⟨true⟩)
section TwistFunctor
variable {X : Scheme.{u}} (U0 U1 U01 : X.Opens) (hcov : U0 ⊔ U1 = ⊤) (h01 : U01 = U0 ⊓ U1)
  (u : (X.ringCatSheaf.obj.obj (op U01))ˣ)
lemma lIL (h01 : U01 = U0 ⊓ U1) (W : X.Opens) : U01 ⊓ W ≤ U0 ⊓ W := by
  rw [h01]; exact inf_le_inf_right W ilL
lemma lIR (h01 : U01 = U0 ⊓ U1) (W : X.Opens) : U01 ⊓ W ≤ U1 ⊓ W := by
  rw [h01]; exact inf_le_inf_right W ilR
abbrev chartProdModInst (M : X.Modules) (W : X.Opens) : Module (X.ringCatSheaf.obj.obj (op W))
      (M.val.obj (op (U0 ⊓ W)) × M.val.obj (op (U1 ⊓ W))) :=
  letI : Module (X.ringCatSheaf.obj.obj (op W)) (M.val.obj (op (U0 ⊓ W))) :=
    Module.compHom _ (rRes (ilR : U0 ⊓ W ≤ W))
  letI : Module (X.ringCatSheaf.obj.obj (op W)) (M.val.obj (op (U1 ⊓ W))) :=
    Module.compHom _ (rRes (ilR : U1 ⊓ W ≤ W))
  Prod.instModule
def TwistSubmod (n : ℤ) (M : X.Modules) (W : X.Opens) : @Submodule (X.ringCatSheaf.obj.obj (op W))
      (M.val.obj (op (U0 ⊓ W)) × M.val.obj (op (U1 ⊓ W))) _ _
      (chartProdModInst U0 U1 M W) :=
  letI := chartProdModInst U0 U1 M W
  { carrier := fun p =>
      rRes (ilL : U01 ⊓ W ≤ U01) ((u ^ n : _) : X.ringCatSheaf.obj.obj (op U01)) •
        mRes M (lIL U0 U1 U01 h01 W) p.1 =
      mRes M (lIR U0 U1 U01 h01 W) p.2
    zero_mem' := by
      change _ • mRes M _ 0 = mRes M _ 0
      rw [mRes_0, mRes_0, smul_zero]
    add_mem' := fun {p q} hp hq => by
      change _ • mRes M _ (p.1 + q.1) = mRes M _ (p.2 + q.2)
      rw [mRes_a, mRes_a, smul_add, hp, hq]
    smul_mem' := fun r {p} hp => by
      let un := rRes (ilL : U01 ⊓ W ≤ U01) ((u ^ n : _) : X.ringCatSheaf.obj.obj (op U01))
      let r01 := rRes (ilR : U01 ⊓ W ≤ W) r
      have hcomm : un * r01 = r01 * un := by
        let a : Γ(X, U01 ⊓ W) := un; let b : Γ(X, U01 ⊓ W) := r01; exact mul_comm a b
      have h1 : mRes M (lIL U0 U1 U01 h01 W) (rRes (ilR : U0 ⊓ W ≤ W) r • p.1) =
          r01 • mRes M (lIL U0 U1 U01 h01 W) p.1 := by
        rw [mRs, rRc]
      have h2 : mRes M (lIR U0 U1 U01 h01 W) (rRes (ilR : U1 ⊓ W ≤ W) r • p.2) =
          r01 • mRes M (lIR U0 U1 U01 h01 W) p.2 := by
        rw [mRs, rRc]
      show un • mRes M (lIL U0 U1 U01 h01 W) (rRes (ilR : U0 ⊓ W ≤ W) r • p.1) =
        mRes M (lIR U0 U1 U01 h01 W) (rRes (ilR : U1 ⊓ W ≤ W) r • p.2)
      rw [h1, h2, ← mul_smul, hcomm, mul_smul]; exact congrArg _ hp }
def twOM (n : ℤ) (M : X.Modules) (W : X.Opens) : ModuleCat.{u} (X.ringCatSheaf.obj.obj (op W)) :=
  letI := chartProdModInst U0 U1 M W
  mOf (X.ringCatSheaf.obj.obj (op W)) (TwistSubmod U0 U1 U01 h01 u n M W)
lemma mRes_id {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) (m : M.val.obj (op U)) :
    mRes M (le_refl U) m = m :=
  congrArg (fun φ => (ModuleCat.Hom.hom φ) m) (M.val.map_id (op U))
lemma two_inf_iSup {X : Scheme.{u}} (U : X.Opens) {ι : Type u} (V : ι → X.Opens) :
    (⨆ i, U ⊓ V i) = U ⊓ iSup V := by
  apply le_antisymm
  · exact iSup_le fun i => iiL U (le_iSup V i)
  · rintro x ⟨hU, hx⟩
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact Opens.mem_iSup.mpr ⟨i, hU, hi⟩
def twistRes (n : ℤ) (M : X.Modules) {W V : X.Opens} (h : V ≤ W) : twOM U0 U1 U01 h01 u n M W ⟶
      (rSc (X.ringCatSheaf.obj.map (hLE h).op).hom).obj (twOM U0 U1 U01 h01 u n M V) :=
  let A := twOM U0 U1 U01 h01 u n M W
  let B := (rSc (X.ringCatSheaf.obj.map (hLE h).op).hom).obj (twOM U0 U1 U01 h01 u n M V)
  mHm (X := A) (Y := B)
    { toFun := fun (p : A) =>
        ⟨(mRes M (iiL U0 h) p.1.1, mRes M (iiL U1 h) p.1.2), by
          have h1 := congrArg (mRes M (iiL U01 h)) p.2
          change mRes M _ (rRes _ _ • mRes M _ p.1.1) =
            mRes M _ (mRes M _ p.1.2) at h1
          rw [mRs, rRc, mRc, mRc] at h1; change rRes _ _ • mRes M _ (mRes M _ p.1.1) =
            mRes M _ (mRes M _ p.1.2)
          rw [mRc, mRc]; exact h1⟩
      map_add' := fun (p : A) (q : A) => sEt (Prod.ext (mRes_a _ _ _ _) (mRes_a _ _ _ _))
      map_smul' := fun r (p : A) => sEt (Prod.ext
        (by
          have hs : mRes M (iiL U0 h) (rRes (ilR : U0 ⊓ W ≤ W) r • p.1.1) =
              rRes (ilR : U0 ⊓ V ≤ V) (rRes h r) • mRes M (iiL U0 h) p.1.1 := by
            rw [mRs, rRc, rRc]
          exact hs)
        (by
          have hs : mRes M (iiL U1 h) (rRes (ilR : U1 ⊓ W ≤ W) r • p.1.2) =
              rRes (ilR : U1 ⊓ V ≤ V) (rRes h r) • mRes M (iiL U1 h) p.1.2 := by
            rw [mRs, rRc, rRc]
          exact hs)) }
def twPsh (n : ℤ) (M : X.Modules) :
    PresheafOfModules.{u} X.ringCatSheaf.obj where
  obj U := twOM U0 U1 U01 h01 u n M U.unop
  map i := twistRes U0 U1 U01 h01 u n M (leOfHom i.unop)
  map_id U := by
    apply mEx; apply lEx; intro p; exact sEt (Prod.ext (mRes_id M _ p.1.1) (mRes_id M _ p.1.2))
  map_comp _ _ := by
    apply mEx; apply lEx; intro p
    exact sEt (Prod.ext (mRc M _ _ p.1.1).symm (mRc M _ _ p.1.2).symm)
lemma twSh (n : ℤ) (M : X.Modules) :
    TopCat.Presheaf.IsSheaf (twPsh U0 U1 U01 h01 u n M).presheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]; intro ι V sf hsf
  let F0 : ι → X.Opens := fun i => U0 ⊓ V i
  let F1 : ι → X.Opens := fun i => U1 ⊓ V i
  have hsup0 : iSup F0 = U0 ⊓ iSup V := two_inf_iSup U0 V
  have hsup1 : iSup F1 = U1 ⊓ iSup V := two_inf_iSup U1 V
  let sf0 : ∀ i, M.presheaf.obj (op (F0 i)) := fun i => (sf i).1.1
  let sf1 : ∀ i, M.presheaf.obj (op (F1 i)) := fun i => (sf i).1.2
  have hcomp0 : M.presheaf.IsCompatible F0 sf0 := fun i j => by
    have hij := congrArg (fun p => p.1.1) (hsf i j)
    have hl : F0 i ⊓ F0 j ≤ U0 ⊓ (V i ⊓ V j) := fun x ⟨⟨h0, hi⟩, ⟨_, hj⟩⟩ => ⟨h0, hi, hj⟩
    change mRes M _ (sf i).1.1 = mRes M _ (sf j).1.1
    rw [← mRc M hl (iiL U0 ilL), ← mRc M hl (iiL U0 ilR)]; exact congrArg (mRes M hl) hij
  have hcomp1 : M.presheaf.IsCompatible F1 sf1 := fun i j => by
    have hij := congrArg (fun p => p.1.2) (hsf i j)
    have hl : F1 i ⊓ F1 j ≤ U1 ⊓ (V i ⊓ V j) := fun x ⟨⟨h1, hi⟩, ⟨_, hj⟩⟩ => ⟨h1, hi, hj⟩
    change mRes M _ (sf i).1.2 = mRes M _ (sf j).1.2
    rw [← mRc M hl (iiL U1 ilL), ← mRc M hl (iiL U1 ilR)]; exact congrArg (mRes M hl) hij
  obtain ⟨g0, hg0, hu0⟩ :=
    (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing M.presheaf).mp M.isSheaf F0 sf0 hcomp0
  obtain ⟨g1, hg1, hu1⟩ :=
    (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing M.presheaf).mp M.isSheaf F1 sf1 hcomp1
  let a0 : M.val.obj (op (U0 ⊓ iSup V)) := mRes M hsup0.ge g0
  let a1 : M.val.obj (op (U1 ⊓ iSup V)) := mRes M hsup1.ge g1
  have ha0 : ∀ i, mRes M (iiL U0 (le_iSup V i)) a0 = (sf i).1.1 := fun i =>
    (mRc M _ hsup0.ge g0).trans (hg0 i)
  have ha1 : ∀ i, mRes M (iiL U1 (le_iSup V i)) a1 = (sf i).1.2 := fun i =>
    (mRc M _ hsup1.ge g1).trans (hg1 i)
  have hmem : rRes (ilL : U01 ⊓ iSup V ≤ U01) ((u ^ n : _) : X.ringCatSheaf.obj.obj (op U01)) •
      mRes M (lIL U0 U1 U01 h01 (iSup V)) a0 =
      mRes M (lIR U0 U1 U01 h01 (iSup V)) a1 := by
    let F01 : ι → X.Opens := fun i => U01 ⊓ V i
    have hsup01 : iSup F01 = U01 ⊓ iSup V := two_inf_iSup U01 V
    let sf01 : ∀ i, M.presheaf.obj (op (F01 i)) := fun i =>
      mRes M (lIR U0 U1 U01 h01 (V i)) (sf i).1.2
    have hc01 : M.presheaf.IsCompatible F01 sf01 := fun i j => by
      have hij := congrArg (fun p => p.1.2) (hsf i j)
      have hl : F01 i ⊓ F01 j ≤ U01 ⊓ (V i ⊓ V j) := fun x ⟨⟨h, hi⟩, ⟨_, hj⟩⟩ => ⟨h, hi, hj⟩
      change mRes M _ (mRes M _ (sf i).1.2) = mRes M _ (mRes M _ (sf j).1.2)
      rw [mRc, mRc, ← mRc M (hl.trans (lIR U0 U1 U01 h01 _)) (iiL U1 ilL),
        ← mRc M (hl.trans (lIR U0 U1 U01 h01 _)) (iiL U1 ilR)]
      exact congrArg _ hij
    obtain ⟨_, _, hun⟩ :=
      (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing M.presheaf).mp M.isSheaf F01 sf01 hc01
    let lhs := rRes (ilL : U01 ⊓ iSup V ≤ U01) ((u ^ n : _) : X.ringCatSheaf.obj.obj (op U01)) •
      mRes M (lIL U0 U1 U01 h01 (iSup V)) a0
    let rhs := mRes M (lIR U0 U1 U01 h01 (iSup V)) a1
    have hlhs : M.presheaf.IsGluing F01 sf01 (mRes M hsup01.le lhs) := fun i => by
      change mRes M _ (mRes M _ lhs) = _
      rw [mRc]; dsimp only [lhs]
      rw [mRs, rRc, mRc, ← mRc M (lIL U0 U1 U01 h01 (V i)) (iiL U0 (le_iSup V i)), ha0 i]
      exact (sf i).2
    have hrhs : M.presheaf.IsGluing F01 sf01 (mRes M hsup01.le rhs) := fun i => by
      change mRes M _ (mRes M _ rhs) = _
      rw [mRc]; dsimp only [rhs]
      rw [mRc, ← mRc M (lIR U0 U1 U01 h01 (V i)) (iiL U1 (le_iSup V i)), ha1 i]
    have heq := (hun _ hlhs).trans (hun _ hrhs).symm
    have hid : ∀ z : M.val.obj (op (U01 ⊓ iSup V)),
        mRes M hsup01.ge (mRes M hsup01.le z) = z := fun z =>
      (mRc M hsup01.ge hsup01.le z).trans
        (congrArg (fun φ => (ModuleCat.Hom.hom φ) z) (M.val.map_id _))
    exact (hid lhs).symm.trans ((congrArg (mRes M hsup01.ge) heq).trans (hid rhs))
  refine ⟨⟨(a0, a1), hmem⟩, fun i => sEt (Prod.ext (ha0 i) (ha1 i)), fun y hy => ?_⟩
  refine sEt (Prod.ext ?_ ?_)
  · have hy0 : M.presheaf.IsGluing F0 sf0 (mRes M hsup0.le y.1.1) := fun i =>
      (mRc M _ hsup0.le y.1.1).trans (congrArg (fun p => p.1.1) (hy i))
    have h0eq := hu0 _ hy0
    have hid : mRes M hsup0.ge (mRes M hsup0.le y.1.1) = y.1.1 := (mRc M _ _ y.1.1).trans
        (congrArg (fun φ => (ModuleCat.Hom.hom φ) y.1.1) (M.val.map_id _))
    exact hid.symm.trans (congrArg (mRes M hsup0.ge) h0eq)
  · have hy1 : M.presheaf.IsGluing F1 sf1 (mRes M hsup1.le y.1.2) := fun i =>
      (mRc M _ hsup1.le y.1.2).trans (congrArg (fun p => p.1.2) (hy i))
    have h1eq := hu1 _ hy1
    have hid : mRes M hsup1.ge (mRes M hsup1.le y.1.2) = y.1.2 := (mRc M _ _ y.1.2).trans
        (congrArg (fun φ => (ModuleCat.Hom.hom φ) y.1.2) (M.val.map_id _))
    exact hid.symm.trans (congrArg (mRes M hsup1.ge) h1eq)
def twistMap (n : ℤ) {M N : X.Modules} (f : M ⟶ N) :
    (⟨twPsh U0 U1 U01 h01 u n M, twSh U0 U1 U01 h01 u n M⟩ : X.Modules) ⟶
    ⟨twPsh U0 U1 U01 h01 u n N, twSh U0 U1 U01 h01 u n N⟩ where
  val :=
    { app := fun U => mHm
        { toFun := fun p =>
            ⟨((f.val.app (op (U0 ⊓ U.unop))).hom p.1.1,
              (f.val.app (op (U1 ⊓ U.unop))).hom p.1.2), by
              change _ • mRes N _ ((f.val.app _).hom p.1.1) =
                mRes N _ ((f.val.app _).hom p.1.2)
              rw [← mHR, ← mHR, ← map_smul, p.2]⟩
          map_add' := fun p q => sEt (Prod.ext (map_add _ _ _) (map_add _ _ _))
          map_smul' := fun r p => sEt (Prod.ext
            (map_smul (f.val.app (op (U0 ⊓ U.unop))).hom (rRes ilR r) p.1.1)
            (map_smul (f.val.app (op (U1 ⊓ U.unop))).hom (rRes ilR r) p.1.2)) }
      naturality := fun _ => by
        apply mEx; apply lEx; intro p; exact sEt (Prod.ext (mHR f _ p.1.1) (mHR f _ p.1.2)) }
def twGen (n : ℤ) : X.Modules ⥤ X.Modules where
  obj M := ⟨twPsh U0 U1 U01 h01 u n M, twSh U0 U1 U01 h01 u n M⟩
  map f := twistMap U0 U1 U01 h01 u n f
  map_id _ := by apply sEx; ext _ _ : 3; rfl
  map_comp _ _ := by apply sEx; ext _ _ : 3; rfl
private instance twistGen_additive (n : ℤ) : (twGen U0 U1 U01 h01 u n).Additive where
  map_add := by intros; apply sEx; ext _ _ : 3; rfl
def twistZeroToM (M : X.Modules) :
    M ⟶ (twGen U0 U1 U01 h01 u 0).obj M where
  val :=
    { app := fun U => mHm
        { toFun := fun m =>
            ⟨(mRes M ilR m, mRes M ilR m), by
              change rRes _ ((u ^ (0 : ℤ) : _) : X.ringCatSheaf.obj.obj (op U01)) •
                mRes M _ (mRes M _ m) = mRes M _ (mRes M _ m)
              rw [zpow_zero, Units.val_one, map_one, one_smul, mRc, mRc]⟩
          map_add' := fun a b => sEt (Prod.ext (mRes_a _ _ _ _) (mRes_a _ _ _ _))
          map_smul' := fun r m => sEt (Prod.ext (mRs _ _ _ _) (mRs _ _ _ _)) }
      naturality := fun _ => by
        apply mEx; apply lEx; intro m; exact sEt (Prod.ext ((mRc M _ _ m).trans (mRc M _ _ m).symm)
          ((mRc M _ _ m).trans (mRc M _ _ m).symm)) }
lemma isIso_twistZeroToM (hcov : U0 ⊔ U1 = ⊤) (M : X.Modules) :
    IsIso (twistZeroToM U0 U1 U01 h01 u M) := by
  let toM := twistZeroToM U0 U1 U01 h01 u M
  have hbij : ∀ U : X.Opensᵒᵖ, fBj (toM.val.app U).hom := fun U => ⟨fun a b hab => mEq2 M hcov
        (congrArg (fun p => p.1.1) hab) (congrArg (fun p => p.1.2) hab),
     fun p => by
      have hp : mRes M (lIL U0 U1 U01 h01 U.unop) p.1.1 =
          mRes M (lIR U0 U1 U01 h01 U.unop) p.1.2 := by
        have h2 := p.2
        change rRes _ ((u ^ (0 : ℤ) : _) : X.ringCatSheaf.obj.obj (op U01)) • _ = _ at h2
        rwa [zpow_zero, Units.val_one, map_one, one_smul] at h2
      obtain ⟨a, ha0, ha1⟩ := mod_glue_two_cover M hcov h01 p.1.1 p.1.2 hp
      exact ⟨a, sEt (Prod.ext ha0 ha1)⟩⟩
  let invApp : ∀ U : X.Opensᵒᵖ, ((twGen U0 U1 U01 h01 u 0).obj M).val.obj U ⟶ M.val.obj U :=
    fun U => (LinearEquiv.ofBijective (toM.val.app U).hom (hbij U)).symm.toModuleIso.hom
  have hleft : ∀ (U : X.Opensᵒᵖ) m, (invApp U).hom ((toM.val.app U).hom m) = m := fun U m =>
    (LinearEquiv.ofBijective (toM.val.app U).hom (hbij U)).symm_apply_apply m
  have hright : ∀ (U : X.Opensᵒᵖ) p, (toM.val.app U).hom ((invApp U).hom p) = p := fun U p =>
    (LinearEquiv.ofBijective (toM.val.app U).hom (hbij U)).apply_symm_apply p
  refine ⟨⟨{ val :=
      { app := invApp
        naturality := fun {U V} i => by
          apply mEx; apply lEx; intro p; apply (hbij V).1
          have hn := mHR toM (leOfHom i.unop) ((invApp U).hom p)
          have hl : (toM.val.app V).hom
              ((invApp V).hom (mRes ((twGen U0 U1 U01 h01 u 0).obj M) (leOfHom i.unop) p)) =
              mRes ((twGen U0 U1 U01 h01 u 0).obj M) (leOfHom i.unop) p := hright V _
          have hr : (toM.val.app V).hom (mRes M (leOfHom i.unop) ((invApp U).hom p)) =
              mRes ((twGen U0 U1 U01 h01 u 0).obj M) (leOfHom i.unop) p :=
            hn.trans (congrArg (mRes ((twGen U0 U1 U01 h01 u 0).obj M) (leOfHom i.unop))
              (hright U p))
          exact hl.trans hr.symm } },
    by apply sEx; ext U m : 3; exact hleft U m,
    by apply sEx; ext U p : 3; exact hright U p⟩⟩
def twZero (hcov : U0 ⊔ U1 = ⊤) : twGen U0 U1 U01 h01 u 0 ≅ 𝟭 X.Modules := (NatIso.ofComponents
    (fun M =>
      letI := isIso_twistZeroToM U0 U1 U01 h01 u hcov M
      asIso (twistZeroToM U0 U1 U01 h01 u M))
    (fun f => by
      apply sEx; ext U m : 3; exact sEt (Prod.ext (mHR f ilR m).symm (mHR f ilR m).symm))).symm
def tCpH (m n : ℤ) (M : X.Modules) :
    (twGen U0 U1 U01 h01 u n).obj ((twGen U0 U1 U01 h01 u m).obj M) ⟶
    (twGen U0 U1 U01 h01 u (m + n)).obj M where
  val :=
    { app := fun U => mHm
        { toFun := fun q =>
            let h00 : U0 ⊓ U.unop ≤ U0 ⊓ (U0 ⊓ U.unop) := fun _ hx => ⟨hx.1, hx⟩
            let h11 : U1 ⊓ U.unop ≤ U1 ⊓ (U1 ⊓ U.unop) := fun _ hx => ⟨hx.1, hx⟩
            ⟨(mRes M h00 q.1.1.1.1, mRes M h11 q.1.2.1.2), by
              have hl1 : U01 ⊓ U.unop ≤ U1 ⊓ (U0 ⊓ U.unop) :=
                fun _ hx => ⟨(h01 ▸ hx.1).2, (h01 ▸ hx.1).1, hx.2⟩
              have hr1 : U01 ⊓ U.unop ≤ U1 ⊓ (U1 ⊓ U.unop) :=
                fun _ hx => ⟨(h01 ▸ hx.1).2, (h01 ▸ hx.1).2, hx.2⟩
              have hq2' : rRes (ilL : U01 ⊓ U.unop ≤ U01)
                    ((u ^ n : _) : X.ringCatSheaf.obj.obj (op U01)) •
                  mRes M hl1 q.1.1.1.2 = mRes M hr1 q.1.2.1.2 := by
                have h1a : U01 ⊓ U.unop ≤ U1 ⊓ (U01 ⊓ U.unop) := fun _ hx => ⟨(h01 ▸ hx.1).2, hx⟩
                have hraw := congrArg (mRes M h1a) (congrArg (fun p => p.1.2) q.2)
                have hlhs := (mRs M h1a (rRes (ilR : U1 ⊓ (U01 ⊓ U.unop) ≤ U01 ⊓ U.unop)
                      (rRes (ilL : U01 ⊓ U.unop ≤ U01)
                        ((u ^ n : _) : X.ringCatSheaf.obj.obj (op U01))))
                    (mRes M (iiL U1 (lIL U0 U1 U01 h01 U.unop)) q.1.1.1.2)).trans
                  (congrArg₂ (· • ·) ((rRc h1a ilR _).trans (rRc _ ilL _)) (mRc M h1a _ q.1.1.1.2))
                exact hlhs.symm.trans (hraw.trans (mRc M h1a _ q.1.2.1.2))
              have h0a : U01 ⊓ U.unop ≤ U01 ⊓ (U0 ⊓ U.unop) :=
                fun _ hx => ⟨hx.1, (h01 ▸ hx.1).1, hx.2⟩
              have hq1_0 : rRes (ilL : U01 ⊓ (U0 ⊓ U.unop) ≤ U01)
                  ((u ^ m : _) : X.ringCatSheaf.obj.obj (op U01)) •
                  mRes M (lIL U0 U1 U01 h01 (U0 ⊓ U.unop)) q.1.1.1.1 =
                mRes M (lIR U0 U1 U01 h01 (U0 ⊓ U.unop)) q.1.1.1.2 := q.1.1.2
              have hq1 := (mRs M h0a _ _).symm.trans (congrArg (mRes M h0a) hq1_0)
              rw [rRc, mRc, mRc] at hq1
              change rRes _ ((u ^ (m + n) : _) : X.ringCatSheaf.obj.obj (op U01)) •
                mRes M _ (mRes M h00 q.1.1.1.1) =
                mRes M _ (mRes M h11 q.1.2.1.2)
              have hum : ((u ^ (m + n) : _) : X.ringCatSheaf.obj.obj (op U01)) =
                  (u ^ n : _) * (u ^ m : _) := by rw [add_comm, zpow_add, Units.val_mul]
              rw [hum, map_mul, mul_smul, mRc, mRc]; exact (congrArg (_ • ·) hq1).trans hq2'⟩
          map_add' := fun a b => sEt (Prod.ext (mRes_a _ _ _ _) (mRes_a _ _ _ _))
          map_smul' := fun r q => by
            let h00 : U0 ⊓ U.unop ≤ U0 ⊓ (U0 ⊓ U.unop) := fun _ hx => ⟨hx.1, hx⟩
            let h11 : U1 ⊓ U.unop ≤ U1 ⊓ (U1 ⊓ U.unop) := fun _ hx => ⟨hx.1, hx⟩
            refine sEt (Prod.ext ?_ ?_)
            · exact (mRs M h00 (rRes (ilR : U0 ⊓ (U0 ⊓ U.unop) ≤ U0 ⊓ U.unop)
                  (rRes (ilR : U0 ⊓ U.unop ≤ U.unop) r)) q.1.1.1.1).trans
                (congrArg (· • mRes M h00 q.1.1.1.1) ((rRc h00 ilR _).trans (rRc _ ilR r)))
            · exact (mRs M h11 (rRes (ilR : U1 ⊓ (U1 ⊓ U.unop) ≤ U1 ⊓ U.unop)
                  (rRes (ilR : U1 ⊓ U.unop ≤ U.unop) r)) q.1.2.1.2).trans
                (congrArg (· • mRes M h11 q.1.2.1.2) ((rRc h11 ilR _).trans (rRc _ ilR r))) }
      naturality := fun _ => by
        apply mEx; apply lEx; intro q
        exact sEt (Prod.ext ((mRc M _ _ q.1.1.1.1).trans (mRc M _ _ q.1.1.1.1).symm)
          ((mRc M _ _ q.1.2.1.2).trans (mRc M _ _ q.1.2.1.2).symm)) }
def twistCompInvFun (m n : ℤ) (M : X.Modules) (W : X.Opens)
    (p : twOM U0 U1 U01 h01 u (m + n) M W) :
    twOM U0 U1 U01 h01 u n ((twGen U0 U1 U01 h01 u m).obj M) W :=
  let h10 : U1 ⊓ (U0 ⊓ W) ≤ U01 := fun _ hx => h01.symm ▸ ⟨hx.2.1, hx.1⟩
  let h01' : U0 ⊓ (U1 ⊓ W) ≤ U01 := fun _ hx => h01.symm ▸ ⟨hx.1, hx.2.1⟩
  let q0 : twOM U0 U1 U01 h01 u m M (U0 ⊓ W) := ⟨(mRes M ilR p.1.1,
      rRes h10 ((u ^ m : _) : X.ringCatSheaf.obj.obj (op U01)) • mRes M ilR p.1.1), by
      change rRes _ _ • mRes M _ (mRes M _ p.1.1) =
        mRes M _ (rRes h10 _ • mRes M _ p.1.1)
      rw [mRs, rRc, mRc, mRc]⟩
  let q1 : twOM U0 U1 U01 h01 u m M (U1 ⊓ W) :=
    ⟨(rRes h01' ((u ^ (-m) : _) : X.ringCatSheaf.obj.obj (op U01)) • mRes M ilR p.1.2,
      mRes M ilR p.1.2), by
      change rRes _ ((u ^ m : _) : X.ringCatSheaf.obj.obj (op U01)) •
        mRes M _ (rRes h01' ((u ^ (-m) : _) : X.ringCatSheaf.obj.obj (op U01)) • mRes M _ p.1.2) =
        mRes M _ (mRes M _ p.1.2)
      rw [mRs, rRc, ← mul_smul, ← map_mul, ← Units.val_mul,
        ← zpow_add, anC, zpow_zero, Units.val_one, map_one, one_smul,
        mRc, mRc]⟩
  ⟨(q0, q1), by
    refine sEt (Prod.ext ?_ ?_)
    · have ha : U0 ⊓ (U01 ⊓ W) ≤ U01 ⊓ W := ilR
      have hp0 : rRes (ilL : U01 ⊓ W ≤ U01) ((u ^ (m + n) : _) : X.ringCatSheaf.obj.obj (op U01)) •
          mRes M (lIL U0 U1 U01 h01 W) p.1.1 =
        mRes M (lIR U0 U1 U01 h01 W) p.1.2 := p.2
      have hp := congrArg (mRes M ha) hp0
      rw [mRs, rRc, mRc, mRc] at hp
      show rRes (ilR : U0 ⊓ (U01 ⊓ W) ≤ U01 ⊓ W)
          (rRes (ilL : U01 ⊓ W ≤ U01) ((u ^ n : _) : X.ringCatSheaf.obj.obj (op U01))) •
          mRes M (iiL U0 (lIL U0 U1 U01 h01 W)) (mRes M (ilR : U0 ⊓ (U0 ⊓ W) ≤ U0 ⊓ W) p.1.1) =
        mRes M (iiL U0 (lIR U0 U1 U01 h01 W))
          (rRes h01' ((u ^ (-m) : _) : X.ringCatSheaf.obj.obj (op U01)) •
            mRes M (ilR : U0 ⊓ (U1 ⊓ W) ≤ U1 ⊓ W) p.1.2)
      rw [rRc, mRc, mRs, rRc, mRc, ← hp,
        ← mul_smul, ← map_mul, ← Units.val_mul, ← zpow_add, neg_add_cancel_left]
    · have hb : U1 ⊓ (U01 ⊓ W) ≤ U01 ⊓ W := ilR
      have hp0 : rRes (ilL : U01 ⊓ W ≤ U01) ((u ^ (m + n) : _) : X.ringCatSheaf.obj.obj (op U01)) •
          mRes M (lIL U0 U1 U01 h01 W) p.1.1 =
        mRes M (lIR U0 U1 U01 h01 W) p.1.2 := p.2
      have hp := congrArg (mRes M hb) hp0
      rw [mRs, rRc, mRc, mRc] at hp
      show rRes (ilR : U1 ⊓ (U01 ⊓ W) ≤ U01 ⊓ W)
          (rRes (ilL : U01 ⊓ W ≤ U01) ((u ^ n : _) : X.ringCatSheaf.obj.obj (op U01))) •
          mRes M (iiL U1 (lIL U0 U1 U01 h01 W))
            (rRes h10 ((u ^ m : _) : X.ringCatSheaf.obj.obj (op U01)) •
              mRes M (ilR : U1 ⊓ (U0 ⊓ W) ≤ U0 ⊓ W) p.1.1) =
        mRes M (iiL U1 (lIR U0 U1 U01 h01 W)) (mRes M (ilR : U1 ⊓ (U1 ⊓ W) ≤ U1 ⊓ W) p.1.2)
      rw [rRc, mRs, rRc, mRc, mRc,
        ← mul_smul, ← map_mul, ← Units.val_mul, ← zpow_add, add_comm n m]
      exact hp⟩
def tCpI (m n : ℤ) (M : X.Modules) : (twGen U0 U1 U01 h01 u (m + n)).obj M ⟶
    (twGen U0 U1 U01 h01 u n).obj ((twGen U0 U1 U01 h01 u m).obj M) where
  val :=
    { app := fun U => mHm
        { toFun := twistCompInvFun U0 U1 U01 h01 u m n M U.unop
          map_add' := fun a b => sEt (Prod.ext (sEt (Prod.ext (mRes_a _ _ a.1.1 b.1.1)
              (by show _ • mRes M _ (a.1.1 + b.1.1) = _ • mRes M _ a.1.1 + _ • mRes M _ b.1.1
                  rw [mRes_a, smul_add])))
            (sEt (Prod.ext
              (by show _ • mRes M _ (a.1.2 + b.1.2) = _ • mRes M _ a.1.2 + _ • mRes M _ b.1.2
                  rw [mRes_a, smul_add])
              (mRes_a _ _ a.1.2 b.1.2))))
          map_smul' := fun r p => sEt (Prod.ext
            (sEt (Prod.ext (mRs _ _ _ p.1.1) (by
              have h10 : U1 ⊓ (U0 ⊓ U.unop) ≤ U01 := fun _ hx => h01.symm ▸ ⟨hx.2.1, hx.1⟩
              let um := rRes h10 ((u ^ m : _) : X.ringCatSheaf.obj.obj (op U01))
              have h : um • mRes M (ilR : U1 ⊓ (U0 ⊓ U.unop) ≤ U0 ⊓ U.unop)
                  (rRes (ilR : U0 ⊓ U.unop ≤ U.unop) r • p.1.1) =
                rRes (ilR : U1 ⊓ (U0 ⊓ U.unop) ≤ U0 ⊓ U.unop)
                  (rRes (ilR : U0 ⊓ U.unop ≤ U.unop) r) •
                  (um • mRes M (ilR : U1 ⊓ (U0 ⊓ U.unop) ≤ U0 ⊓ U.unop) p.1.1) := by
                rw [mRs, rRc]; exact mSmC M _ _ _
              exact h)))
            (sEt (Prod.ext (by
              have h01' : U0 ⊓ (U1 ⊓ U.unop) ≤ U01 := fun _ hx => h01.symm ▸ ⟨hx.1, hx.2.1⟩
              let um := rRes h01' ((u ^ (-m) : _) : X.ringCatSheaf.obj.obj (op U01))
              have h : um • mRes M (ilR : U0 ⊓ (U1 ⊓ U.unop) ≤ U1 ⊓ U.unop)
                  (rRes (ilR : U1 ⊓ U.unop ≤ U.unop) r • p.1.2) =
                rRes (ilR : U0 ⊓ (U1 ⊓ U.unop) ≤ U1 ⊓ U.unop)
                  (rRes (ilR : U1 ⊓ U.unop ≤ U.unop) r) •
                  (um • mRes M (ilR : U0 ⊓ (U1 ⊓ U.unop) ≤ U1 ⊓ U.unop) p.1.2) := by
                rw [mRs, rRc]; exact mSmC M _ _ _
              exact h)
              (mRs _ _ _ p.1.2)))) }
      naturality := fun _ => by
        apply mEx; apply lEx; intro p
        refine sEt (Prod.ext (sEt (Prod.ext ?_ ?_)) (sEt (Prod.ext ?_ ?_)))
        · exact (mRc M _ _ p.1.1).trans (mRc M _ _ p.1.1).symm
        · change rRes _ _ • mRes M _ (mRes M _ p.1.1) =
            mRes M _ (rRes _ _ • mRes M _ p.1.1)
          rw [mRs, rRc, mRc, mRc]
        · change rRes _ _ • mRes M _ (mRes M _ p.1.2) =
            mRes M _ (rRes _ _ • mRes M _ p.1.2)
          rw [mRs, rRc, mRc, mRc]
        · exact (mRc M _ _ p.1.2).trans (mRc M _ _ p.1.2).symm }
def twComp (m n : ℤ) : twGen U0 U1 U01 h01 u m ⋙ twGen U0 U1 U01 h01 u n ≅
    twGen U0 U1 U01 h01 u (m + n) :=
  NatIso.ofComponents (fun M =>
      { hom := tCpH U0 U1 U01 h01 u m n M
        inv := tCpI U0 U1 U01 h01 u m n M
        hom_inv_id := by
          apply sEx; ext U q : 3
          refine sEt (Prod.ext (sEt (Prod.ext ?_ ?_)) (sEt (Prod.ext ?_ ?_)))
          · exact (mRc M _ _ q.1.1.1.1).trans
              (congrArg (fun φ => (ModuleCat.Hom.hom φ) q.1.1.1.1) (M.val.map_id _))
          · have hle : U1 ⊓ (U0 ⊓ U.unop) ≤ U01 ⊓ (U0 ⊓ U.unop) :=
              fun _ hx => ⟨h01.symm ▸ ⟨hx.2.1, hx.1⟩, hx.2⟩
            have hq0 : rRes (ilL : U01 ⊓ (U0 ⊓ U.unop) ≤ U01)
                ((u ^ m : _) : X.ringCatSheaf.obj.obj (op U01)) •
                mRes M (lIL U0 U1 U01 h01 _) q.1.1.1.1 =
              mRes M (lIR U0 U1 U01 h01 _) q.1.1.1.2 := q.1.1.2
            have hq := congrArg (mRes M hle) hq0
            rw [mRs, rRc, mRc, mRc] at hq; refine (congrArg (_ • ·) (mRc M _ _ q.1.1.1.1)).trans ?_
            exact hq.trans (mRes_id M _ q.1.1.1.2)
          · have hle : U0 ⊓ (U1 ⊓ U.unop) ≤ U01 ⊓ (U1 ⊓ U.unop) :=
              fun _ hx => ⟨h01.symm ▸ ⟨hx.1, hx.2.1⟩, hx.2⟩
            have hq0 : rRes (ilL : U01 ⊓ (U1 ⊓ U.unop) ≤ U01)
                ((u ^ m : _) : X.ringCatSheaf.obj.obj (op U01)) •
                mRes M (lIL U0 U1 U01 h01 _) q.1.2.1.1 =
              mRes M (lIR U0 U1 U01 h01 _) q.1.2.1.2 := q.1.2.2
            have hq := congrArg (mRes M hle) hq0
            rw [mRs, rRc, mRc, mRc] at hq; refine (congrArg (_ • ·) (mRc M _ _ q.1.2.1.2)).trans ?_
            rw [← hq, ← mul_smul, ← map_mul, ← Units.val_mul, ← zpow_add,
              naC, zpow_zero, Units.val_one, map_one, one_smul]
            exact mRes_id M _ q.1.2.1.1
          · exact (mRc M _ _ q.1.2.1.2).trans
              (congrArg (fun φ => (ModuleCat.Hom.hom φ) q.1.2.1.2) (M.val.map_id _))
        inv_hom_id := by
          apply sEx; ext U p : 3; exact sEt (Prod.ext ((mRc M _ _ p.1.1).trans
              (congrArg (fun φ => (ModuleCat.Hom.hom φ) p.1.1) (M.val.map_id _)))
            ((mRc M _ _ p.1.2).trans
              (congrArg (fun φ => (ModuleCat.Hom.hom φ) p.1.2) (M.val.map_id _)))) })
    (fun f => by
      apply sEx; ext U q : 3
      exact sEt (Prod.ext (mHR f _ q.1.1.1.1).symm (mHR f _ q.1.2.1.2).symm))
lemma twEqv (hcov : U0 ⊔ U1 = ⊤) (n : ℤ) :
    (twGen U0 U1 U01 h01 u n).IsEquivalence := by
  let F := twGen U0 U1 U01 h01 u n
  let G := twGen U0 U1 U01 h01 u (-n)
  let uIso : 𝟭 X.Modules ≅ F ⋙ G := (twZero U0 U1 U01 h01 u hcov).symm ≪≫
      eqToIso (congrArg (twGen U0 U1 U01 h01 u) (anC n).symm) ≪≫
      (twComp U0 U1 U01 h01 u n (-n)).symm
  let cIso : G ⋙ F ≅ 𝟭 X.Modules := twComp U0 U1 U01 h01 u (-n) n ≪≫
      eqToIso (congrArg (twGen U0 U1 U01 h01 u) (naC n)) ≪≫
      twZero U0 U1 U01 h01 u hcov
  have hF : F.Faithful := ⟨fun {M N} f₁ f₂ h => by
    have h1 : f₁ ≫ uIso.hom.app N = uIso.hom.app M ≫ G.map (F.map f₁) := uIso.hom.naturality f₁
    have h2 : f₂ ≫ uIso.hom.app N = uIso.hom.app M ≫ G.map (F.map f₂) := uIso.hom.naturality f₂
    exact (cancel_mono (uIso.hom.app N)).mp (h1.trans ((congrArg _ (congrArg G.map h)).trans
      h2.symm))⟩
  have hG : G.Faithful := ⟨fun {M N} g₁ g₂ h => by
    have h1 : F.map (G.map g₁) ≫ cIso.hom.app N = cIso.hom.app M ≫ g₁ := cIso.hom.naturality g₁
    have h2 : F.map (G.map g₂) ≫ cIso.hom.app N = cIso.hom.app M ≫ g₂ := cIso.hom.naturality g₂
    exact (cancel_epi (cIso.hom.app M)).mp (h1.symm.trans ((congrArg (· ≫ _) (congrArg F.map
      h)).trans h2))⟩
  have hfull : F.Full :=
    { map_surjective := fun {M N} g =>
        let f : M ⟶ N := uIso.hom.app M ≫ G.map g ≫ uIso.inv.app N
        ⟨f, hG.map_injective ((cancel_epi (uIso.hom.app M)).mp (by
          have hn : f ≫ uIso.hom.app N = uIso.hom.app M ≫ G.map (F.map f) := uIso.hom.naturality f
          refine hn.symm.trans ?_
          dsimp only [f]; rw [cAs, cAs, Iso.inv_hom_id_app]
          exact congrArg (uIso.hom.app M ≫ ·) (cId _)))⟩ }
  have hess : F.EssSurj := ⟨fun M => ⟨G.obj M, ⟨cIso.app M⟩⟩⟩
  exact { }
lemma oImL (U : X.Opens) (W : U.toScheme.Opens) : U.ι ''ᵁ W ≤ U :=
  (Scheme.Hom.image_le_opensRange U.ι W).trans U.opensRange_ι.le
def tR0H (n : ℤ) (M : X.Modules) : (sRf U0.ι).obj ((twGen U0 U1 U01 h01 u n).obj M) ⟶
    (sRf U0.ι).obj M where
  val :=
    { app := fun W =>
        let hW : U0.ι ''ᵁ W.unop ≤ U0 ⊓ U0.ι ''ᵁ W.unop := fun _ hx => ⟨oImL U0 W.unop hx, hx⟩
        let A := ((sRf U0.ι).obj ((twGen U0 U1 U01 h01 u n).obj M)).val.obj W
        let B := ((sRf U0.ι).obj M).val.obj W
        mHm (X := A) (Y := B)
          { toFun := fun (p : A) => mRes M hW p.1.1
            map_add' := fun (a : A) (b : A) => mRes_a M hW a.1.1 b.1.1
            map_smul' := fun r (p : A) => by
              let r' : X.ringCatSheaf.obj.obj (op (U0.ι ''ᵁ W.unop)) :=
                (U0.ι.appIso W.unop).inv.hom r
              have hs : mRes M hW (rRes (ilR : U0 ⊓ _ ≤ _) r' • p.1.1) =
                  r' • mRes M hW p.1.1 := by
                rw [mRs, rRc]
                have hid : rRes (le_refl (U0.ι ''ᵁ W.unop)) r' = r' :=
                  congrArg (fun φ => (RingCat.Hom.hom φ) r') (X.ringCatSheaf.obj.map_id _)
                rw [hid]
              exact hs }
      naturality := fun {W₁ W₂} i => by
        have hle : U0.ι ''ᵁ W₂.unop ≤ U0.ι ''ᵁ W₁.unop := (U0.ι.opensFunctor.map i.unop).le
        apply mEx; apply lEx; intro p
        exact (mRc M _ (iiL U0 hle) p.1.1).trans (mRc M hle _ p.1.1).symm }
def tR0I (n : ℤ) (M : X.Modules) : (sRf U0.ι).obj M ⟶
    (sRf U0.ι).obj ((twGen U0 U1 U01 h01 u n).obj M) where
  val :=
    { app := fun W =>
        let h1 : U1 ⊓ U0.ι ''ᵁ W.unop ≤ U01 := fun _ hx => h01.symm ▸ ⟨oImL U0 W.unop hx.2, hx.1⟩
        let un : X.ringCatSheaf.obj.obj (op U01) := (u ^ n : _)
        let A := ((sRf U0.ι).obj M).val.obj W
        let B := ((sRf U0.ι).obj ((twGen U0 U1 U01 h01 u n).obj M)).val.obj W
        mHm (X := A) (Y := B)
          { toFun := fun (a : A) =>
              let a' : M.val.obj (op (U0.ι ''ᵁ W.unop)) := a
              ⟨(mRes M ilR a', rRes h1 un • mRes M ilR a'), by
                show rRes ilL un •
                    mRes M (lIL U0 U1 U01 h01 _) (mRes M ilR a') =
                  mRes M (lIR U0 U1 U01 h01 _) (rRes h1 un • mRes M ilR a')
                rw [mRs, rRc, mRc, mRc]⟩
            map_add' := fun (a : A) (b : A) => by
              let a' : M.val.obj (op (U0.ι ''ᵁ W.unop)) := a
              let b' : M.val.obj (op (U0.ι ''ᵁ W.unop)) := b
              exact sEt (Prod.ext (mRes_a M ilR a' b')
                ((congrArg _ (mRes_a M ilR a' b')).trans (smul_add _ _ _)))
            map_smul' := fun r (a : A) => by
              let r' : X.ringCatSheaf.obj.obj (op (U0.ι ''ᵁ W.unop)) :=
                (U0.ι.appIso W.unop).inv.hom r
              let a' : M.val.obj (op (U0.ι ''ᵁ W.unop)) := a
              refine sEt (Prod.ext (mRs M ilR r' a') ?_)
              have hcomm : rRes h1 un * rRes (ilR : U1 ⊓ _ ≤ _) r' =
                  rRes (ilR : U1 ⊓ _ ≤ _) r' * rRes h1 un := by
                let x1 : Γ(X, U1 ⊓ U0.ι ''ᵁ W.unop) := rRes h1 un
                let x2 : Γ(X, U1 ⊓ U0.ι ''ᵁ W.unop) := rRes ilR r'
                exact mul_comm x1 x2
              show rRes h1 un • mRes M (ilR : U1 ⊓ _ ≤ _) (r' • a') =
                rRes (ilR : U1 ⊓ _ ≤ _) r' • (rRes h1 un • mRes M (ilR : U1 ⊓ _ ≤ _) a')
              rw [mRs, ← mul_smul, hcomm, mul_smul] }
      naturality := fun {W₁ W₂} i => by
        let un : X.ringCatSheaf.obj.obj (op U01) := (u ^ n : _)
        have hle : U0.ι ''ᵁ W₂.unop ≤ U0.ι ''ᵁ W₁.unop := (U0.ι.opensFunctor.map i.unop).le
        have h1 : U1 ⊓ U0.ι ''ᵁ W₁.unop ≤ U01 :=
          fun _ hx => h01.symm ▸ ⟨oImL U0 W₁.unop hx.2, hx.1⟩
        have h2 : U1 ⊓ U0.ι ''ᵁ W₂.unop ≤ U01 :=
          fun _ hx => h01.symm ▸ ⟨oImL U0 W₂.unop hx.2, hx.1⟩
        apply mEx; apply lEx; intro a
        let a' : M.val.obj (op (U0.ι ''ᵁ W₁.unop)) := a
        refine sEt (Prod.ext ((mRc M ilR hle a').trans (mRc M (iiL U0 hle) ilR a').symm) ?_)
        show rRes h2 un • mRes M ilR (mRes M hle a') =
          mRes M (iiL U1 hle) (rRes h1 un • mRes M ilR a')
        rw [mRs, rRc, mRc, mRc] }
def twRes0 (n : ℤ) : twGen U0 U1 U01 h01 u n ⋙ sRf U0.ι ≅ sRf U0.ι := NatIso.ofComponents (fun M =>
      { hom := tR0H U0 U1 U01 h01 u n M
        inv := tR0I U0 U1 U01 h01 u n M
        hom_inv_id := by
          apply sEx; ext W p : 3; refine sEt (Prod.ext ?_ ?_)
          · exact (mRc M _ _ p.1.1).trans
              (congrArg (fun φ => (ModuleCat.Hom.hom φ) p.1.1) (M.val.map_id _))
          · have hle : U1 ⊓ U0.ι ''ᵁ W.unop ≤ U01 ⊓ U0.ι ''ᵁ W.unop :=
              fun _ hx => ⟨h01.symm ▸ ⟨oImL U0 W.unop hx.2, hx.1⟩, hx.2⟩
            have hp0 : rRes (ilL : U01 ⊓ U0.ι ''ᵁ W.unop ≤ U01)
                ((u ^ n : _) : X.ringCatSheaf.obj.obj (op U01)) •
                mRes M (lIL U0 U1 U01 h01 _) p.1.1 =
              mRes M (lIR U0 U1 U01 h01 _) p.1.2 := p.2
            have hp := congrArg (mRes M hle) hp0
            rw [mRs, rRc, mRc, mRc] at hp; refine (congrArg (_ • ·) (mRc M _ _ p.1.1)).trans ?_
            exact hp.trans (mRes_id M _ p.1.2)
        inv_hom_id := by
          apply sEx; ext W a : 3
          let a' : M.val.obj (op (U0.ι ''ᵁ W.unop)) := a
          exact (mRc M _ ilR a').trans (mRes_id M _ a') })
    (fun f => by
      apply sEx; ext W p : 3; exact (mHR f _ p.1.1).symm)
def tR1H (n : ℤ) (M : X.Modules) : (sRf U1.ι).obj ((twGen U0 U1 U01 h01 u n).obj M) ⟶
    (sRf U1.ι).obj M where
  val :=
    { app := fun W =>
        let hW : U1.ι ''ᵁ W.unop ≤ U1 ⊓ U1.ι ''ᵁ W.unop := fun _ hx => ⟨oImL U1 W.unop hx, hx⟩
        let A := ((sRf U1.ι).obj ((twGen U0 U1 U01 h01 u n).obj M)).val.obj W
        let B := ((sRf U1.ι).obj M).val.obj W
        mHm (X := A) (Y := B)
          { toFun := fun (p : A) => mRes M hW p.1.2
            map_add' := fun (a : A) (b : A) => mRes_a M hW a.1.2 b.1.2
            map_smul' := fun r (p : A) => by
              let r' : X.ringCatSheaf.obj.obj (op (U1.ι ''ᵁ W.unop)) :=
                (U1.ι.appIso W.unop).inv.hom r
              have hs : mRes M hW (rRes (ilR : U1 ⊓ _ ≤ _) r' • p.1.2) =
                  r' • mRes M hW p.1.2 := by
                rw [mRs, rRc]
                have hid : rRes (le_refl (U1.ι ''ᵁ W.unop)) r' = r' :=
                  congrArg (fun φ => (RingCat.Hom.hom φ) r') (X.ringCatSheaf.obj.map_id _)
                rw [hid]
              exact hs }
      naturality := fun {W₁ W₂} i => by
        have hle : U1.ι ''ᵁ W₂.unop ≤ U1.ι ''ᵁ W₁.unop := (U1.ι.opensFunctor.map i.unop).le
        apply mEx; apply lEx; intro p
        exact (mRc M _ (iiL U1 hle) p.1.2).trans (mRc M hle _ p.1.2).symm }
def tR1I (n : ℤ) (M : X.Modules) : (sRf U1.ι).obj M ⟶
    (sRf U1.ι).obj ((twGen U0 U1 U01 h01 u n).obj M) where
  val :=
    { app := fun W =>
        let h0 : U0 ⊓ U1.ι ''ᵁ W.unop ≤ U01 := fun _ hx => h01.symm ▸ ⟨hx.1, oImL U1 W.unop hx.2⟩
        let un : X.ringCatSheaf.obj.obj (op U01) := (u ^ n : _)
        let um : X.ringCatSheaf.obj.obj (op U01) := (u ^ (-n) : _)
        let A := ((sRf U1.ι).obj M).val.obj W
        let B := ((sRf U1.ι).obj ((twGen U0 U1 U01 h01 u n).obj M)).val.obj W
        mHm (X := A) (Y := B)
          { toFun := fun (a : A) =>
              let a' : M.val.obj (op (U1.ι ''ᵁ W.unop)) := a
              ⟨(rRes h0 um • mRes M ilR a', mRes M ilR a'), by
                show rRes ilL un •
                    mRes M (lIL U0 U1 U01 h01 _) (rRes h0 um • mRes M ilR a') =
                  mRes M (lIR U0 U1 U01 h01 _) (mRes M ilR a')
                have hum : un * um = 1 := by
                  dsimp [un, um]; rw [← Units.val_mul, ← zpow_add, anC, zpow_zero, Units.val_one]
                rw [mRs, rRc, ← mul_smul, ← map_mul, hum, map_one, one_smul, mRc, mRc]⟩
            map_add' := fun (a : A) (b : A) => by
              let a' : M.val.obj (op (U1.ι ''ᵁ W.unop)) := a
              let b' : M.val.obj (op (U1.ι ''ᵁ W.unop)) := b
              exact sEt (Prod.ext ((congrArg _ (mRes_a M ilR a' b')).trans (smul_add _ _ _))
                (mRes_a M ilR a' b'))
            map_smul' := fun r (a : A) => by
              let r' : X.ringCatSheaf.obj.obj (op (U1.ι ''ᵁ W.unop)) :=
                (U1.ι.appIso W.unop).inv.hom r
              let a' : M.val.obj (op (U1.ι ''ᵁ W.unop)) := a
              refine sEt (Prod.ext ?_ (mRs M ilR r' a'))
              have hcomm : rRes h0 um * rRes (ilR : U0 ⊓ _ ≤ _) r' =
                  rRes (ilR : U0 ⊓ _ ≤ _) r' * rRes h0 um := by
                let x1 : Γ(X, U0 ⊓ U1.ι ''ᵁ W.unop) := rRes h0 um
                let x2 : Γ(X, U0 ⊓ U1.ι ''ᵁ W.unop) := rRes ilR r'
                exact mul_comm x1 x2
              show rRes h0 um • mRes M (ilR : U0 ⊓ _ ≤ _) (r' • a') =
                rRes (ilR : U0 ⊓ _ ≤ _) r' • (rRes h0 um • mRes M (ilR : U0 ⊓ _ ≤ _) a')
              rw [mRs, ← mul_smul, hcomm, mul_smul] }
      naturality := fun {W₁ W₂} i => by
        let um : X.ringCatSheaf.obj.obj (op U01) := (u ^ (-n) : _)
        have hle : U1.ι ''ᵁ W₂.unop ≤ U1.ι ''ᵁ W₁.unop := (U1.ι.opensFunctor.map i.unop).le
        have h1 : U0 ⊓ U1.ι ''ᵁ W₁.unop ≤ U01 :=
          fun _ hx => h01.symm ▸ ⟨hx.1, oImL U1 W₁.unop hx.2⟩
        have h2 : U0 ⊓ U1.ι ''ᵁ W₂.unop ≤ U01 :=
          fun _ hx => h01.symm ▸ ⟨hx.1, oImL U1 W₂.unop hx.2⟩
        apply mEx; apply lEx; intro a
        let a' : M.val.obj (op (U1.ι ''ᵁ W₁.unop)) := a
        refine sEt (Prod.ext ?_ ((mRc M ilR hle a').trans (mRc M (iiL U1 hle) ilR a').symm))
        show rRes h2 um • mRes M ilR (mRes M hle a') =
          mRes M (iiL U0 hle) (rRes h1 um • mRes M ilR a')
        rw [mRs, rRc, mRc, mRc] }
def twRes1 (n : ℤ) : twGen U0 U1 U01 h01 u n ⋙ sRf U1.ι ≅ sRf U1.ι := NatIso.ofComponents (fun M =>
      { hom := tR1H U0 U1 U01 h01 u n M
        inv := tR1I U0 U1 U01 h01 u n M
        hom_inv_id := by
          apply sEx; ext W p : 3; refine sEt (Prod.ext ?_ ?_)
          · have hle : U0 ⊓ U1.ι ''ᵁ W.unop ≤ U01 ⊓ U1.ι ''ᵁ W.unop :=
              fun _ hx => ⟨h01.symm ▸ ⟨hx.1, oImL U1 W.unop hx.2⟩, hx.2⟩
            have hp0 : rRes (ilL : U01 ⊓ U1.ι ''ᵁ W.unop ≤ U01)
                ((u ^ n : _) : X.ringCatSheaf.obj.obj (op U01)) •
                mRes M (lIL U0 U1 U01 h01 _) p.1.1 =
              mRes M (lIR U0 U1 U01 h01 _) p.1.2 := p.2
            have hp := congrArg (mRes M hle) hp0
            rw [mRs, rRc, mRc, mRc] at hp; refine (congrArg (_ • ·) (mRc M _ _ p.1.2)).trans ?_
            rw [← hp, ← mul_smul, ← map_mul, ← Units.val_mul, ← zpow_add,
              naC, zpow_zero, Units.val_one, map_one, one_smul]
            exact mRes_id M _ p.1.1
          · exact (mRc M _ _ p.1.2).trans
              (congrArg (fun φ => (ModuleCat.Hom.hom φ) p.1.2) (M.val.map_id _))
        inv_hom_id := by
          apply sEx; ext W a : 3
          let a' : M.val.obj (op (U1.ι ''ᵁ W.unop)) := a
          exact (mRc M _ ilR a').trans (mRes_id M _ a') })
    (fun f => by
      apply sEx; ext W p : 3; exact (mHR f _ p.1.2).symm)
end TwistFunctor
section P1Sheaves
def cRatI : Γ(pLn k, sOp k 0) :=
  letI := grA (σ := Fin 2) (R := k)
  (Proj.awayToSection (P1G k) (mvX (0 : Fin 2))).hom (cVar k 0)
def chart0ToSec : ChR k 0 →+* (pLn k).ringCatSheaf.obj.obj (op (sOp k 0)) :=
  letI := grA (σ := Fin 2) (R := k)
  (Proj.awayToSection (P1G k) (mvX (0 : Fin 2))).hom
def chart1ToSec : ChR k 1 →+* (pLn k).ringCatSheaf.obj.obj (op (sOp k 1)) :=
  letI := grA (σ := Fin 2) (R := k)
  (Proj.awayToSection (P1G k) (mvX (1 : Fin 2))).hom
def i2Sc : InR k →+* (pLn k).ringCatSheaf.obj.obj (op (iOp k)) :=
  letI := grA (σ := Fin 2) (R := k)
  (Proj.awayToSection (P1G k) (mvX (0 : Fin 2) * mvX (1 : Fin 2))).hom
lemma chart0ToSec_bijective : fBj (chart0ToSec k) := by
  let := grA (σ := Fin 2) (R := k)
  let e := Proj.basicOpenIsoAway (P1G k) (mvX (0 : Fin 2)) (mvHX k (0 : Fin 2)) (by omega)
  exact (ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance
lemma chart1ToSec_bijective : fBj (chart1ToSec k) := by
  let := grA (σ := Fin 2) (R := k)
  let e := Proj.basicOpenIsoAway (P1G k) (mvX (1 : Fin 2)) (mvHX k (1 : Fin 2)) (by omega)
  exact (ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance
lemma interToSec_bijective : fBj (i2Sc k) := by
  let := grA (σ := Fin 2) (R := k)
  have hdeg : mvX (0 : Fin 2) * mvX (1 : Fin 2) ∈ P1G k 2 :=
    (mvHX k (0 : Fin 2)).mul (mvHX k (1 : Fin 2))
  let e := Proj.basicOpenIsoAway (P1G k) (mvX (0 : Fin 2) * mvX (1 : Fin 2)) hdeg (by omega)
  exact (ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance
lemma chart0ToSec_res (h : iOp k ≤ sOp k 0) (a : ChR k 0) :
    rRes h (chart0ToSec k a) = i2Sc k (c0ToI k a) := by
  let := grA (σ := Fin 2) (R := k)
  exact (congrArg (fun φ => (CommRingCat.Hom.hom φ) a) (Proj.awayMap_awayToSection (P1G k)
      (g_deg := mvHX k (1 : Fin 2))
      (f := mvX (0 : Fin 2))
      (x := mvX (0 : Fin 2) * mvX (1 : Fin 2)) rfl)).symm
lemma chart1ToSec_res (h : iOp k ≤ sOp k 1) (a : ChR k 1) :
    rRes h (chart1ToSec k a) = i2Sc k (c1ToI k a) := by
  let := grA (σ := Fin 2) (R := k)
  exact (congrArg (fun φ => (CommRingCat.Hom.hom φ) a) (Proj.awayMap_awayToSection (P1G k)
      (g_deg := mvHX k (0 : Fin 2))
      (f := mvX (1 : Fin 2))
      (x := mvX (0 : Fin 2) * mvX (1 : Fin 2)) (mul_comm _ _))).symm
def u01 (h01 : iOp k = sOp k 0 ⊓ sOp k 1) (hmul : c0ToI k (cVar k 0) * c1ToI k (cVar k 1) = 1) :
    ((pLn k).ringCatSheaf.obj.obj (op (iOp k)))ˣ :=
  let h0 : iOp k ≤ sOp k 0 := h01 ▸ ilL
  let h1 : iOp k ≤ sOp k 1 := h01 ▸ ilR
  let s : (pLn k).ringCatSheaf.obj.obj (op (iOp k)) := rRes h1 (coordRatio k)
  let t : (pLn k).ringCatSheaf.obj.obj (op (iOp k)) := rRes h0 (cRatI k)
  have hts : t * s = 1 := by
    have hs : s = i2Sc k (c1ToI k (cVar k 1)) := chart1ToSec_res k h1 (cVar k 1)
    have ht : t = i2Sc k (c0ToI k (cVar k 0)) := chart0ToSec_res k h0 (cVar k 0)
    rw [ht, hs, ← map_mul, hmul, map_one]
  have hst : s * t = 1 := by
    let s' : Γ(pLn k, iOp k) := s
    let t' : Γ(pLn k, iOp k) := t
    exact (mul_comm s' t').trans hts
  ⟨s, t, hst, hts⟩
def j0 : Spec (cOf (ChR k 0)) ⟶ pLn k :=
  letI := grA (σ := Fin 2) (R := k)
  Proj.awayι (P1G k) (mvX (0 : Fin 2)) (mvHX k (0 : Fin 2)) (by omega)
def j1 : Spec (cOf (ChR k 1)) ⟶ pLn k :=
  letI := grA (σ := Fin 2) (R := k)
  Proj.awayι (P1G k) (mvX (1 : Fin 2)) (mvHX k (1 : Fin 2)) (by omega)
def j01 : Spec (cOf (InR k)) ⟶ pLn k :=
  letI := grA (σ := Fin 2) (R := k)
  have hdeg : mvX (0 : Fin 2) * mvX (1 : Fin 2) ∈ P1G k 2 :=
    (mvHX k (0 : Fin 2)).mul (mvHX k (1 : Fin 2))
  Proj.awayι (P1G k) (mvX (0 : Fin 2) * mvX (1 : Fin 2)) hdeg (by omega)
private instance j0_isOpenImmersion : IsOpenImmersion (j0 k) := by
  let := grA (σ := Fin 2) (R := k)
  exact IsOpenImmersion.comp _ _
private instance j1_isOpenImmersion : IsOpenImmersion (j1 k) := by
  let := grA (σ := Fin 2) (R := k)
  exact IsOpenImmersion.comp _ _
private instance j01_isOpenImmersion : IsOpenImmersion (j01 k) := by
  let := grA (σ := Fin 2) (R := k)
  exact IsOpenImmersion.comp _ _
lemma j0R : (j0 k).opensRange = sOp k 0 := by
  let := grA (σ := Fin 2) (R := k)
  exact Proj.opensRange_awayι (P1G k) (mvX (0 : Fin 2)) (mvHX k (0 : Fin 2)) (by omega)
lemma j1R : (j1 k).opensRange = sOp k 1 := by
  let := grA (σ := Fin 2) (R := k)
  exact Proj.opensRange_awayι (P1G k) (mvX (1 : Fin 2)) (mvHX k (1 : Fin 2)) (by omega)
lemma j01R : (j01 k).opensRange = iOp k := by
  let := grA (σ := Fin 2) (R := k)
  have hdeg : mvX (0 : Fin 2) * mvX (1 : Fin 2) ∈ P1G k 2 :=
    (mvHX k (0 : Fin 2)).mul (mvHX k (1 : Fin 2))
  exact Proj.opensRange_awayι (P1G k) (mvX (0 : Fin 2) * mvX (1 : Fin 2)) hdeg (by omega)
def pfUI {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    {U : X.Opens} (hU : j.opensRange = U) (W : X.Opens) :
    X.ringCatSheaf.obj.obj (op (U ⊓ W)) ≃+* Y.ringCatSheaf.obj.obj (op (j ⁻¹ᵁ W)) :=
  have himg : j ''ᵁ (j ⁻¹ᵁ W) = U ⊓ W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hU]
  (X.presheaf.mapIso (eqToIso himg).op ≪≫ j.appIso (j ⁻¹ᵁ W)).commRingCatIsoToRingEquiv
lemma pfUa {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    {U : X.Opens} (hU : j.opensRange = U) (W : X.Opens) (r : X.ringCatSheaf.obj.obj (op W)) :
    pfUI j hU W (rRes (ilR : U ⊓ W ≤ W) r) = (j.app W).hom r := by
  have himg : j ''ᵁ (j ⁻¹ᵁ W) = U ⊓ W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hU]
  have hle : j ''ᵁ (j ⁻¹ᵁ W) ≤ W := himg.le.trans ilR
  have hcomp : X.presheaf.map (hLE (ilR : U ⊓ W ≤ W)).op ≫
      (X.presheaf.map (eqToHom himg).op ≫ (j.appIso (j ⁻¹ᵁ W)).hom) = j.app W := by
    rw [← cAs, ← X.presheaf.map_comp]
    have h1 : X.presheaf.map (hLE hle).op ≫ (j.appIso (j ⁻¹ᵁ W)).hom = j.app W := by
      rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE, ← cAs, j.naturality,
        cAs, ← Y.presheaf.map_comp]
      have hid : Y.presheaf.map ((hLE (by intro x hx; exact hx)).op ≫
          (hLE (by intro x hx; exact hx)).op) = 𝟙 (Y.presheaf.obj (op (j ⁻¹ᵁ W))) :=
        Y.presheaf.map_id _
      exact (congrArg (j.app W ≫ ·) hid).trans (cId _)
    exact h1
  exact congrArg (fun φ => (CommRingCat.Hom.hom φ) r) hcomp
lemma pfUr {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    {U : X.Opens} (hU : j.opensRange = U) {W₁ W₂ : X.Opens} (h : W₂ ≤ W₁)
    (r : X.ringCatSheaf.obj.obj (op (U ⊓ W₁))) :
    rRes (show j ⁻¹ᵁ W₂ ≤ j ⁻¹ᵁ W₁ from fun _ hx => h hx)
      (pfUI j hU W₁ r) =
    pfUI j hU W₂ (rRes (iiL U h) r) := by
  have himg1 : j ''ᵁ (j ⁻¹ᵁ W₁) = U ⊓ W₁ := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hU]
  have himg2 : j ''ᵁ (j ⁻¹ᵁ W₂) = U ⊓ W₂ := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hU]
  have hpre : j ⁻¹ᵁ W₂ ≤ j ⁻¹ᵁ W₁ := fun _ hx => h hx
  have hle : j ''ᵁ (j ⁻¹ᵁ W₂) ≤ j ''ᵁ (j ⁻¹ᵁ W₁) := (j.opensFunctor.map (hLE hpre)).le
  have h1 : (j.appIso (j ⁻¹ᵁ W₁)).hom ≫ Y.presheaf.map (hLE hpre).op =
      X.presheaf.map (hLE hle).op ≫ (j.appIso (j ⁻¹ᵁ W₂)).hom := by
    simp [Scheme.Hom.appIso_hom']
  have hcomp : X.presheaf.map (eqToHom himg1).op ≫ X.presheaf.map (hLE hle).op =
      X.presheaf.map (hLE (iiL U h)).op ≫ X.presheaf.map (eqToHom himg2).op := by
    rw [← X.presheaf.map_comp, ← X.presheaf.map_comp]; rfl
  exact congrArg (fun φ => (CommRingCat.Hom.hom φ) r)
    ((cAs _ _ _).trans ((congrArg (_ ≫ ·) h1).trans
      ((cAs _ _ _).symm.trans ((congrArg (· ≫ _) hcomp).trans (cAs _ _ _)))))
lemma pfUt {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    {U : X.Opens} (hU : j.opensRange = U) (r : X.ringCatSheaf.obj.obj (op U)) :
    pfUI j hU ⊤ (rRes (ilL : U ⊓ ⊤ ≤ U) r) =
      rRes (show j ⁻¹ᵁ ⊤ ≤ j ⁻¹ᵁ U from fun x _ => hU ▸ ⟨x, rfl⟩) ((j.app U).hom r) := by
  have himg : j ''ᵁ (j ⁻¹ᵁ ⊤) = U ⊓ ⊤ := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hU]
  have hle : j ''ᵁ (j ⁻¹ᵁ ⊤) ≤ U := himg.le.trans ilL
  have hpre : j ⁻¹ᵁ ⊤ ≤ j ⁻¹ᵁ U := fun x _ => hU ▸ ⟨x, rfl⟩
  have hcomp : X.presheaf.map (hLE (ilL : U ⊓ ⊤ ≤ U)).op ≫
      (X.presheaf.map (eqToHom himg).op ≫ (j.appIso (j ⁻¹ᵁ ⊤)).hom) =
      j.app U ≫ Y.presheaf.map (hLE hpre).op := by
    rw [← cAs, ← X.presheaf.map_comp]
    have h1 : X.presheaf.map (hLE hle).op ≫ (j.appIso (j ⁻¹ᵁ ⊤)).hom =
        j.app U ≫ Y.presheaf.map (hLE hpre).op := by
      rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE, ← cAs, j.naturality,
        cAs, ← Y.presheaf.map_comp]; rfl
    exact h1
  exact congrArg (fun φ => (CommRingCat.Hom.hom φ) r) hcomp
def tildeSelfIso (R : Type u) [CommRing R] : tilde (mOf (cOf R) R) ≅
    sUn (Spec (cOf R)).ringCatSheaf :=
  let RC := cOf R
  let O_R : (Spec RC).Modules := sUn (Spec RC).ringCatSheaf
  let Ptop := (AlgebraicGeometry.modulesSpecToSheaf.obj O_R).presheaf.obj (op ⊤)
  let eR : mOf RC R ≅ Ptop :=
    { hom := mHm (X := mOf RC R) (Y := Ptop)
        { toFun := fun r => (Scheme.ΓSpecIso RC).inv.hom r
          map_add' := fun a b => map_add (Scheme.ΓSpecIso RC).inv.hom a b
          map_smul' := fun r a => by
            show (Scheme.ΓSpecIso RC).inv.hom (r * a) =
              (Scheme.ΓSpecIso RC).inv.hom r * (Scheme.ΓSpecIso RC).inv.hom a
            exact map_mul (Scheme.ΓSpecIso RC).inv.hom r a }
      inv := mHm (X := Ptop) (Y := mOf RC R)
        { toFun := fun s => (Scheme.ΓSpecIso RC).hom.hom s
          map_add' := fun a b => map_add (Scheme.ΓSpecIso RC).hom.hom a b
          map_smul' := fun r s => by
            let s0 : Γ(Spec RC, ⊤) := s
            show (Scheme.ΓSpecIso RC).hom.hom ((Scheme.ΓSpecIso RC).inv.hom r * s0) =
              r * (Scheme.ΓSpecIso RC).hom.hom s0
            rw [map_mul]; exact congrArg (· * _) (congrArg (fun φ => (CommRingCat.Hom.hom φ) r)
              (Scheme.ΓSpecIso RC).inv_hom_id) }
      hom_inv_id := by
        apply mEx; apply lEx; intro r
        exact congrArg (fun φ => (CommRingCat.Hom.hom φ) r) (Scheme.ΓSpecIso RC).inv_hom_id
      inv_hom_id := by
        apply mEx; apply lEx; intro s
        exact congrArg (fun φ => (CommRingCat.Hom.hom φ) s) (Scheme.ΓSpecIso RC).hom_inv_id }
  (tilde.map eR.hom |> fun _ =>
    { hom := tilde.map eR.hom
      inv := tilde.map eR.inv
      hom_inv_id := by rw [← tilde.map_comp, eR.hom_inv_id, tilde.map_id]
      inv_hom_id := by rw [← tilde.map_comp, eR.inv_hom_id, tilde.map_id] }) ≪≫
    @asIso _ _ _ _ (@fTG RC O_R) (isIso_fromTildeΓ_iff.mpr ⟨mOf RC RC, ⟨tildeSelf⟩⟩)
abbrev O0 : (pLn k).Modules := sUn (pLn k).ringCatSheaf
def p1Tw (h01 : iOp k = sOp k 0 ⊓ sOp k 1)
    (hmul : c0ToI k (cVar k 0) * c1ToI k (cVar k 1) = 1) (n : ℤ) :
    (pLn k).Modules ⥤ (pLn k).Modules :=
  twGen (sOp k 0) (sOp k 1) (iOp k) h01 (u01 k h01 hmul) n
private instance p1Twist_additive (h01 : iOp k = sOp k 0 ⊓ sOp k 1)
    (hmul : c0ToI k (cVar k 0) * c1ToI k (cVar k 1) = 1) (n : ℤ) :
    (p1Tw k h01 hmul n).Additive :=
  twistGen_additive (sOp k 0) (sOp k 1) (iOp k) h01 (u01 k h01 hmul) n
def OSh (h01 : iOp k = sOp k 0 ⊓ sOp k 1)
    (hmul : c0ToI k (cVar k 0) * c1ToI k (cVar k 1) = 1) (n : ℤ) :
    (pLn k).Modules :=
  (p1Tw k h01 hmul n).obj (O0 k)
private def u2T1 {X : Scheme.{u}} {U0 U1 U01 : X.Opens}
    (h01 : U01 = U0 ⊓ U1) (u : (X.ringCatSheaf.obj.obj (op U01))ˣ)
    (cr : X.ringCatSheaf.obj.obj (op U1))
    (hcr : (u : X.ringCatSheaf.obj.obj (op U01)) = rRes (h01 ▸ ilR) cr) :
    sUn X.ringCatSheaf ⟶ (twGen U0 U1 U01 h01 u 1).obj (sUn X.ringCatSheaf) where
  val :=
    { app := fun U =>
        let crU : X.ringCatSheaf.obj.obj (op (U1 ⊓ U.unop)) := rRes ilL cr
        mHm (X := (sUn X.ringCatSheaf).val.obj U) (Y := ((twGen U0 U1 U01 h01 u 1).obj
            (sUn X.ringCatSheaf)).val.obj U)
          { toFun := fun (r : X.ringCatSheaf.obj.obj U) =>
              ⟨(rRes ilR r, crU * rRes ilR r), by
                have hu1 : ((u ^ (1 : ℤ) : _) : X.ringCatSheaf.obj.obj (op U01)) =
                    rRes (h01 ▸ ilR) cr := (congrArg Units.val (zpow_one u)).trans hcr
                show rRes ilL ((u ^ (1 : ℤ) : _) : X.ringCatSheaf.obj.obj (op U01)) *
                    rRes (lIL U0 U1 U01 h01 U.unop) (rRes ilR r) =
                  rRes (lIR U0 U1 U01 h01 U.unop) (crU * rRes ilR r)
                rw [hu1, map_mul, rRc, rRc, rRc, rRc]⟩
            map_add' := fun (a : X.ringCatSheaf.obj.obj U) b => sEt (Prod.ext (map_add _ a b)
                ((congrArg (crU * ·) (map_add _ a b)).trans (mul_add crU _ _)))
            map_smul' := fun (s : X.ringCatSheaf.obj.obj U) (r : X.ringCatSheaf.obj.obj U) => by
              refine sEt (Prod.ext (map_mul (rRes (ilR : U0 ⊓ U.unop ≤ U.unop)) s r) ?_)
              let s' : X.ringCatSheaf.obj.obj (op (U1 ⊓ U.unop)) := rRes ilR s
              let r' : X.ringCatSheaf.obj.obj (op (U1 ⊓ U.unop)) := rRes ilR r
              exact (congrArg (crU * ·) (map_mul (rRes (ilR : U1 ⊓ U.unop ≤ U.unop)) s r)).trans
                (@mul_left_comm Γ(X, U1 ⊓ U.unop) _ crU s' r') }
      naturality := fun {U₁ U₂} i => by
        apply mEx; apply lEx; intro (r : X.ringCatSheaf.obj.obj U₁)
        refine sEt (Prod.ext ((rRc ilR (leOfHom i.unop) r).trans
            (rRc (iiL _ (leOfHom i.unop)) ilR r).symm) ?_)
        change rRes ilL cr * rRes ilR (rRes (leOfHom i.unop) r) =
          rRes (iiL U1 (leOfHom i.unop)) (rRes ilL cr * rRes ilR r)
        rw [map_mul, rRc, rRc, rRc] }
def x0Hom (h01 : iOp k = sOp k 0 ⊓ sOp k 1) (hmul : c0ToI k (cVar k 0) * c1ToI k (cVar k 1) = 1) :
    O0 k ⟶ OSh k h01 hmul 1 :=
  u2T1 h01 (u01 k h01 hmul) (coordRatio k) rfl
private lemma unitToTwist1_spec {X : Scheme.{u}} {U0 U1 U01 : X.Opens}
    (h01 : U01 = U0 ⊓ U1) (u : (X.ringCatSheaf.obj.obj (op U01))ˣ)
    (cr : X.ringCatSheaf.obj.obj (op U1))
    (hcr : (u : X.ringCatSheaf.obj.obj (op U01)) = rRes (h01 ▸ ilR) cr) :
    let r0 := sRf U0.ι
    let r1 := sRf U1.ι
    let O0X : X.Modules := sUn X.ringCatSheaf
    let O1X : X.Modules := (twGen U0 U1 U01 h01 u 1).obj O0X
    let x := u2T1 h01 u cr hcr
    ∃ (e0 : r0.obj O1X ≅ r0.obj O0X) (e1 : r1.obj O1X ≅ r1.obj O0X),
      r0.map x ≫ e0.hom = 𝟙 (r0.obj O0X) ∧
      ∀ (W : U1.toScheme.Opens) (a : Γ(r1.obj O0X, W)), ((r1.map x ≫ e1.hom).app W).hom a =
          (U1.toScheme.presheaf.map (hLE (le_top : W ≤ ⊤)).op (U1.topIso.inv.hom cr)) • a := by
  refine ⟨(twRes0 U0 U1 U01 h01 u 1).app _, (twRes1 U0 U1 U01 h01 u 1).app _, ?_, fun W a => ?_⟩
  · apply sEx; ext W a : 3
    exact (rRc _ ilR a).trans
      (congrArg (fun φ => (RingCat.Hom.hom φ) a) (X.ringCatSheaf.obj.map_id _))
  · let a' : X.ringCatSheaf.obj.obj (op (U1.ι ''ᵁ W)) := a
    let hW1 : U1.ι ''ᵁ W ≤ U1 ⊓ U1.ι ''ᵁ W := fun _ hx => ⟨oImL U1 W hx, hx⟩
    have hlhs : (((sRf U1.ι).map (u2T1 h01 u cr hcr) ≫ ((twRes1 U0 U1 U01 h01 u 1).app
          (sUn X.ringCatSheaf)).hom).app W).hom a =
        rRes (oImL U1 W) cr * a' :=
      (map_mul (rRes hW1) (rRes ilL cr) (rRes ilR a')).trans (congrArg₂ (· * ·) (rRc hW1 ilL cr)
          ((rRc hW1 ilR a').trans
            (congrArg (fun φ => (RingCat.Hom.hom φ) a') (X.ringCatSheaf.obj.map_id _))))
    have h1 : (((U1.ι.appIso W).inv.hom
        (U1.toScheme.presheaf.map (hLE (le_top : W ≤ ⊤)).op (U1.topIso.inv.hom cr))) :
        X.ringCatSheaf.obj.obj (op (U1.ι ''ᵁ W))) = rRes (oImL U1 W) cr := by
      apply (ConcreteCategory.bijective_of_isIso (U1.ι.appIso W).hom).1
      refine (congrArg (fun φ => (CommRingCat.Hom.hom φ) _) (U1.ι.appIso W).inv_hom_id).trans ?_
      have hcomp : U1.topIso.inv ≫ U1.toScheme.presheaf.map (hLE (le_top : W ≤ ⊤)).op =
          X.presheaf.map (hLE (oImL U1 W)).op ≫ (U1.ι.appIso W).hom := by
        rw [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appIso]
        exact (X.presheaf.map_comp _ _).symm.trans
          ((congrArg X.presheaf.map (Subsingleton.elim _ _)).trans (cId _).symm)
      exact congrArg (fun φ => (CommRingCat.Hom.hom φ) cr) hcomp
    exact hlhs.trans (congrArg (· * a') h1.symm)
lemma x0IsTw1 (h01 : iOp k = sOp k 0 ⊓ sOp k 1)
    (hmul : c0ToI k (cVar k 0) * c1ToI k (cVar k 1) = 1) :
    let r0 := sRf (sOp k 0).ι
    let r1 := sRf (sOp k 1).ι
    ∃ (e0 : r0.obj (OSh k h01 hmul 1) ≅ r0.obj (O0 k))
      (e1 : r1.obj (OSh k h01 hmul 1) ≅ r1.obj (O0 k)),
      r0.map (x0Hom k h01 hmul) ≫ e0.hom = 𝟙 (r0.obj (O0 k)) ∧
      ∀ (W : (sOp k 1).toScheme.Opens) (a : Γ(r1.obj (O0 k), W)),
        ((r1.map (x0Hom k h01 hmul) ≫ e1.hom).app W).hom a =
          ((sOp k 1).toScheme.presheaf.map (hLE (le_top : W ≤ ⊤)).op
            ((sOp k 1).topIso.inv.hom (coordRatio k))) • a :=
  unitToTwist1_spec h01 (u01 k h01 hmul) (coordRatio k) rfl
lemma awayApp_aux {f : MvPolynomial (Fin 2) k} {d : ℕ}
    (hdeg : letI := grA (σ := Fin 2) (R := k); f ∈ P1G k d)
    (hd : 0 < d) :
    letI := grA (σ := Fin 2) (R := k)
    let R := cOf (HomogeneousLocalization.Away (P1G k) f)
    let j := Proj.awayι (P1G k) f hdeg hd
    let U := ProjectiveSpectrum.basicOpen (P1G k) f
    Proj.awayToSection (P1G k) f ≫ j.app U =
      (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map (hLE le_top).op := by
  let := grA (σ := Fin 2) (R := k)
  let R := cOf (HomogeneousLocalization.Away (P1G k) f)
  let U := Proj.basicOpen (P1G k) f
  let bIso := Proj.basicOpenIsoSpec (P1G k) f hdeg hd
  apply CommRingCat.hom_ext; ext x
  let y := (Scheme.ΓSpecIso R).inv.hom x
  have htop := congrArg (fun φ => U.topIso.hom.hom ((CommRingCat.Hom.hom φ) y))
    (Proj.basicOpenToSpec_app_top (P1G k) f)
  have h1 : (Proj.awayToSection (P1G k) f).hom x =
      U.topIso.hom.hom ((bIso.hom.app ⊤).hom y) := by
    have hr : U.topIso.hom.hom ((((Scheme.ΓSpecIso R).hom ≫
          Proj.awayToSection (P1G k) f ≫ U.topIso.inv).hom) y) =
        (Proj.awayToSection (P1G k) f).hom x := by
      have hy : (Scheme.ΓSpecIso R).hom.hom y = x :=
        congrArg (fun φ => (CommRingCat.Hom.hom φ) x) (Scheme.ΓSpecIso R).inv_hom_id
      change U.topIso.hom.hom (U.topIso.inv.hom
        ((Proj.awayToSection (P1G k) f).hom ((Scheme.ΓSpecIso R).hom.hom y))) = _
      rw [hy]; exact congrArg (fun φ => (CommRingCat.Hom.hom φ) _) U.topIso.inv_hom_id
    exact (htop.trans hr).symm
  have h2 : ∀ z, (U.ι.app U).hom (U.topIso.hom.hom z) =
      (U.toScheme.presheaf.map (hLE (le_top : U.ι ⁻¹ᵁ U ≤ bIso.hom ⁻¹ᵁ ⊤)).op).hom z := by
    intro z
    have hle_img : U.ι ''ᵁ (U.ι ⁻¹ᵁ U) ≤ U := fun _ h => by
      rcases h with ⟨w, _, rfl⟩; exact w.2
    have hc : (pLn k).presheaf.map (eqToHom U.ι_image_top.symm).op ≫
        (pLn k).presheaf.map (hLE hle_img).op =
        (pLn k).presheaf.map (hLE _).op :=
      ((pLn k).presheaf.map_comp _ _).symm
    exact congrArg (fun φ => (CommRingCat.Hom.hom φ) z) hc
  have hleU : U.ι ⁻¹ᵁ U ≤ bIso.hom ⁻¹ᵁ ⊤ := le_top
  have hnat : (bIso.inv.app (U.ι ⁻¹ᵁ U)).hom ((U.toScheme.presheaf.map (hLE hleU).op).hom
        ((bIso.hom.app ⊤).hom y)) =
      ((Spec R).presheaf.map (hLE (fun _ h => hleU h)).op).hom
        ((bIso.inv.app (bIso.hom ⁻¹ᵁ ⊤)).hom ((bIso.hom.app ⊤).hom y)) :=
    congrArg (fun φ => (CommRingCat.Hom.hom φ) ((bIso.hom.app ⊤).hom y))
      (bIso.inv.naturality (hLE hleU).op)
  have hc0 : (bIso.inv.app (bIso.hom ⁻¹ᵁ ⊤)).hom ((bIso.hom.app ⊤).hom y) =
      ((Spec R).presheaf.map (hLE le_top).op).hom y := by
    have hci : bIso.hom.app ⊤ ≫ bIso.inv.app (bIso.hom ⁻¹ᵁ ⊤) =
        Scheme.Hom.app (bIso.inv ≫ bIso.hom) ⊤ := (Scheme.Hom.comp_app bIso.inv bIso.hom ⊤).symm
    have h1i := congrArg (fun φ => (CommRingCat.Hom.hom φ) y) hci
    have h2i : (Scheme.Hom.app (bIso.inv ≫ bIso.hom) ⊤).hom y =
        ((Spec R).presheaf.map (hLE le_top).op).hom y := by
      rw [bIso.inv_hom_id]; rfl
    exact h1i.trans h2i
  change (bIso.inv.app (U.ι ⁻¹ᵁ U)).hom ((U.ι.app U).hom
    ((Proj.awayToSection (P1G k) f).hom x)) =
    ((Spec R).presheaf.map (hLE le_top).op).hom y
  refine (congrArg (fun w => (bIso.inv.app (U.ι ⁻¹ᵁ U)).hom ((U.ι.app U).hom w)) h1).trans ?_
  refine (congrArg (bIso.inv.app (U.ι ⁻¹ᵁ U)).hom (h2 _)).trans (hnat.trans ?_)
  refine (congrArg ((Spec R).presheaf.map (hLE _).op).hom hc0).trans ?_
  exact congrArg (fun φ => (CommRingCat.Hom.hom φ) y)
    (((Spec R).presheaf.map_comp (hLE (le_top : bIso.inv ⁻¹ᵁ (bIso.hom ⁻¹ᵁ ⊤) ≤ ⊤)).op
      (hLE (fun _ h => hleU h)).op).symm)
private lemma eB_coordRatio_eq (U : (pLn k).Opens) (b : ChR k 1) (hb : (j1 k) ⁻¹ᵁ U = bOp b) :
    ((((Spec (cOf (ChR k 1))).presheaf.mapIso (eqToIso hb.symm).op).commRingCatIsoToRingEquiv
      (pfUI (j1 k) (j1R k) U (rRes (ilL : sOp k 1 ⊓ U ≤ sOp k 1) (coordRatio k)))) :
      (Spec.structureSheaf (ChR k 1)).obj.obj (op (bOp b))) =
    (StructureSheaf.openAlgebra (R := ChR k 1) (op (bOp b))).algebraMap (cVar k 1) := by
  let RC1 := cOf (ChR k 1)
  let eB := pfUI (j1 k) (j1R k) U
  let eVb := ((Spec RC1).presheaf.mapIso (eqToIso hb.symm).op).commRingCatIsoToRingEquiv
  have hr1 : rRes (ilL : sOp k 1 ⊓ U ≤ sOp k 1) (coordRatio k) = rRes (iiL (sOp k 1) le_top)
        (rRes (ilL : sOp k 1 ⊓ ⊤ ≤ sOp k 1) (coordRatio k)) :=
    (rRc _ _ _).symm
  have hst : eB (rRes (ilL : sOp k 1 ⊓ U ≤ sOp k 1) (coordRatio k)) =
      rRes (X := Spec RC1) (fun _ hx => (le_top : U ≤ ⊤) hx)
        (rRes (X := Spec RC1) (fun _ _ => (j1R k) ▸ ⟨_, rfl⟩)
          (((j1 k).app (sOp k 1)).hom (coordRatio k))) :=
    (congrArg eB hr1).trans ((pfUr (j1 k) (j1R k) (le_top : U ≤ ⊤) _).symm.trans
        (congrArg (rRes (X := Spec RC1) (fun _ hx => (le_top : U ≤ ⊤) hx))
          (pfUt (j1 k) (j1R k) _)))
  let := grA (σ := Fin 2) (R := k)
  have hj1 : (((j1 k).app (sOp k 1)).hom (coordRatio k) :
        (Spec RC1).ringCatSheaf.obj.obj (op ((j1 k) ⁻¹ᵁ sOp k 1))) =
      (Spec RC1).presheaf.map (hLE le_top).op ((Scheme.ΓSpecIso RC1).inv.hom (cVar k 1)) :=
    congrArg (fun φ => (CommRingCat.Hom.hom φ) (cVar k 1))
      (awayApp_aux k (mvHX k (1 : Fin 2)) (by omega))
  refine (congrArg eVb (hst.trans (congrArg (fun z =>
    rRes (X := Spec RC1) (fun _ hx => (le_top : U ≤ ⊤) hx)
      (rRes (X := Spec RC1) (fun _ _ => (j1R k) ▸ ⟨_, rfl⟩) z)) hj1))).trans ?_
  let rT := (Scheme.ΓSpecIso RC1).inv.hom (cVar k 1)
  have hmap4 : ∀ (V₁ V₂ V₃ V₄ : (Spec RC1).Opens)
      (h1 : V₁ ≤ ⊤) (h2 : V₂ ≤ V₁) (h3 : V₃ ≤ V₂) (h4 : V₄ ≤ V₃),
      (Spec RC1).presheaf.map (hLE h4).op ((Spec RC1).presheaf.map (hLE h3).op
        ((Spec RC1).presheaf.map (hLE h2).op ((Spec RC1).presheaf.map (hLE h1).op rT))) =
      (Spec RC1).presheaf.map (hLE (le_top : V₄ ≤ ⊤)).op rT :=
    fun _ _ _ _ _ _ _ _ => by simp only [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl
  exact (hmap4 ((j1 k) ⁻¹ᵁ sOp k 1) ((j1 k) ⁻¹ᵁ ⊤) ((j1 k) ⁻¹ᵁ U)
    (bOp b) le_top _ _ hb.ge).trans (sEt (funext fun _ => rfl))
lemma cRatInj (hdom1 : IsDomain (ChR k 1)) (hvar1 : cVar k 1 ≠ 0)
    (hpid1 : ∀ U : (Spec (cOf (ChR k 1))).Opens, ∃ a : ChR k 1, U = bOp a)
    {W : (pLn k).Opens} (hW : W ≤ sOp k 1)
    {x : (pLn k).ringCatSheaf.obj.obj (op W)}
    (hx : rRes hW (coordRatio k) * x = 0) : x = 0 := by
  let := hdom1
  let e := pfUI (j1 k) (j1R k) W
  have heq : sOp k 1 ⊓ W = W := inf_eq_right.mpr hW
  let x0 : (pLn k).ringCatSheaf.obj.obj (op (sOp k 1 ⊓ W)) := rRes ilR x
  suffices h0 : x0 = 0 by
    have hid : rRes heq.ge x0 = x := (rRc heq.ge ilR x).trans
        (congrArg (fun φ => (CommRingCat.Hom.hom φ) x) ((pLn k).presheaf.map_id _))
    rw [← hid, h0, map_zero]
  apply e.injective; rw [map_zero]
  have hprod : e (rRes (ilL : sOp k 1 ⊓ W ≤ sOp k 1) (coordRatio k)) *
      e x0 = 0 := by
    rw [← map_mul]
    have hm : rRes (ilL : sOp k 1 ⊓ W ≤ sOp k 1) (coordRatio k) * x0 =
        rRes ilR (rRes hW (coordRatio k) * x) := by
      exact (congrArg (· * x0) (rRc _ hW _).symm).trans (map_mul _ _ _).symm
    rw [hm, hx, map_zero, map_zero]
  obtain ⟨a, ha⟩ := hpid1 ((j1 k) ⁻¹ᵁ W)
  let eV : (Spec (cOf (ChR k 1))).ringCatSheaf.obj.obj (op ((j1 k) ⁻¹ᵁ W)) ≃+*
      (Spec (cOf (ChR k 1))).ringCatSheaf.obj.obj (op (bOp a)) :=
    ((Spec (cOf (ChR k 1))).presheaf.mapIso (eqToIso ha.symm).op).commRingCatIsoToRingEquiv
  apply eV.injective; rw [map_zero]
  by_cases ha0 : a = 0
  · subst ha0
    have hbot : bOp (0 : ChR k 1) = ⊥ := PrimeSpectrum.basicOpen_zero
    have hsub : Subsingleton ((Spec (cOf (ChR k 1))).presheaf.obj
        (op (bOp (0 : ChR k 1)))) := by
      rw [hbot]; exact ⟨fun x y => sEt (funext fun ⟨_, hp⟩ => False.elim hp)⟩
    exact hsub.elim _ _
  · let Sa := (Spec.structureSheaf (ChR k 1)).obj.obj (op (bOp a))
    let _ : Algebra (ChR k 1) Sa := StructureSheaf.openAlgebra (R := ChR k 1) (op (bOp a))
    have hloc : IsLocalization.Away a Sa := StructureSheaf.IsLocalization.to_basicOpen (ChR k 1) a
    have hmul0 : (eV (e (rRes ilL (coordRatio k))) : Sa) * (eV (e x0) : Sa) = 0 := by
      change (eV (e (rRes ilL (coordRatio k)) * e x0) : Sa) = 0
      rw [hprod, map_zero]
    have hcr_eq : (eV (e (rRes ilL (coordRatio k))) : Sa) =
        algebraMap (ChR k 1) Sa (cVar k 1) := eB_coordRatio_eq k W a ha
    have hinj : fIn (algebraMap (ChR k 1) Sa) :=
      IsLocalization.injective Sa (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ha0))
    have hdomV : IsDomain Sa :=
      @IsLocalization.isDomain_of_le_nonZeroDivisors (ChR k 1) _ (sPw a) Sa _ _
        hloc _ (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ha0))
    have hne : (eV (e (rRes ilL (coordRatio k))) : Sa) ≠ 0 := by
      rw [hcr_eq]; intro h0; exact hvar1 (hinj (h0.trans (map_zero _).symm))
    let a1 : Sa := eV (e (rRes ilL (coordRatio k)))
    let a2 : Sa := eV (e x0)
    have hmul0' : a1 * a2 = 0 := hmul0
    exact (mul_eq_zero.mp hmul0').resolve_left hne
lemma x0_mono (hcov : sOp k 0 ⊔ sOp k 1 = ⊤) (h01 : iOp k = sOp k 0 ⊓ sOp k 1)
    (hmul : c0ToI k (cVar k 0) * c1ToI k (cVar k 1) = 1)
    (hdom1 : IsDomain (ChR k 1)) (hvar1 : cVar k 1 ≠ 0)
    (hpid1 : ∀ U : (Spec (cOf (ChR k 1))).Opens, ∃ a : ChR k 1, U = bOp a) :
    Mono (x0Hom k h01 hmul) := by
  refine ⟨fun {M} f g hfg => ?_⟩
  rw [← sub_eq_zero] at hfg ⊢; rw [← Preadditive.sub_comp] at hfg
  let d := f - g
  apply sEx; ext U m : 3; apply mEq2 (O0 k) hcov
  · exact congrArg (fun p => p.1.1)
      (congrArg (fun φ => ((SheafOfModules.Hom.val φ).app U).hom m) hfg)
  · have h1 := congrArg (fun p => p.1.2)
      (congrArg (fun φ => ((SheafOfModules.Hom.val φ).app U).hom m) hfg)
    exact cRatInj k hdom1 hvar1 hpid1 ilL h1
lemma awayApp {f : MvPolynomial (Fin 2) k} {d : ℕ}
    (hdeg : letI := grA (σ := Fin 2) (R := k); f ∈ P1G k d)
    (hd : 0 < d) :
    letI := grA (σ := Fin 2) (R := k)
    let R := cOf (HomogeneousLocalization.Away (P1G k) f)
    let j := Proj.awayι (P1G k) f hdeg hd
    let U := ProjectiveSpectrum.basicOpen (P1G k) f
    Proj.awayToSection (P1G k) f ≫ j.app U =
      (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map (hLE le_top).op :=
  awayApp_aux k hdeg hd
abbrev mvB0 : (pLn k).Modules := (sPf (j0 k)).obj (sUn (Spec (cOf (ChR k 0))).ringCatSheaf)
abbrev mvB1 : (pLn k).Modules := (sPf (j1 k)).obj (sUn (Spec (cOf (ChR k 1))).ringCatSheaf)
abbrev mvC01 : (pLn k).Modules := (sPf (j01 k)).obj (sUn (Spec (cOf (InR k))).ringCatSheaf)
private def tw2P {X Y : Scheme.{u}} {U0 U1 U01 Ui : X.Opens}
    (h01 : U01 = U0 ⊓ U1) (u : (X.ringCatSheaf.obj.obj (op U01))ˣ) (d : ℤ)
    (j : Y ⟶ X) [IsOpenImmersion j] (hj : j.opensRange = Ui)
    (pr : ∀ (U : X.Opens), ((twGen U0 U1 U01 h01 u d).obj (sUn X.ringCatSheaf)).val.obj (op U) →
        X.ringCatSheaf.obj.obj (op (Ui ⊓ U)))
    (hadd : ∀ U a b, pr U (a + b) = pr U a + pr U b)
    (hsmul : ∀ U r p, pr U (r • p) = rRes (ilR : Ui ⊓ U ≤ U) r * pr U p)
    (hres : ∀ {V₁ V₂ : X.Opens} (h : V₂ ≤ V₁) p, pr V₂ (((twGen U0 U1 U01 h01 u d).obj
        (sUn X.ringCatSheaf)).val.map (hLE h).op |>.hom p) =
        rRes (iiL Ui h) (pr V₁ p)) :
    (twGen U0 U1 U01 h01 u d).obj (sUn X.ringCatSheaf) ⟶ (sPf j).obj (sUn Y.ringCatSheaf) where
  val :=
    { app := fun U =>
        let e := pfUI j hj U.unop
        mHm (X := ((twGen U0 U1 U01 h01 u d).obj (sUn X.ringCatSheaf)).val.obj U)
          (Y := ((sPf j).obj (sUn Y.ringCatSheaf)).val.obj U)
          { toFun := fun p => e (pr U.unop p)
            map_add' := fun a b => (congrArg e (hadd U.unop a b)).trans (map_add e _ _)
            map_smul' := fun r p => (congrArg e (hsmul U.unop r p)).trans ((map_mul e _ _).trans
                (congrArg (· * e (pr U.unop p)) (pfUa j hj U.unop r))) }
      naturality := fun i => mEx (lEx fun p =>
        (congrArg (pfUI j hj _) (hres (leOfHom i.unop) p)).trans
          (pfUr j hj (leOfHom i.unop) (pr _ p)).symm) }
def mvF0 (h01 : iOp k = sOp k 0 ⊓ sOp k 1) (hmul : c0ToI k (cVar k 0) * c1ToI k (cVar k 1) = 1) :
    OSh k h01 hmul (-1) ⟶ mvB0 k :=
  tw2P h01 (u01 k h01 hmul) (-1) (j0 k) (j0R k) (fun _ p => p.1.1)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
def mvF1 (h01 : iOp k = sOp k 0 ⊓ sOp k 1) (hmul : c0ToI k (cVar k 0) * c1ToI k (cVar k 1) = 1) :
    OSh k h01 hmul (-1) ⟶ mvB1 k :=
  tw2P h01 (u01 k h01 hmul) (-1) (j1 k) (j1R k) (fun _ p => p.1.2)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
def mvF (h01 : iOp k = sOp k 0 ⊓ sOp k 1) (hmul : c0ToI k (cVar k 0) * c1ToI k (cVar k 1) = 1) :
    OSh k h01 hmul (-1) ⟶ mvB0 k ⊞ mvB1 k :=
  biprod.lift (mvF0 k h01 hmul) (mvF1 k h01 hmul)
private def pfUM {X Y1 Y2 : Scheme.{u}} {U1 U2 : X.Opens}
    (j1 : Y1 ⟶ X) [IsOpenImmersion j1] (hj1 : j1.opensRange = U1)
    (j2 : Y2 ⟶ X) [IsOpenImmersion j2] (hj2 : j2.opensRange = U2)
    (hle : U2 ≤ U1) (t : X.ringCatSheaf.obj.obj (op U2)) :
    (sPf j1).obj (sUn Y1.ringCatSheaf) ⟶ (sPf j2).obj (sUn Y2.ringCatSheaf) where
  val :=
    { app := fun U =>
        let e1 := pfUI j1 hj1 U.unop
        let e2 := pfUI j2 hj2 U.unop
        let hl : U2 ⊓ U.unop ≤ U1 ⊓ U.unop := inf_le_inf_right U.unop hle
        mHm (X := ((sPf j1).obj (sUn Y1.ringCatSheaf)).val.obj U)
          (Y := ((sPf j2).obj (sUn Y2.ringCatSheaf)).val.obj U)
          { toFun := fun a => e2 (rRes ilL t * rRes hl (e1.symm a))
            map_add' := fun a b => by
              let a' : Y1.ringCatSheaf.obj.obj (op (j1 ⁻¹ᵁ U.unop)) := a
              let b' : Y1.ringCatSheaf.obj.obj (op (j1 ⁻¹ᵁ U.unop)) := b
              exact (congrArg (fun z => e2 (rRes ilL t * z))
                ((congrArg (rRes hl) (map_add e1.symm a' b')).trans (map_add (rRes hl) _ _))).trans
                ((congrArg e2 (mul_add _ _ _)).trans (map_add e2 _ _))
            map_smul' := fun r a => by
              let a' : Y1.ringCatSheaf.obj.obj (op (j1 ⁻¹ᵁ U.unop)) := a
              let r1 : Y1.ringCatSheaf.obj.obj (op (j1 ⁻¹ᵁ U.unop)) := (j1.app U.unop).hom r
              have hsr : e1.symm (r1 * a') = rRes (ilR : U1 ⊓ U.unop ≤ U.unop) r * e1.symm a' :=
                e1.injective ((e1.apply_symm_apply _).trans
                  ((congrArg (· * a') (pfUa j1 hj1 U.unop r).symm).trans
                    ((congrArg (_ * ·) (e1.apply_symm_apply a').symm).trans (map_mul e1 _ _).symm)))
              refine (congrArg (fun z => e2 (rRes ilL t * rRes hl z)) hsr).trans ?_
              refine (congrArg (fun z => e2 (rRes ilL t * z)) ((map_mul (rRes hl) _ _).trans
                  (congrArg (· * _) (rRc hl ilR r)))).trans ?_
              let x1 : Γ(X, U2 ⊓ U.unop) := rRes ilL t
              let x2 : Γ(X, U2 ⊓ U.unop) := rRes (ilR : U2 ⊓ U.unop ≤ U.unop) r
              let x3 : Γ(X, U2 ⊓ U.unop) := rRes hl (e1.symm a')
              refine ((congrArg e2 (mul_left_comm x1 x2 x3)).trans (map_mul e2 _ _)).trans ?_
              exact congrArg (· * _) (pfUa j2 hj2 U.unop r) }
      naturality := fun {V₁ V₂} i => by
        apply mEx; apply lEx; intro (a : Y1.ringCatSheaf.obj.obj (op (j1 ⁻¹ᵁ V₁.unop)))
        let hpre : j1 ⁻¹ᵁ V₂.unop ≤ j1 ⁻¹ᵁ V₁.unop := fun _ hx => (leOfHom i.unop) hx
        let e1₁ := pfUI j1 hj1 V₁.unop
        let e1₂ := pfUI j1 hj1 V₂.unop
        let e2₂ := pfUI j2 hj2 V₂.unop
        have hsymm : e1₂.symm (rRes hpre a) = rRes (iiL U1 (leOfHom i.unop)) (e1₁.symm a) :=
          e1₂.injective ((e1₂.apply_symm_apply _).trans
            ((congrArg (rRes (X := Y1) hpre) (e1₁.apply_symm_apply a)).symm.trans
              (pfUr j1 hj1 (leOfHom i.unop) (e1₁.symm a))))
        refine (congrArg (fun z => e2₂ (rRes ilL t * rRes _ z)) hsymm).trans ?_
        let hi2 : U2 ⊓ V₂.unop ≤ U2 ⊓ V₁.unop := iiL U2 (leOfHom i.unop)
        let hl1 : U2 ⊓ V₁.unop ≤ U1 ⊓ V₁.unop := inf_le_inf_right V₁.unop hle
        exact (congrArg e2₂ ((congrArg₂ (· * ·) (rRc hi2 ilL t).symm
          ((rRc _ _ _).trans (rRc hi2 hl1 _).symm)).trans (map_mul (rRes hi2) _ _).symm)).trans
          (pfUr j2 hj2 (leOfHom i.unop) _).symm }
def mvG0 (h01 : iOp k = sOp k 0 ⊓ sOp k 1) (hmul : c0ToI k (cVar k 0) * c1ToI k (cVar k 1) = 1) :
    mvB0 k ⟶ mvC01 k :=
  pfUM (j0 k) (j0R k) (j01 k) (j01R k) (h01 ▸ ilL) (((u01 k h01 hmul) ^ (-1 : ℤ) : _) :
      (pLn k).ringCatSheaf.obj.obj (op (iOp k)))
def mvG1 (h01 : iOp k = sOp k 0 ⊓ sOp k 1) : mvB1 k ⟶ mvC01 k :=
  -pfUM (j1 k) (j1R k) (j01 k) (j01R k) (h01 ▸ ilR) 1
def mvG (h01 : iOp k = sOp k 0 ⊓ sOp k 1) (hmul : c0ToI k (cVar k 0) * c1ToI k (cVar k 1) = 1) :
    mvB0 k ⊞ mvB1 k ⟶ mvC01 k :=
  biprod.desc (mvG0 k h01 hmul) (mvG1 k h01)
private lemma mvSG {X Y0 Y1 Y01 : Scheme.{u}} {U0 U1 U01 : X.Opens}
    (hcov : U0 ⊔ U1 = ⊤) (h01 : U01 = U0 ⊓ U1) (u : (X.ringCatSheaf.obj.obj (op U01))ˣ)
    (i0 : Y0 ⟶ X) [IsOpenImmersion i0] (hi0 : i0.opensRange = U0)
    (i1 : Y1 ⟶ X) [IsOpenImmersion i1] (hi1 : i1.opensRange = U1)
    (i01 : Y01 ⟶ X) [IsOpenImmersion i01] (hi01 : i01.opensRange = U01)
    (hses : ∀ {A B C : X.Modules} (f : A ⟶ B) (g : B ⟶ C),
      (∀ U : X.Opens, fIn (f.val.app (op U)).hom) →
      (hfg : f ≫ g = 0) →
      (∀ (U : X.Opens) (b : B.val.obj (op U)),
        (g.val.app (op U)).hom b = 0 → ∃ a, (f.val.app (op U)).hom a = b) →
      (∀ (U : X.Opens) (x : X) (_ : x ∈ U) (c : C.val.obj (op U)),
        ∃ (V : X.Opens) (hVU : V ≤ U) (_ : x ∈ V) (b : B.val.obj (op V)),
          (g.val.app (op V)).hom b = (C.val.map (hLE hVU).op).hom c) →
      SEx (sMk f g hfg)) :
    let f0 := tw2P h01 u (-1) i0 hi0 (fun _ p => p.1.1)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
    let f1 := tw2P h01 u (-1) i1 hi1 (fun _ p => p.1.2)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
    let t01 : X.ringCatSheaf.obj.obj (op U01) := ((u ^ (-1 : ℤ) : _) : _)
    let g0 := pfUM i0 hi0 i01 hi01 (h01 ▸ ilL) t01
    let g1 := -pfUM i1 hi1 i01 hi01 (h01 ▸ ilR) 1
    let f := biprod.lift f0 f1
    let g := biprod.desc g0 g1
    ∃ hfg : f ≫ g = 0, SEx (sMk f g hfg) := by
  intro f0 f1 t01 g0 g1 f g
  let B0 := (sPf i0).obj (sUn Y0.ringCatSheaf)
  let B1 := (sPf i1).obj (sUn Y1.ringCatSheaf)
  have hgb : ∀ (U : X.Opens) (b : (B0 ⊞ B1).val.obj (op U)), (g.val.app (op U)).hom b =
        let e0 := pfUI i0 hi0 U
        let e1 := pfUI i1 hi1 U
        let e01 := pfUI i01 hi01 U
        e01 (rRes ilL t01 * rRes (lIL U0 U1 U01 h01 U)
              (e0.symm (((biprod.fst : B0 ⊞ B1 ⟶ B0).val.app (op U)).hom b)) -
          rRes (lIR U0 U1 U01 h01 U)
            (e1.symm (((biprod.snd : B0 ⊞ B1 ⟶ B1).val.app (op U)).hom b))) := fun U b => by
    have hsplit : b = ((biprod.inl : B0 ⟶ B0 ⊞ B1).val.app (op U)).hom
          (((biprod.fst : B0 ⊞ B1 ⟶ B0).val.app (op U)).hom b) +
        ((biprod.inr : B1 ⟶ B0 ⊞ B1).val.app (op U)).hom
          (((biprod.snd : B0 ⊞ B1 ⟶ B1).val.app (op U)).hom b) :=
      (congrArg (fun φ => ((SheafOfModules.Hom.val φ).app (op U)).hom b)
        (biprod.total : (biprod.fst : B0 ⊞ B1 ⟶ B0) ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙
          _)).symm
    conv_lhs => rw [hsplit]
    rw [map_add]; change (((biprod.inl : B0 ⟶ B0 ⊞ B1) ≫ g).val.app (op U)).hom _ +
      (((biprod.inr : B1 ⟶ B0 ⊞ B1) ≫ g).val.app (op U)).hom _ = _
    have hd0 : (biprod.inl : B0 ⟶ B0 ⊞ B1) ≫ g = g0 := biprod.inl_desc _ _
    have hd1 : (biprod.inr : B1 ⟶ B0 ⊞ B1) ≫ g = g1 := biprod.inr_desc _ _
    rw [hd0, hd1]; change (pfUI i01 hi01 U) _ +
      -(pfUI i01 hi01 U) (rRes ilL 1 * _) =
      (pfUI i01 hi01 U) (_ - _)
    rw [map_one, one_mul, sub_eq_add_neg, map_add, map_neg]
  have hfst : ∀ (U : X.Opens) p,
      ((biprod.fst : B0 ⊞ B1 ⟶ B0).val.app (op U)).hom ((f.val.app (op U)).hom p) =
        pfUI i0 hi0 U p.1.1 := fun U p => by
    change ((f ≫ (biprod.fst : B0 ⊞ B1 ⟶ B0)).val.app (op U)).hom p = _
    have hf : f ≫ (biprod.fst : B0 ⊞ B1 ⟶ B0) = f0 := biprod.lift_fst _ _
    rw [hf]; rfl
  have hsnd : ∀ (U : X.Opens) p,
      ((biprod.snd : B0 ⊞ B1 ⟶ B1).val.app (op U)).hom ((f.val.app (op U)).hom p) =
        pfUI i1 hi1 U p.1.2 := fun U p => by
    change ((f ≫ (biprod.snd : B0 ⊞ B1 ⟶ B1)).val.app (op U)).hom p = _
    have hf : f ≫ (biprod.snd : B0 ⊞ B1 ⟶ B1) = f1 := biprod.lift_snd _ _
    rw [hf]; rfl
  have hfg : f ≫ g = 0 := by
    apply sEx; ext U p : 3; change (g.val.app (op U.unop)).hom ((f.val.app (op U.unop)).hom p) = 0
    rw [hgb U.unop]
    let e0 := pfUI i0 hi0 U.unop
    let e1 := pfUI i1 hi1 U.unop
    let e01 := pfUI i01 hi01 U.unop
    exact (congrArg e01 ((congrArg₂ (· - ·) (congrArg (rRes ilL t01 * ·)
        (congrArg (rRes (lIL U0 U1 U01 h01 U.unop))
          ((congrArg e0.symm (hfst U.unop p)).trans (e0.symm_apply_apply p.1.1))))
      (congrArg (rRes (lIR U0 U1 U01 h01 U.unop))
        ((congrArg e1.symm (hsnd U.unop p)).trans (e1.symm_apply_apply p.1.2)))).trans
        (sub_eq_zero.mpr p.2))).trans (map_zero e01)
  refine ⟨hfg, hses f g (fun U p q hpq => sEt (Prod.ext ((pfUI i0 hi0 U).injective
        ((hfst U p).symm.trans ((congrArg _ hpq).trans (hfst U q))))
      ((pfUI i1 hi1 U).injective
        ((hsnd U p).symm.trans ((congrArg _ hpq).trans (hsnd U q)))))) hfg (fun U b hb => ?_)
    (fun U x hxU c => ?_)⟩
  · rw [hgb U b] at hb
    let e0 := pfUI i0 hi0 U
    let e1 := pfUI i1 hi1 U
    let e01 := pfUI i01 hi01 U
    let p : ((twGen U0 U1 U01 h01 u (-1)).obj (sUn X.ringCatSheaf)).val.obj (op U) :=
      ⟨(e0.symm (((biprod.fst : B0 ⊞ B1 ⟶ B0).val.app (op U)).hom b),
        e1.symm (((biprod.snd : B0 ⊞ B1 ⟶ B1).val.app (op U)).hom b)),
        sub_eq_zero.mp (e01.injective (hb.trans (map_zero e01).symm))⟩
    have htot := fun z => congrArg (fun φ => ((SheafOfModules.Hom.val φ).app (op U)).hom z)
      (biprod.total : (biprod.fst : B0 ⊞ B1 ⟶ B0) ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 _)
    exact ⟨p, (htot _).symm.trans ((congrArg₂ (· + ·)
      (congrArg ((biprod.inl : B0 ⟶ B0 ⊞ B1).val.app (op U)).hom
        ((hfst U p).trans (e0.apply_symm_apply _)))
      (congrArg ((biprod.inr : B1 ⟶ B0 ⊞ B1).val.app (op U)).hom
        ((hsnd U p).trans (e1.apply_symm_apply _)))).trans (htot b))⟩
  · rcases (show x ∈ U0 ⊔ U1 from hcov.symm ▸ trivial) with hx0 | hx1
    · let V : X.Opens := U0 ⊓ U
      refine ⟨V, ilR, ⟨hx0, hxU⟩, ?_⟩
      let e1 := pfUI i1 hi1 V
      let e01 := pfUI i01 hi01 V
      let cV := ((sPf i01).obj (sUn _)).val.map (hLE (ilR : V ≤ U)).op |>.hom c
      have hle : U1 ⊓ V ≤ U01 ⊓ V := fun _ hx => ⟨h01.symm ▸ ⟨hx.2.1, hx.1⟩, hx.2⟩
      let a1 := e1 (-rRes hle (e01.symm cV))
      refine ⟨((biprod.inr : B1 ⟶ B0 ⊞ B1).val.app (op V)).hom a1, ?_⟩
      change (((biprod.inr : B1 ⟶ B0 ⊞ B1) ≫ g).val.app (op V)).hom a1 = cV
      have hd1 : (biprod.inr : B1 ⟶ B0 ⊞ B1) ≫ g = g1 := biprod.inr_desc _ _
      rw [hd1]; change -e01 (rRes ilL 1 * rRes _ (e1.symm a1)) = cV
      rw [map_one, one_mul]; exact (congrArg Neg.neg (congrArg e01
        ((congrArg (rRes _) (e1.symm_apply_apply _)).trans ((map_neg (rRes _) _).trans
          (congrArg Neg.neg ((rRc _ hle _).trans (congrArg (fun φ => (CommRingCat.Hom.hom φ) _)
              (X.presheaf.map_id _)))))))).trans
        (((congrArg Neg.neg (map_neg e01 _)).trans (neg_neg _)).trans (e01.apply_symm_apply cV))
    · let V : X.Opens := U1 ⊓ U
      refine ⟨V, ilR, ⟨hx1, hxU⟩, ?_⟩
      let e0 := pfUI i0 hi0 V
      let e01 := pfUI i01 hi01 V
      let cV := ((sPf i01).obj (sUn _)).val.map (hLE (ilR : V ≤ U)).op |>.hom c
      have hle : U0 ⊓ V ≤ U01 ⊓ V := fun _ hx => ⟨h01.symm ▸ ⟨hx.1, hx.2.1⟩, hx.2⟩
      let s : X.ringCatSheaf.obj.obj (op U01) := (u : _)
      let a0 := e0 (rRes (hle.trans ilL) s * rRes hle (e01.symm cV))
      refine ⟨((biprod.inl : B0 ⟶ B0 ⊞ B1).val.app (op V)).hom a0, ?_⟩
      change (((biprod.inl : B0 ⟶ B0 ⊞ B1) ≫ g).val.app (op V)).hom a0 = cV
      have hd0 : (biprod.inl : B0 ⟶ B0 ⊞ B1) ≫ g = g0 := biprod.inl_desc _ _
      rw [hd0]; change e01 (rRes ilL t01 * rRes _ (e0.symm a0)) = cV
      have hts : t01 * s = 1 := by
        change ((u ^ (-1 : ℤ) : _) : X.ringCatSheaf.obj.obj (op U01)) * s = 1
        rw [zpow_neg_one]; exact u.inv_mul
      have hmul_eq : rRes (ilL : U01 ⊓ V ≤ U01) t01 *
          rRes (lIL U0 U1 U01 h01 V) (e0.symm a0) = e01.symm cV := by
        rw [e0.symm_apply_apply, map_mul, rRc, rRc, ← mul_assoc, ← map_mul, hts, map_one, one_mul]
        exact congrArg (fun φ => (CommRingCat.Hom.hom φ) _) (X.presheaf.map_id _)
      exact (congrArg e01 hmul_eq).trans (e01.apply_symm_apply cV)
private lemma biprod_desc_bij {X : Scheme.{u}} {B0 B1 C : X.Modules} {R0 R1 R01 : Type u}
    (g0 : B0 ⟶ C) (g1 : B1 ⟶ C) (e0 : R0 ≃ B0.val.obj (op ⊤)) (e1 : R1 ≃ B1.val.obj (op ⊤))
    (e01 : R01 ≃ C.val.obj (op ⊤)) (φ : R0 × R1 → R01) (hbij : fBj φ)
    (hc : ∀ p q, (g0.val.app (op ⊤)).hom (e0 p) + (g1.val.app (op ⊤)).hom (e1 q) =
      e01 (φ (p, q))) :
    fBj ((biprod.desc g0 g1).val.app (op ⊤)).hom := by
  let inlT := ((biprod.inl : B0 ⟶ B0 ⊞ B1).val.app (op ⊤)).hom
  let inrT := ((biprod.inr : B1 ⟶ B0 ⊞ B1).val.app (op ⊤)).hom
  let fstT := ((biprod.fst : B0 ⊞ B1 ⟶ B0).val.app (op ⊤)).hom
  let sndT := ((biprod.snd : B0 ⊞ B1 ⟶ B1).val.app (op ⊤)).hom
  let pe : R0 × R1 ≃ (B0 ⊞ B1).val.obj (op ⊤) :=
    { toFun := fun pq => inlT (e0 pq.1) + inrT (e1 pq.2)
      invFun := fun b => (e0.symm (fstT b), e1.symm (sndT b))
      left_inv := fun ⟨p, q⟩ => Prod.ext
        ((congrArg e0.symm ((map_add fstT _ _).trans ((congrArg₂ (· + ·)
          (congrArg (fun ψ : B0 ⟶ B0 => (ψ.val.app (op ⊤)).hom (e0 p)) biprod.inl_fst)
          (congrArg (fun ψ : B1 ⟶ B0 => (ψ.val.app (op ⊤)).hom (e1 q)) biprod.inr_fst)).trans
          (add_zero _)))).trans (e0.symm_apply_apply p))
        ((congrArg e1.symm ((map_add sndT _ _).trans ((congrArg₂ (· + ·)
          (congrArg (fun ψ : B0 ⟶ B1 => (ψ.val.app (op ⊤)).hom (e0 p)) biprod.inl_snd)
          (congrArg (fun ψ : B1 ⟶ B1 => (ψ.val.app (op ⊤)).hom (e1 q)) biprod.inr_snd)).trans
          (zero_add _)))).trans (e1.symm_apply_apply q))
      right_inv := fun b => (congrArg₂ (· + ·) (congrArg inlT (e0.apply_symm_apply _))
        (congrArg inrT (e1.apply_symm_apply _))).trans
        (congrArg (fun ψ : B0 ⊞ B1 ⟶ B0 ⊞ B1 => (ψ.val.app (op ⊤)).hom b) biprod.total) }
  have hcomm : ((biprod.desc g0 g1).val.app (op ⊤)).hom ∘ pe = e01 ∘ φ := funext fun ⟨p, q⟩ =>
    (map_add ((biprod.desc g0 g1).val.app (op ⊤)).hom _ _).trans ((congrArg₂ (· + ·)
      (congrArg (fun ψ : B0 ⟶ C => (ψ.val.app (op ⊤)).hom (e0 p)) (biprod.inl_desc g0 g1))
      (congrArg (fun ψ : B1 ⟶ C => (ψ.val.app (op ⊤)).hom (e1 q)) (biprod.inr_desc g0 g1))).trans
      (hc p q))
  exact (fBj.of_comp_iff _ pe.bijective).mp (hcomm ▸ e01.bijective.comp hbij)
lemma mvSesBij (hcov : sOp k 0 ⊔ sOp k 1 = ⊤) (h01 : iOp k = sOp k 0 ⊓ sOp k 1)
    (hmul : c0ToI k (cVar k 0) * c1ToI k (cVar k 1) = 1)
    (hbij : fBj (fun pq : ChR k 0 × ChR k 1 => c0ToI k (cVar k 0 * pq.1) - c1ToI k pq.2))
    (hses : ∀ {A B C : (pLn k).Modules} (f : A ⟶ B) (g : B ⟶ C),
      (∀ U : (pLn k).Opens, fIn (f.val.app (op U)).hom) →
      (hfg : f ≫ g = 0) →
      (∀ (U : (pLn k).Opens) (b : B.val.obj (op U)),
        (g.val.app (op U)).hom b = 0 → ∃ a, (f.val.app (op U)).hom a = b) →
      (∀ (U : (pLn k).Opens) (x : pLn k) (_ : x ∈ U) (c : C.val.obj (op U)),
        ∃ (V : (pLn k).Opens) (hVU : V ≤ U) (_ : x ∈ V) (b : B.val.obj (op V)),
          (g.val.app (op V)).hom b = (C.val.map (hLE hVU).op).hom c) →
      SEx (sMk f g hfg)) :
    ∃ hfg : mvF k h01 hmul ≫ mvG k h01 hmul = 0, SEx (sMk (mvF k h01 hmul) (mvG k h01 hmul) hfg) ∧
      fBj ((mvG k h01 hmul).val.app (op ⊤)).hom := by
  obtain ⟨hfg, hse⟩ := mvSG hcov h01 (u01 k h01 hmul)
    (j0 k) (j0R k) (j1 k) (j1R k) (j01 k) (j01R k) hses
  refine ⟨hfg, hse, ?_⟩
  · let e0 := pfUI (j0 k) (j0R k) ⊤
    let e1 := pfUI (j1 k) (j1R k) ⊤
    let e01 := pfUI (j01 k) (j01R k) ⊤
    let r0 : ChR k 0 ≃ ((pLn k).ringCatSheaf.obj.obj (op (sOp k 0 ⊓ ⊤))) :=
      (Equiv.ofBijective (chart0ToSec k) (chart0ToSec_bijective k)).trans ((pLn k).presheaf.mapIso
          (eqToIso (inf_top_eq (sOp k 0))).op).commRingCatIsoToRingEquiv.toEquiv
    let r1 : ChR k 1 ≃ ((pLn k).ringCatSheaf.obj.obj (op (sOp k 1 ⊓ ⊤))) :=
      (Equiv.ofBijective (chart1ToSec k) (chart1ToSec_bijective k)).trans ((pLn k).presheaf.mapIso
          (eqToIso (inf_top_eq (sOp k 1))).op).commRingCatIsoToRingEquiv.toEquiv
    let r01 : InR k ≃ ((pLn k).ringCatSheaf.obj.obj (op (iOp k ⊓ ⊤))) :=
      (Equiv.ofBijective (i2Sc k) (interToSec_bijective k)).trans ((pLn k).presheaf.mapIso
          (eqToIso (inf_top_eq (iOp k))).op).commRingCatIsoToRingEquiv.toEquiv
    refine biprod_desc_bij (mvG0 k h01 hmul) (mvG1 k h01) (r0.trans e0.toEquiv)
      (r1.trans e1.toEquiv) (r01.trans e01.toEquiv) _ hbij fun p q => ?_
    change e01 (rRes ilL _ * rRes _ (e0.symm (e0 (r0 p)))) +
      -e01 (rRes ilL 1 * rRes _ (e1.symm (e1 (r1 q)))) =
      e01 (rRes ilL (i2Sc k _))
    rw [e0.symm_apply_apply, e1.symm_apply_apply, map_one, one_mul, ← map_neg, ← map_add,
      ← sub_eq_add_neg]
    congr 1
    have hr0 : rRes (lIL _ _ _ h01 ⊤) (r0 p) =
        rRes ilL (i2Sc k (c0ToI k p)) := by
      change rRes _ (rRes ilL (chart0ToSec k p)) = _
      rw [rRc, ← chart0ToSec_res k (h01 ▸ ilL) p, rRc]
    have hr1 : rRes (lIR _ _ _ h01 ⊤) (r1 q) =
        rRes ilL (i2Sc k (c1ToI k q)) := by
      change rRes _ (rRes ilL (chart1ToSec k q)) = _
      rw [rRc, ← chart1ToSec_res k (h01 ▸ ilR) q, rRc]
    have ht : ((((u01 k h01 hmul) ^ (-1 : ℤ) : _) :
          (pLn k).ringCatSheaf.obj.obj (op (iOp k))) : _) =
        i2Sc k (c0ToI k (cVar k 0)) := by
      rw [zpow_neg_one]; exact chart0ToSec_res k (h01 ▸ ilL) (cVar k 0)
    rw [hr0, hr1, ht, map_sub, map_sub, map_mul, map_mul, map_mul]
open scoped ZeroObject in
lemma dHomUnitSes {X : Scheme.{u}} [HasDerivedCategory.{u + 1} X.Modules]
    (hneg : ∀ (M N : X.Modules) (m : ℤ), m < 0 → ∀ f : (dSg X.Modules 0).obj M ⟶
        ((dSg X.Modules 0).obj N)⟦m⟧, f = 0)
    (hlift_top : ∀ {B C : X.Modules} (g : B ⟶ C), fSj (g.val.app (op ⊤)).hom →
      ∀ φ : sUn X.ringCatSheaf ⟶ C, ∃ ψ, ψ ≫ g = φ)
    (hdt : ∀ {A B C : X.Modules} {f : A ⟶ B} {g : B ⟶ C} (hfg : f ≫ g = 0), SEx (sMk f g hfg) →
      ∃ δ : (dSg X.Modules 0).obj C ⟶ ((dSg X.Modules 0).obj A)⟦(1 : ℤ)⟧,
        tMk ((dSg X.Modules 0).map f) ((dSg X.Modules 0).map g) δ ∈ distTriang (dCt X.Modules))
    (hlift_dt : ∀ {E A B C : dCt X.Modules} {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ A⟦(1 : ℤ)⟧},
      tMk f g h ∈ distTriang (dCt X.Modules) →
      ∀ (m : ℤ) (α : E ⟶ A⟦m⟧), α ≫ f⟦m⟧' = 0 →
      ∃ β : E ⟶ C⟦m - 1⟧, β ≫ h⟦m - 1⟧' ≫ (shA (dCt X.Modules) 1 (m - 1) m
          (by omega)).inv.app A = α)
    {A B C : X.Modules} {f : A ⟶ B} {g : B ⟶ C} (hfg : f ≫ g = 0)
    (hS : SEx (sMk f g hfg))
    (hbij : fBj (g.val.app (op ⊤)).hom)
    (hB : ∀ m : ℤ, m ≠ 0 → ∀ α : (dSg X.Modules 0).obj (sUn X.ringCatSheaf) ⟶
        ((dSg X.Modules 0).obj B)⟦m⟧, α = 0)
    (hC : ∀ m : ℤ, m ≠ 0 → ∀ α : (dSg X.Modules 0).obj (sUn X.ringCatSheaf) ⟶
        ((dSg X.Modules 0).obj C)⟦m⟧, α = 0)
    (m : ℤ)
    (α : (dSg X.Modules 0).obj (sUn X.ringCatSheaf) ⟶ ((dSg X.Modules 0).obj A)⟦m⟧) : α = 0 := by
  let s0 := dSg X.Modules 0
  let U0 : X.Modules := sUn X.ringCatSheaf
  by_cases hlt : m < 0
  · exact hneg U0 A m hlt α
  · by_cases hm0 : m = 0
    · subst hm0
      have := hS.mono_f
      let α' : s0.obj U0 ⟶ s0.obj A := α ≫ (shZ (dCt X.Modules) ℤ).hom.app (s0.obj A)
      obtain ⟨φ, hφ⟩ := s0.map_surjective α'
      let oneT : (sUn X.ringCatSheaf).val.obj (op ⊤) := (1 : X.ringCatSheaf.obj.obj (op ⊤))
      have hφg : ((φ ≫ f).val.app (op ⊤)).hom oneT = 0 :=
        hbij.1 (by
          have h0 : φ ≫ (f ≫ g) = 0 := (congrArg (φ ≫ ·) hfg).trans comp_zero
          change ((φ ≫ (f ≫ g)).val.app (op ⊤)).hom oneT = (g.val.app (op ⊤)).hom 0
          rw [h0, map_zero]; rfl)
      have hφf : φ ≫ f = 0 := by
        apply sEx; apply pEx; funext W; apply mEx; apply lEx; intro r
        let r' : X.ringCatSheaf.obj.obj W := r
        have hnat := mHR (φ ≫ f) (le_top : W.unop ≤ ⊤) oneT
        have h1W : ((φ ≫ f).val.app W).hom (mRes (sUn X.ringCatSheaf) le_top oneT) = 0 :=
          hnat.trans (by rw [hφg]; exact map_zero _)
        have hr : (r : (sUn X.ringCatSheaf).val.obj W) =
            r' • mRes (sUn X.ringCatSheaf) (le_top : W.unop ≤ ⊤) oneT := by
          change r' = r' * rRes le_top 1; rw [map_one, mul_one]
        change ((φ ≫ f).val.app W).hom r = 0
        rw [hr, map_smul, h1W, smul_zero]
      have hφ0 : φ = 0 := (cancel_mono f).mp (hφf.trans zero_comp.symm)
      have hα' : α' = 0 := hφ.symm.trans ((congrArg s0.map hφ0).trans (Functor.map_zero s0 _ _))
      exact (cancel_mono ((shZ (dCt X.Modules) ℤ).hom.app (s0.obj A))).mp
        (hα'.trans zero_comp.symm)
    · obtain ⟨δ, hT⟩ := hdt hfg hS
      have hαf : α ≫ (s0.map f)⟦m⟧' = 0 := hB m hm0 _
      obtain ⟨β, hβ⟩ := hlift_dt hT m α hαf
      by_cases hm1 : m = 1
      · subst hm1
        rw [← hβ]
        have hzero_goal : ∀ (z0 : ℤ) (hz0 : z0 = 0) (β0 : s0.obj U0 ⟶ (s0.obj C)⟦z0⟧)
            (w : (s0.obj A)⟦(1 : ℤ)⟧⟦z0⟧ ⟶ (s0.obj A)⟦(1 : ℤ)⟧),
            β0 ≫ δ⟦z0⟧' ≫ w = 0 := by
          rintro _ rfl β0 w
          let β' : s0.obj U0 ⟶ s0.obj C := β0 ≫ (shZ (dCt X.Modules) ℤ).hom.app (s0.obj C)
          obtain ⟨φ, hφ⟩ := s0.map_surjective β'
          obtain ⟨ψ, hψ⟩ := hlift_top g hbij.2 φ
          have hβeq : β0 = s0.map ψ ≫ s0.map g ≫
              (shZ (dCt X.Modules) ℤ).inv.app (s0.obj C) := by
            rw [← cancel_mono ((shZ (dCt X.Modules) ℤ).hom.app (s0.obj C))]
            have hrhs : (s0.map ψ ≫ s0.map g ≫ (shZ (dCt X.Modules) ℤ).inv.app (s0.obj C)) ≫
                (shZ (dCt X.Modules) ℤ).hom.app (s0.obj C) =
                s0.map ψ ≫ s0.map g := by
              simp only [cAs, Iso.inv_hom_id_app]; exact by simp
            rw [hrhs]; exact ((s0.map_comp ψ g).symm.trans ((congrArg s0.map hψ).trans hφ)).symm
          have hgd : s0.map g ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ hT
          have hδ0 : (shZ (dCt X.Modules) ℤ).inv.app (s0.obj C) ≫ δ⟦(0 : ℤ)⟧' =
              δ ≫ (shZ (dCt X.Modules) ℤ).inv.app ((s0.obj A)⟦(1 : ℤ)⟧) :=
            ((shZ (dCt X.Modules) ℤ).inv.naturality δ).symm
          rw [hβeq]; simp only [cAs]; rw [← cAs ((shZ _ ℤ).inv.app (s0.obj C)) (δ⟦(0 : ℤ)⟧'),
            hδ0, cAs δ, ← cAs (s0.map g) δ, hgd, zero_comp, comp_zero]
        exact hzero_goal (1 - 1) (sub_self 1) β _
      · have hβ0 : β = 0 := hC (m - 1) (by omega) β
        rw [← hβ, hβ0, zero_comp]
private lemma derived_zero_of_equiv {C : Type (u + 1)} [Category.{u} C] [Abelian C]
    [HasDerivedCategory.{u + 1} C] (F G : C ⥤ C) [F.Additive] [G.Additive]
    [F.IsEquivalence] [G.IsEquivalence]
    (hFG : F ⋙ G ≅ 𝟭 C) {A B A' B' : C} (eA : A' ≅ F.obj A) (eB : F.obj B ≅ B') (m : ℤ)
    (h0 : ∀ β : (dSg C 0).obj A' ⟶ ((dSg C 0).obj B')⟦m⟧, β = 0)
    (f : (dSg C 0).obj A ⟶ ((dSg C 0).obj B)⟦m⟧) : f = 0 := by
  let DF := F.mapDerivedCategory
  let DG := G.mapDerivedCategory
  let s0 := dSg C 0
  let eSrc : s0.obj A' ≅ DF.obj (s0.obj A) :=
    s0.mapIso eA ≪≫ ((F.mapDerivedCategorySingleFunctor 0).app A).symm
  let eTgt : DF.obj ((s0.obj B)⟦m⟧) ≅ (s0.obj B')⟦m⟧ :=
    (DF.commShiftIso m).app _ ≪≫ (shF _ m).mapIso
      ((F.mapDerivedCategorySingleFunctor 0).app B ≪≫ s0.mapIso eB)
  have hDF0 : DF.map f = 0 := (cancel_epi eSrc.hom).mp ((cancel_mono eTgt.hom).mp
    (by simpa only [cAs, comp_zero, zero_comp] using h0 (eSrc.hom ≫ DF.map f ≫ eTgt.hom)))
  let qF := dQ (C := C)
  let eQ : qF ⋙ (DF ⋙ DG) ≅ qF ⋙ 𝟭 (dCt C) := (Functor.associator qF DF DG).symm ≪≫
      Functor.isoWhiskerRight F.mapDerivedCategoryFactors DG ≪≫
      Functor.associator _ qF DG ≪≫
      Functor.isoWhiskerLeft _ G.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ qF).symm ≪≫
      Functor.isoWhiskerRight (NatIso.ofComponents
        (fun K => HomologicalComplex.Hom.isoOfComponents (fun i => hFG.app (K.X i))
          (fun i j _ => (hFG.hom.naturality (K.d i j)).symm))
        (fun {K L : cCh C ℤ} (φ : K ⟶ L) =>
          HomologicalComplex.hom_ext _ _ (fun i => hFG.hom.naturality (φ.f i))) :
        (F.mapHomologicalComplex (cUp ℤ) ⋙ G.mapHomologicalComplex (cUp ℤ)) ≅ 𝟭 (cCh C ℤ)) qF ≪≫
      Functor.leftUnitor qF ≪≫ (Functor.rightUnitor qF).symm
  let eId : DF ⋙ DG ≅ 𝟭 (dCt C) :=
    Localization.liftNatIso qF (HomologicalComplex.quasiIso C (cUp ℤ))
      ((qF ⋙ DF) ⋙ DG) (qF ⋙ 𝟭 _) (DF ⋙ DG) (𝟭 _) (Functor.associator qF DF DG ≪≫ eQ)
  have hnat := eId.hom.naturality f
  have h0' : DG.map (DF.map f) = 0 := (congrArg DG.map hDF0).trans (Functor.map_zero DG _ _)
  change DG.map (DF.map f) ≫ eId.hom.app _ = eId.hom.app _ ≫ f at hnat
  rw [h0', zero_comp] at hnat
  exact (cancel_epi (eId.hom.app _)).mp (hnat.symm.trans comp_zero.symm)
lemma dHomOSub1 [HasDerivedCategory.{u + 1} (pLn k).Modules] (hcov : sOp k 0 ⊔ sOp k 1 = ⊤)
    (h01 : iOp k = sOp k 0 ⊓ sOp k 1)
    (hmul : c0ToI k (cVar k 0) * c1ToI k (cVar k 1) = 1)
    (h0 : ∀ m : ℤ, ∀ α : (dSg (pLn k).Modules 0).obj (O0 k) ⟶ ((dSg (pLn k).Modules 0).obj
          (OSh k h01 hmul (-1)))⟦m⟧, α = 0)
    (d m : ℤ)
    (f : (dSg (pLn k).Modules 0).obj (OSh k h01 hmul d) ⟶ ((dSg (pLn k).Modules 0).obj
        (OSh k h01 hmul (d - 1)))⟦m⟧) : f = 0 := by
  have : (p1Tw k h01 hmul (-d)).IsEquivalence :=
    twEqv (sOp k 0) (sOp k 1) (iOp k) h01 (u01 k h01 hmul) hcov (-d)
  have : (p1Tw k h01 hmul d).IsEquivalence :=
    twEqv (sOp k 0) (sOp k 1) (iOp k) h01 (u01 k h01 hmul) hcov d
  exact derived_zero_of_equiv (p1Tw k h01 hmul (-d)) (p1Tw k h01 hmul d)
    (twComp _ _ _ h01 (u01 k h01 hmul) (-d) d ≪≫ eqToIso (congrArg (p1Tw k h01 hmul) (naC d)) ≪≫
      twZero _ _ _ h01 (u01 k h01 hmul) hcov)
    ((twZero _ _ _ h01 (u01 k h01 hmul) hcov).symm.app (O0 k) ≪≫
      eqToIso (congrArg (OSh k h01 hmul) (anC d).symm) ≪≫
      (twComp _ _ _ h01 (u01 k h01 hmul) d (-d)).symm.app (O0 k))
    ((twComp _ _ _ h01 (u01 k h01 hmul) (d - 1) (-d)).app (O0 k) ≪≫
      eqToIso (congrArg (OSh k h01 hmul) (by omega)))
    m (h0 m) f
lemma dHomO2O0 [HasDerivedCategory.{u + 1} (pLn k).Modules] (h01 : iOp k = sOp k 0 ⊓ sOp k 1)
    (hmul : c0ToI k (cVar k 0) * c1ToI k (cVar k 1) = 1)
    (hmono : Mono (x0Hom k h01 hmul))
    (h21 : ∀ f : (dSg (pLn k).Modules 0).obj (OSh k h01 hmul 2) ⟶ ((dSg (pLn k).Modules 0).obj
        (OSh k h01 hmul 1))⟦(0 : ℤ)⟧, f = 0)
    (f : (dSg (pLn k).Modules 0).obj (OSh k h01 hmul 2) ⟶
      (dSg (pLn k).Modules 0).obj (O0 k)) : f = 0 := by
  let s0 := dSg (pLn k).Modules 0
  obtain ⟨φ, hφ⟩ := s0.map_surjective f
  have hcomp : s0.map (φ ≫ x0Hom k h01 hmul) ≫ (shZ (dCt _) ℤ).inv.app _ = 0 := h21 _
  have hcomp' : s0.map (φ ≫ x0Hom k h01 hmul) = 0 :=
    (cancel_mono ((shZ _ ℤ).inv.app _)).mp (hcomp.trans zero_comp.symm)
  have hφx : φ ≫ x0Hom k h01 hmul = 0 :=
    s0.map_injective (hcomp'.trans (Functor.map_zero s0 _ _).symm)
  have hφ0 : φ = 0 := by
    have := hmono
    exact (cancel_mono (x0Hom k h01 hmul)).mp (hφx.trans zero_comp.symm)
  rw [← hφ, hφ0, s0.map_zero]
def eval0 (e1 : Polynomial k ≃+* ChR k 1) : ChR k 1 →+* k :=
  (Polynomial.evalRingHom 0).comp e1.symm.toRingHom
def kMod1 (e1 : Polynomial k ≃+* ChR k 1) : ModuleCat.{u} (cOf (ChR k 1)) :=
  letI : Module (cOf (ChR k 1)) k := Module.compHom k (eval0 k e1)
  mOf (cOf (ChR k 1)) k
def OpS (e1 : Polynomial k ≃+* ChR k 1) : (pLn k).Modules := (sPf (j1 k)).obj (tilde (kMod1 k e1))
lemma kM1D (e1 : Polynomial k ≃+* ChR k 1) (a : ChR k 1) : (eval0 k e1 a = 0 →
      Subsingleton ((tilde (kMod1 k e1)).val.obj (op (bOp a)))) ∧
    (eval0 k e1 a ≠ 0 → fBj (tOp (kMod1 k e1) (bOp a)).hom) := by
  let RC1 := cOf (ChR k 1)
  let a' : RC1 := a
  let M : ModuleCat.{u} RC1 := kMod1 k e1
  let f := (tOp M (bOp a')).hom
  have hloc : IsLocalizedModule (sPw a') f := IsLocalizedModule.of_linearEquiv (sPw a')
      (StructureSheaf.toOpenₗ RC1 M (bOp a'))
      ((tilde.modulesSpecToSheafIso M).app (op (bOp a'))).toLinearEquiv.symm
  refine ⟨fun ha0 => ⟨fun x y => ?_⟩, fun hane => ⟨fun v w hvw => ?_, fun x => ?_⟩⟩
  · obtain ⟨⟨m₁, s₁⟩, rfl⟩ := lSj (sPw a') f x
    obtain ⟨⟨m₂, s₂⟩, rfl⟩ := lSj (sPw a') f y
    let sa : sPw a' := ⟨a', ⟨1, pow_one a'⟩⟩
    have hkill : ∀ m : M, sa • m = 0 := fun m => by
      let mk0 : k := m
      show ((eval0 k e1 a * mk0 : k) : M) = ((0 : k) : M)
      exact congrArg (fun z : k => (z : M)) (by rw [ha0, zero_mul])
    refine (lEM f m₁ m₂ s₁ s₂).mpr ⟨sa, ?_⟩
    rw [smul_comm sa s₁, hkill, smul_zero, smul_comm sa s₂, hkill, smul_zero]
  · obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_iff_exists (sPw a') f).mp hvw
    obtain ⟨n, hn⟩ := s.2
    let vk : k := v; let wk : k := w
    have hs' : eval0 k e1 (s : ChR k 1) * vk = eval0 k e1 (s : ChR k 1) * wk := hs
    have hsn : (s : ChR k 1) = a ^ n := hn.symm
    have hpow : eval0 k e1 (s : ChR k 1) = eval0 k e1 a ^ n := by
      rw [hsn]; exact map_pow (eval0 k e1) a n
    rw [hpow] at hs'
    have hvk : vk = wk := mul_left_cancel₀ (pow_ne_zero n hane) hs'
    exact hvk
  · obtain ⟨⟨m, s⟩, rfl⟩ := lSj (sPw a') f x
    obtain ⟨n, hn⟩ := s.2
    let mk0 : k := m
    let c : k := (eval0 k e1 a ^ n)⁻¹ * mk0
    let cM : M := c
    refine ⟨cM, ?_⟩
    symm; refine (lEI (S := sPw a') (f := f)).mpr ?_
    have hsc : s • cM = m := by
      show ((eval0 k e1 (s : ChR k 1) * c : k) : M) = m
      have hsn : (s : ChR k 1) = a ^ n := hn.symm
      rw [hsn, map_pow, mul_inv_cancel_left₀ (pow_ne_zero n hane)]
    have hfm : f (s • cM) = s • f cM := f.map_smul (s : RC1) cM
    exact (congrArg f hsc).symm.trans hfm
lemma kMod1Flq (e1 : Polynomial k ≃+* ChR k 1) (hpid1 : ∀ U : (Spec (cOf (ChR k 1))).Opens,
      ∃ a : ChR k 1, U = bOp a)
    (U V : (Spec (cOf (ChR k 1))).Opens) (hVU : V ≤ U) :
    fSj ((tilde (kMod1 k e1)).presheaf.map (hLE hVU).op).hom := by
  intro y; obtain ⟨a, rfl⟩ := hpid1 V
  by_cases ha : eval0 k e1 a = 0
  · have hsub := (kM1D k e1 a).1 ha
    exact ⟨0, hsub.elim _ y⟩
  · obtain ⟨m, hm⟩ := (kM1D k e1 a).2 ha |>.2 y
    refine ⟨(tOp (kMod1 k e1) U).hom m, ?_⟩
    have hres := congrArg (fun φ => (ModuleCat.Hom.hom φ) m) (tOR (kMod1 k e1) U (bOp a) (hLE hVU))
    exact hres.trans hm
private lemma ev_zero_of_isUnit_away {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (b x : R) [IsLocalization.Away b S] (ev : R →+* k) (hx : ev x = 0)
    (hu : IsUnit (algebraMap R S x)) : ev b = 0 := by
  obtain ⟨u', hu'⟩ := hu
  obtain ⟨c, ⟨_, m, rfl⟩, hc⟩ := IsLocalization.exists_mk'_eq (sPw b) ((u'⁻¹ : Sˣ) : S)
  have hs := hc ▸ IsLocalization.mk'_spec S c (⟨b ^ m, m, rfl⟩ : sPw b)
  have hbm : algebraMap R S (b ^ m) = algebraMap R S (x * c) := by
    rw [map_mul, ← hu', ← hs, ← mul_assoc, Units.mul_inv, one_mul]
  obtain ⟨⟨_, n, rfl⟩, hbn⟩ := (IsLocalization.eq_iff_exists (sPw b) S).mp hbm
  have h := congrArg ev (hbn : b ^ n * b ^ m = b ^ n * (x * c))
  rw [← pow_add, map_pow, map_mul, map_mul, hx, zero_mul, mul_zero] at h
  exact eq_zero_of_pow_eq_zero h
lemma opSub0 (e1 : Polynomial k ≃+* ChR k 1) (heX : e1 pX = cVar k 1)
    (h01 : iOp k = sOp k 0 ⊓ sOp k 1)
    (hinv : c0ToI k (cVar k 0) * c1ToI k (cVar k 1) = 1)
    (hpid1 : ∀ U : (Spec (cOf (ChR k 1))).Opens, ∃ a : ChR k 1, U = bOp a)
    {W : (pLn k).Opens} (hW : W ≤ sOp k 0) :
    Subsingleton ((OpS k e1).val.obj (op W)) := by
  have hevX : eval0 k e1 (cVar k 1) = 0 := by
    simp [eval0, ← heX]
  let p0 : PrimeSpectrum (ChR k 1) := ⟨RingHom.ker (eval0 k e1), RingHom.ker_isPrime (eval0 k e1)⟩
  have hp0_not : p0 ∉ (j1 k) ⁻¹ᵁ sOp k 0 := by
    intro hp0
    have hmem01 : (j1 k).base p0 ∈ iOp k := by
      rw [h01]; exact ⟨hp0, (j1R k) ▸ ⟨p0, rfl⟩⟩
    have hu : IsUnit (rRes (show iOp k ≤ sOp k 1 from h01 ▸ ilR)
        (coordRatio k)) := by
      let := grA (σ := Fin 2) (R := k)
      have hcr : rRes (show iOp k ≤ sOp k 1 from h01 ▸ ilR)
          (coordRatio k) = i2Sc k (c1ToI k (cVar k 1)) :=
        chart1ToSec_res k (h01 ▸ ilR) (cVar k 1)
      rw [hcr]; exact ⟨⟨i2Sc k (c1ToI k (cVar k 1)), i2Sc k (c0ToI k (cVar k 0)),
        by rw [← map_mul, mul_comm, hinv, map_one],
        by rw [← map_mul, hinv, map_one]⟩, rfl⟩
    let V01 : (Spec (cOf (ChR k 1))).Opens := (j1 k) ⁻¹ᵁ iOp k
    obtain ⟨b, hb⟩ := hpid1 V01
    have hp0b : b ∉ p0.asIdeal := by
      have : p0 ∈ bOp b := hb ▸ hmem01
      exact this
    let Sb := (Spec.structureSheaf (ChR k 1)).obj.obj (op (bOp b))
    let _ : Algebra (ChR k 1) Sb := StructureSheaf.openAlgebra (R := ChR k 1) (op (bOp b))
    have hloc : IsLocalization.Away b Sb := StructureSheaf.IsLocalization.to_basicOpen (ChR k 1) b
    have huV : IsUnit (algebraMap (ChR k 1) Sb (cVar k 1)) := by
      let eB := pfUI (j1 k) (j1R k) (iOp k)
      let eVb := ((Spec (cOf (ChR k 1))).presheaf.mapIso
        (eqToIso hb.symm).op).commRingCatIsoToRingEquiv
      have heq : (eVb (eB (rRes ilL (coordRatio k))) : Sb) =
          algebraMap (ChR k 1) Sb (cVar k 1) := eB_coordRatio_eq k (iOp k) b hb
      rw [← heq]
      have hru : IsUnit (rRes (ilL : sOp k 1 ⊓ iOp k ≤ sOp k 1)
          (coordRatio k)) := by
        have : rRes (ilL : sOp k 1 ⊓ iOp k ≤ sOp k 1) (coordRatio k) = rRes ilR
              (rRes (show iOp k ≤ sOp k 1 from h01 ▸ ilR)
                (coordRatio k)) := (rRc _ _ _).symm
        rw [this]; exact hu.map _
      exact (hru.map eB.toRingHom).map eVb.toRingHom
    exact hp0b (ev_zero_of_isUnit_away k (S := Sb) b (cVar k 1) (eval0 k e1) hevX huV)
  obtain ⟨a, ha⟩ := hpid1 ((j1 k) ⁻¹ᵁ W)
  have ha0 : eval0 k e1 a = 0 := by
    by_contra hne
    have hp0a : p0 ∈ bOp a := hne
    rw [← ha] at hp0a; exact hp0_not (hW hp0a)
  have hsub := (kM1D k e1 a).1 ha0
  let eW := ((tilde (kMod1 k e1)).presheaf.mapIso (eqToIso ha.symm).op |> fun e => Equiv.ofBijective
    e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom))
  exact ⟨fun x y => eW.injective (hsub.elim (eW x) (eW y))⟩
private lemma mRes_ss {X : Scheme.{u}} (M : X.Modules)
    {U V : X.Opens} (h : V ≤ U) (r : X.ringCatSheaf.obj.obj (op U)) (s : M.val.obj (op U)) :
    rRes h r • mRes M h s = mRes M h (r • s) :=
  (mRs M h r s).symm
private lemma pfCk {X Y : Scheme.{u}} (j : Y ⟶ X) (N : Y.Modules) {W : X.Opens}
    (U1 : X.Opens) (hpre : j ⁻¹ᵁ (U1 ⊓ W) = j ⁻¹ᵁ W)
    (rT : X.ringCatSheaf.obj.obj (op ⊤))
    (s1T vT : ((sPf j).obj N).val.obj (op ⊤))
    (htop : rT • s1T = vT) :
    let M := (sPf j).obj N
    mRes N hpre.ge (rRes (le_top : U1 ⊓ W ≤ ⊤) rT • mRes M (le_top : U1 ⊓ W ≤ ⊤) s1T) =
      mRes N (le_top : j ⁻¹ᵁ W ≤ j ⁻¹ᵁ ⊤) vT :=
  (congrArg (mRes N hpre.ge) ((mRes_ss _ (le_top : U1 ⊓ W ≤ ⊤) rT s1T).trans
    (congrArg (mRes ((sPf j).obj N) le_top) htop))).trans
    (mRc N hpre.ge (le_top : j ⁻¹ᵁ (U1 ⊓ W) ≤ j ⁻¹ᵁ ⊤) vT)
private def twPfI {X Y1 : Scheme.{u}} (U0 U1 U01 : X.Opens)
    (h01 : U01 = U0 ⊓ U1) (u : (X.ringCatSheaf.obj.obj (op U01))ˣ) (n : ℤ)
    (j1 : Y1 ⟶ X) [IsOpenImmersion j1] (hj1 : j1.opensRange = U1) (N : Y1.Modules)
    (hsub : ∀ W : X.Opens, W ≤ U0 → Subsingleton (((sPf j1).obj N).val.obj (op W))) :
    (twGen U0 U1 U01 h01 u n).obj ((sPf j1).obj N) ≅ (sPf j1).obj N :=
  let M := (sPf j1).obj N
  have hpre : ∀ W : X.Opens, j1 ⁻¹ᵁ (U1 ⊓ W) = j1 ⁻¹ᵁ W := fun W =>
    Opens.ext (Set.ext fun x => ⟨fun h => h.2, fun h => ⟨hj1 ▸ ⟨x, rfl⟩, h⟩⟩)
  { hom :=
      { val :=
          { app := fun U =>
              mHm (X := ((twGen U0 U1 U01 h01 u n).obj M).val.obj U) (Y := M.val.obj U)
                { toFun := fun p => mRes N (hpre U.unop).ge p.1.2
                  map_add' := fun a b => mRes_a N _ a.1.2 b.1.2
                  map_smul' := fun r p => by
                    let r1 : Y1.ringCatSheaf.obj.obj (op (j1 ⁻¹ᵁ (U1 ⊓ U.unop))) :=
                      (j1.app (U1 ⊓ U.unop)).hom (rRes ilR r)
                    let r2 : Y1.ringCatSheaf.obj.obj (op (j1 ⁻¹ᵁ U.unop)) := (j1.app U.unop).hom r
                    let p2 : N.val.obj (op (j1 ⁻¹ᵁ (U1 ⊓ U.unop))) := p.1.2
                    have hr : rRes (hpre U.unop).ge r1 = r2 := (congrArg (rRes (hpre U.unop).ge)
                        (congrArg (fun φ => (CommRingCat.Hom.hom φ) r)
                          (j1.naturality (hLE (ilR : U1 ⊓ U.unop ≤ U.unop)).op))).trans
                        ((rRc (hpre U.unop).ge _ r2).trans
                          (congrArg (fun φ => (RingCat.Hom.hom φ) r2)
                            (Y1.ringCatSheaf.obj.map_id _)))
                    exact (mRs N (hpre U.unop).ge r1 p2).trans
                      (congrArg (· • mRes N (hpre U.unop).ge p2) hr) }
            naturality := fun _ => by
              apply mEx; apply lEx; intro p
              exact (mRc N _ _ p.1.2).trans (mRc N _ _ p.1.2).symm } }
    inv :=
      { val :=
          { app := fun U =>
              mHm (X := M.val.obj U) (Y := ((twGen U0 U1 U01 h01 u n).obj M).val.obj U)
                { toFun := fun a => ⟨(0, mRes M ilR a),
                    (hsub _ (ilL.trans (h01 ▸ ilL))).elim _ _⟩
                  map_add' := fun a b => sEt (Prod.ext (add_zero 0).symm (mRes_a M _ a b))
                  map_smul' := fun r a => sEt (Prod.ext
                      (smul_zero (rRes (ilR : U0 ⊓ U.unop ≤ U.unop) r) :
                        _ = (0 : M.val.obj (op (U0 ⊓ U.unop)))).symm
                      (mRs M ilR r a)) }
            naturality := fun _ => by
              apply mEx; apply lEx; intro a
              exact sEt (Prod.ext (mRes_0 M _).symm ((mRc M _ _ a).trans (mRc M _ _ a).symm)) } }
    hom_inv_id := by
      apply sEx; apply pEx; funext U; apply mEx; apply lEx; intro p
      exact sEt (Prod.ext ((hsub _ ilL).elim _ _) ((mRc N _ _ p.1.2).trans (mRes_id N _ p.1.2)))
    inv_hom_id := by
      apply sEx; apply pEx; funext U; apply mEx; apply lEx; intro a
      exact (mRc N (hpre U.unop).ge (hpre U.unop).le a).trans (mRes_id N _ a) }
def twOpIso (e1 : Polynomial k ≃+* ChR k 1) (heX : e1 pX = cVar k 1)
    (h01 : iOp k = sOp k 0 ⊓ sOp k 1)
    (hmul : c0ToI k (cVar k 0) * c1ToI k (cVar k 1) = 1)
    (hpid1 : ∀ U : (Spec (cOf (ChR k 1))).Opens, ∃ a : ChR k 1, U = bOp a)
    (n : ℤ) :
    (p1Tw k h01 hmul n).obj (OpS k e1) ≅ OpS k e1 :=
  twPfI (sOp k 0) (sOp k 1) (iOp k) h01 (u01 k h01 hmul) n (j1 k) (j1R k) (tilde (kMod1 k e1))
    (fun _ hW => opSub0 k e1 heX h01 hmul hpid1 hW)
lemma opTopSc (e1 : Polynomial k ≃+* ChR k 1) (heC : ∀ c : k, e1 (pC c) = cSc k 1 c)
    (c : k) (v : kMod1 k e1) :
    let fv : (OpS k e1).val.obj (op ⊤) := (tOp (kMod1 k e1) ((j1 k) ⁻¹ᵁ ⊤)).hom v
    bScR k (op ⊤) c • fv =
    (tOp (kMod1 k e1) ((j1 k) ⁻¹ᵁ ⊤)).hom (let vk : k := v; ((c * vk : k) : kMod1 k e1)) := by
  have hevC : eval0 k e1 (cSc k 1 c) = c := by
    simp [eval0, ← heC c]
  have hsc : ((j1 k).app ⊤).hom (bScR k (op ⊤) c) =
      (Spec (cOf (ChR k 1))).presheaf.map (hLE le_top).op
        ((Scheme.ΓSpecIso (cOf (ChR k 1))).inv.hom (cSc k 1 c)) := by
    let := grA (σ := Fin 2) (R := k)
    let c0 : P1G k 0 := ⟨mvC c, mvHC (Fin 2) c⟩
    have haway := Proj.awayι_toSpecZero (P1G k) (mvX (1 : Fin 2)) (mvHX k (1 : Fin 2)) (by omega)
    have happ := congrArg (fun φ => (Scheme.Hom.appTop φ).hom
      ((Scheme.ΓSpecIso (cOf (P1G k 0))).inv.hom c0)) haway
    have hrhs : ((Spec.map (CommRingCat.ofHom (fZR (P1G k) (sPw (mvX (1 : Fin 2)))))).appTop).hom
        ((Scheme.ΓSpecIso (cOf (P1G k 0))).inv.hom c0) =
        (Scheme.ΓSpecIso (cOf (ChR k 1))).inv.hom (cSc k 1 c) := by
      have hspec := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (fZR (P1G k)
          (sPw (mvX (1 : Fin 2)))))
      exact (congrArg (fun φ => (CommRingCat.Hom.hom φ) c0) hspec).symm
    have hres : ((j1 k).app ⊤).hom (bScR k (op ⊤) c) =
        (Spec (cOf (ChR k 1))).presheaf.map (hLE le_top).op
          (((j1 k ≫ Proj.toSpecZero (P1G k)).appTop).hom
            ((Scheme.ΓSpecIso (cOf (P1G k 0))).inv.hom c0)) := by
      have hn := congrArg (fun φ => (CommRingCat.Hom.hom φ) (((Proj.toSpecZero (P1G k)).appTop).hom
            ((Scheme.ΓSpecIso (cOf (P1G k 0))).inv.hom c0)))
        ((j1 k).naturality (hLE (le_top : (⊤ : (pLn k).Opens) ≤ ⊤)).op)
      exact hn.symm
    exact hres.trans (congrArg _ (happ.trans hrhs))
  have hsm := (tOp (kMod1 k e1) ((j1 k) ⁻¹ᵁ ⊤)).hom.map_smul (cSc k 1 c : cOf (ChR k 1)) v
  have hcv : (cSc k 1 c : cOf (ChR k 1)) • v =
      (let vk : k := v; ((c * vk : k) : kMod1 k e1)) := by
    let vk : k := v
    show ((eval0 k e1 (cSc k 1 c) * vk : k) : kMod1 k e1) = ((c * vk : k) : kMod1 k e1)
    rw [hevC]
  let M1 := tilde (kMod1 k e1)
  let rL : (Spec (cOf (ChR k 1))).ringCatSheaf.obj.obj (op ((j1 k) ⁻¹ᵁ ⊤)) :=
    ((j1 k).app ⊤).hom (bScR k (op ⊤) c)
  let rR : (Spec (cOf (ChR k 1))).ringCatSheaf.obj.obj (op ((j1 k) ⁻¹ᵁ ⊤)) :=
    (Spec (cOf (ChR k 1))).presheaf.map (hLE le_top).op
      ((Scheme.ΓSpecIso (cOf (ChR k 1))).inv.hom (cSc k 1 c))
  have hLR : rL = rR := hsc
  let fv : M1.val.obj (op ((j1 k) ⁻¹ᵁ ⊤)) := (tOp (kMod1 k e1) ((j1 k) ⁻¹ᵁ ⊤)).hom v
  exact (congrArg (fun r : (Spec (cOf (ChR k 1))).ringCatSheaf.obj.obj
      (op ((j1 k) ⁻¹ᵁ ⊤)) => r • fv) hLR).trans
    (hsm.symm.trans (congrArg _ hcv))
lemma opTopBij (e1 : Polynomial k ≃+* ChR k 1) : fBj
      (tOp (kMod1 k e1) ((j1 k) ⁻¹ᵁ ⊤)).hom := by
  have heq : (j1 k) ⁻¹ᵁ ⊤ = bOp (1 : ChR k 1) := PrimeSpectrum.basicOpen_one.symm
  have h1 : eval0 k e1 1 ≠ 0 := by rw [map_one]; exact one_ne_zero
  have hbij := (kM1D k e1 1).2 h1
  let eIso := ((tilde (kMod1 k e1)).presheaf.mapIso (eqToIso heq.symm).op
    |> fun e => Equiv.ofBijective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom))
  have hcomp : ∀ v : kMod1 k e1, eIso ((tOp (kMod1 k e1) ((j1 k) ⁻¹ᵁ ⊤)).hom v) =
        (tOp (kMod1 k e1) (bOp 1)).hom v :=
    fun v => congrArg (fun φ => (ModuleCat.Hom.hom φ) v) (tOR (kMod1 k e1) ((j1 k) ⁻¹ᵁ ⊤) (bOp 1)
        (hLE heq.ge))
  exact ⟨fun a b hab => hbij.1 ((hcomp a).symm.trans ((congrArg eIso hab).trans (hcomp b))),
    fun y => let ⟨v, hv⟩ := hbij.2 (eIso y); ⟨v, eIso.injective ((hcomp v).trans hv)⟩⟩
private abbrev xUnit (X : Scheme.{u}) : X.Modules := sUn X.ringCatSheaf
private def unitHomOfSec {X : Scheme.{u}} {M : X.Modules}
    (s1 : M.val.obj (op ⊤)) : xUnit X ⟶ M where
  val :=
    { app := fun U => mHm (X := (sUn X.ringCatSheaf).val.obj U)
        (Y := M.val.obj U)
        { toFun := fun (r : X.ringCatSheaf.obj.obj U) => r • mRes M (le_top : U.unop ≤ ⊤) s1
          map_add' := fun (a : X.ringCatSheaf.obj.obj U) b => add_smul a b _
          map_smul' := fun (a : X.ringCatSheaf.obj.obj U) (b : X.ringCatSheaf.obj.obj U) =>
            mul_smul a b _ }
      naturality := fun {U₁ _} i => mEx (lEx
        fun (r : X.ringCatSheaf.obj.obj U₁) => ((mRs M (leOfHom i.unop) r _).trans
          (congrArg (rRes (leOfHom i.unop) r • ·) (mRc M (leOfHom i.unop) le_top s1))).symm) }
private lemma unitHomOfSec_span {X : Scheme.{u}} {M : X.Modules} {K : Type u}
    (sc : ∀ U : X.Opensᵒᵖ, K → X.ringCatSheaf.obj.obj U)
    (hsc : ∀ (U : X.Opensᵒᵖ) (c : K), rRes (le_top : U.unop ≤ ⊤) (sc (op ⊤) c) = sc U c)
    (s1 : M.val.obj (op ⊤)) (hs1 : s1 ≠ 0)
    (htop : ∀ y : M.val.obj (op ⊤), ∃ c : K, y = sc (op ⊤) c • s1) :
    unitHomOfSec s1 ≠ 0 ∧ ∀ g : xUnit X ⟶ M, ∃ c : K, ∀ (U : X.Opensᵒᵖ) (r : (xUnit X).val.obj U),
          (g.val.app U).hom r = sc U c • ((unitHomOfSec s1).val.app U).hom r := by
  refine ⟨fun h0 => hs1 (((mRes_id M ⊤ s1).symm.trans
    (one_smul (X.ringCatSheaf.obj.obj (op ⊤)) _).symm).trans
    (congrArg (fun φ : xUnit X ⟶ M =>
      (φ.val.app (op ⊤)).hom (1 : X.ringCatSheaf.obj.obj (op ⊤))) h0)), fun g => ?_⟩
  let one0 : (sUn X.ringCatSheaf).val.obj (op ⊤) := (1 : X.ringCatSheaf.obj.obj (op ⊤))
  obtain ⟨c, hc⟩ := htop ((g.val.app (op ⊤)).hom one0)
  refine ⟨c, fun U r => ?_⟩
  let oneU : (sUn X.ringCatSheaf).val.obj U := (1 : X.ringCatSheaf.obj.obj U)
  have hU1 : (g.val.app U).hom oneU = sc U c • mRes M le_top s1 :=
    (congrArg (g.val.app U).hom (map_one (rRes (le_top : U.unop ≤ ⊤))).symm).trans
      ((mHR g (le_top : U.unop ≤ ⊤) one0).trans ((congrArg (mRes M le_top) hc).trans
          ((mRs M le_top _ _).trans (congrArg (· • _) (hsc U c)))))
  let r' : X.ringCatSheaf.obj.obj U := r
  exact ((congrArg (g.val.app U).hom
    (mul_one r' : r' * (1 : X.ringCatSheaf.obj.obj U) = r').symm).trans
    ((g.val.app U).hom.map_smul r' oneU)).trans
    ((congrArg (r' • ·) hU1).trans (mSmC M r' (sc U c) (mRes M le_top s1)))
lemma homO0Op1 (e1 : Polynomial k ≃+* ChR k 1) (heC : ∀ c : k, e1 (pC c) = cSc k 1 c) :
    ∃ g₀ : O0 k ⟶ OpS k e1, g₀ ≠ 0 ∧ ∀ g : O0 k ⟶ OpS k e1, ∃ c : k,
        ∀ (U : ((pLn k).Opens)ᵒᵖ) (r : (O0 k).val.obj U),
          (g.val.app U).hom r = bScR k U c • (g₀.val.app U).hom r := by
  have hbij := opTopBij k e1
  let s1 : (OpS k e1).val.obj (op ⊤) :=
    (tOp (kMod1 k e1) ((j1 k) ⁻¹ᵁ ⊤)).hom ((1 : k) : kMod1 k e1)
  have hs1 : s1 ≠ 0 := fun h => one_ne_zero (α := k) (hbij.1 (h.trans (map_zero _).symm))
  exact ⟨unitHomOfSec s1, unitHomOfSec_span (bScR k)
    (fun U c => by
      let := grA (σ := Fin 2) (R := k)
      change ((pLn k).presheaf.map _ ((pLn k).presheaf.map _ _)) = _
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl) s1 hs1
    (fun y => let ⟨c, hc⟩ := hbij.2 y; let ck : k := c
      have h1 : (bScR k (op ⊤) ck • s1 : (OpS k e1).val.obj (op ⊤)) =
          (tOp (kMod1 k e1) ((j1 k) ⁻¹ᵁ ⊤)).hom c :=
        (opTopSc k e1 heC ck ((1 : k) : kMod1 k e1)).trans
          (congrArg (tOp (kMod1 k e1) ((j1 k) ⁻¹ᵁ ⊤)).hom
            (congrArg (fun z : k => (z : kMod1 k e1)) (mul_one ck)))
      ⟨ck, hc.symm.trans h1.symm⟩)⟩
private lemma end_scalar_of_gen {X : Scheme.{u}} {M : X.Modules} {K : Type u} [CommMonoid K]
    (sc : ∀ U : X.Opensᵒᵖ, K → X.ringCatSheaf.obj.obj U)
    (hsc : ∀ (U : X.Opensᵒᵖ) (c : K), rRes (le_top : U.unop ≤ ⊤) (sc (op ⊤) c) = sc U c)
    (fTop : K → M.val.obj (op ⊤))
    (hsm : ∀ c v : K, sc (op ⊤) c • fTop v = fTop (c * v))
    (hsurjT : fSj fTop)
    (hloc : ∀ (U : X.Opens) (m : M.val.obj (op U)),
      Subsingleton (M.val.obj (op U)) ∨ ∃ v : K, mRes M (le_top : U ≤ ⊤) (fTop v) = m)
    (g : M ⟶ M) : ∃ c : K, ∀ (U : X.Opensᵒᵖ) (m : M.val.obj U),
      (g.val.app U).hom m = sc U c • m := by
  obtain ⟨c, hc⟩ := hsurjT ((g.val.app (op ⊤)).hom (fTop 1))
  refine ⟨c, fun U m => (hloc U.unop m).elim (fun hs => hs.elim _ _) fun ⟨v, hv⟩ => ?_⟩
  have htop : (g.val.app (op ⊤)).hom (fTop v) = sc (op ⊤) c • fTop v :=
    ((congrArg (g.val.app (op ⊤)).hom ((congrArg fTop (mul_one v).symm).trans (hsm v 1).symm)).trans
      ((map_smul (g.val.app (op ⊤)).hom (sc (op ⊤) v) _).trans
        (congrArg (sc (op ⊤) v • ·) hc.symm))).trans
      ((hsm v c).trans ((congrArg fTop (mul_comm v c)).trans (hsm c v).symm))
  exact (congrArg (g.val.app U).hom hv.symm).trans ((mHR g (le_top : U.unop ≤ ⊤) (fTop v)).trans
      ((congrArg (mRes M le_top) htop).trans
        ((mRs M le_top _ _).trans (congrArg₂ (· • ·) (hsc U c) hv))))
private lemma hom_unit_zero_of_tors {X : Scheme.{u}} {U0 U1 : X.Opens} (hcov : U0 ⊔ U1 = ⊤)
    {M : X.Modules} (cr : X.ringCatSheaf.obj.obj (op U1))
    (hsub0 : ∀ W : X.Opens, W ≤ U0 → Subsingleton (M.val.obj (op W)))
    (hinj : ∀ (W : X.Opens) (hW : W ≤ U1) (a : X.ringCatSheaf.obj.obj (op W)),
      rRes hW cr * a = 0 → a = 0)
    (hkill : ∀ (W : X.Opens) (hW : W ≤ U1) (m : M.val.obj (op W)), rRes hW cr • m = 0)
    (g : M ⟶ xUnit X) : g = 0 := by
  apply sEx; ext U m : 3; change (g.val.app U).hom m = 0
  refine mEq2 (xUnit X) hcov ?_ ?_
  · exact ((mHR g ilR m).symm.trans
      ((congrArg (g.val.app _).hom ((hsub0 _ ilL).elim _ 0)).trans (map_zero _))).trans
      (map_zero _).symm
  · exact ((mHR g ilR m).symm.trans (hinj (U1 ⊓ U.unop) ilL _
      (((g.val.app _).hom.map_smul (rRes ilL cr) _).symm.trans
        ((congrArg (g.val.app _).hom (hkill _ ilL _)).trans (map_zero _))))).trans
      (map_zero _).symm
private lemma j1_app_coordRatio {W : (pLn k).Opens} (hW : W ≤ sOp k 1) :
    ((j1 k).app W).hom (rRes hW (coordRatio k)) =
      (Spec (cOf (ChR k 1))).presheaf.map (hLE le_top).op
        ((Scheme.ΓSpecIso (cOf (ChR k 1))).inv.hom (cVar k 1)) := by
  let := grA (σ := Fin 2) (R := k)
  let RC1 := cOf (ChR k 1)
  have hn : (((j1 k).app W).hom (rRes hW (coordRatio k)) :
        (Spec RC1).ringCatSheaf.obj.obj (op ((j1 k) ⁻¹ᵁ W))) =
      rRes (X := Spec RC1) (fun _ hx => hW hx) (((j1 k).app (sOp k 1)).hom (coordRatio k)) :=
    congrArg (fun φ => (CommRingCat.Hom.hom φ) (coordRatio k)) ((j1 k).naturality (hLE hW).op)
  have hj : (((j1 k).app (sOp k 1)).hom (coordRatio k) :
        (Spec RC1).ringCatSheaf.obj.obj (op ((j1 k) ⁻¹ᵁ sOp k 1))) =
      (Spec RC1).presheaf.map (hLE le_top).op ((Scheme.ΓSpecIso RC1).inv.hom (cVar k 1)) :=
    congrArg (fun φ => (CommRingCat.Hom.hom φ) (cVar k 1))
      (awayApp k (mvHX k (1 : Fin 2)) (by omega))
  refine hn.trans ((congrArg _ hj).trans ?_)
  change ((Spec RC1).presheaf.map _ ((Spec RC1).presheaf.map _ _)) = _
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl
private lemma kMod1_res_top_or_sub (e1 : Polynomial k ≃+* ChR k 1)
    (hpid1 : ∀ U : (Spec (cOf (ChR k 1))).Opens, ∃ a : ChR k 1, U = bOp a)
    (V : (Spec (cOf (ChR k 1))).Opens)
    (m : (tilde (kMod1 k e1)).val.obj (op V)) :
    Subsingleton ((tilde (kMod1 k e1)).val.obj (op V)) ∨
      ∃ v : kMod1 k e1, (tOp (kMod1 k e1) V).hom v = m := by
  obtain ⟨a, ha⟩ := hpid1 V
  let eV := ((tilde (kMod1 k e1)).presheaf.mapIso (eqToIso ha.symm).op |> fun e =>
    Equiv.ofBijective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom))
  by_cases ha0 : eval0 k e1 a = 0
  · exact Or.inl ⟨fun x y => eV.injective (((kM1D k e1 a).1 ha0).elim _ _)⟩
  · obtain ⟨v, hv⟩ := ((kM1D k e1 a).2 ha0).2 (eV m)
    exact Or.inr ⟨v, eV.injective ((congrArg (fun φ => (ModuleCat.Hom.hom φ) v)
      (tOR (kMod1 k e1) V (bOp a) (hLE ha.ge))).trans hv)⟩
lemma endOpSc (e1 : Polynomial k ≃+* ChR k 1) (heC : ∀ c : k, e1 (pC c) = cSc k 1 c)
    (hpid1 : ∀ U : (Spec (cOf (ChR k 1))).Opens, ∃ a : ChR k 1, U = bOp a)
    (g : OpS k e1 ⟶ OpS k e1) :
    ∃ c : k, ∀ (U : ((pLn k).Opens)ᵒᵖ) (m : (OpS k e1).val.obj U),
      (g.val.app U).hom m = bScR k U c • m :=
  end_scalar_of_gen (M := OpS k e1) (bScR k)
    (fun _ _ => by
      let := grA (σ := Fin 2) (R := k)
      change ((pLn k).presheaf.map _ ((pLn k).presheaf.map _ _)) = _
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl)
    (fun c : k => (tOp (kMod1 k e1) ((j1 k) ⁻¹ᵁ ⊤)).hom (c : kMod1 k e1))
    (fun c v => opTopSc k e1 heC c (v : kMod1 k e1))
    (opTopBij k e1).2
    (fun U m => (kMod1_res_top_or_sub k e1 hpid1 ((j1 k) ⁻¹ᵁ U) m).imp id fun ⟨v, hv⟩ =>
      ⟨v, (congrArg (fun φ => (ModuleCat.Hom.hom φ) v)
        (tOR (kMod1 k e1) ((j1 k) ⁻¹ᵁ ⊤) ((j1 k) ⁻¹ᵁ U) (hLE le_top))).trans hv⟩) g
lemma homOpO0 (e1 : Polynomial k ≃+* ChR k 1) (heX : e1 pX = cVar k 1)
    (hcov : sOp k 0 ⊔ sOp k 1 = ⊤)
    (h01 : iOp k = sOp k 0 ⊓ sOp k 1)
    (hmul : c0ToI k (cVar k 0) * c1ToI k (cVar k 1) = 1)
    (hdom1 : IsDomain (ChR k 1))
    (hvar1 : cVar k 1 ≠ 0)
    (hpid1 : ∀ U : (Spec (cOf (ChR k 1))).Opens, ∃ a : ChR k 1, U = bOp a)
    (g : OpS k e1 ⟶ O0 k) : g = 0 :=
  hom_unit_zero_of_tors hcov (coordRatio k) (fun _ hW => opSub0 k e1 heX h01 hmul hpid1 hW)
    (fun _ hW _ ha => cRatInj k hdom1 hvar1 hpid1 hW ha)
    (fun W hW m1 => (kMod1_res_top_or_sub k e1 hpid1 ((j1 k) ⁻¹ᵁ W) m1).elim
      (fun hs => hs.elim _ _) fun ⟨v, hv⟩ => by
        let RC1 := cOf (ChR k 1)
        let M := tilde (kMod1 k e1)
        have hxv : (cVar k 1 : RC1) • v = 0 := congrArg (fun z : k => (z : kMod1 k e1))
          (by have : eval0 k e1 (cVar k 1) = 0 := by simp [eval0, ← heX]
              let vk : k := v; change eval0 k e1 (cVar k 1) * vk = 0; rw [this, zero_mul])
        exact (congrArg₂ (fun (r : (Spec RC1).ringCatSheaf.obj.obj (op ((j1 k) ⁻¹ᵁ W)))
            (z : M.val.obj (op ((j1 k) ⁻¹ᵁ W))) => r • z) (j1_app_coordRatio k hW) hv.symm).trans
          (((tOp (kMod1 k e1) ((j1 k) ⁻¹ᵁ W)).hom.map_smul
            (cVar k 1 : RC1) v).symm.trans ((congrArg _ hxv).trans (map_zero _)))) g
private def twEP {X Y : Scheme.{u}} {U0 U1 U01 : X.Opens}
    (h01 : U01 = U0 ⊓ U1) (u : (X.ringCatSheaf.obj.obj (op U01))ˣ)
    (j : Y ⟶ X) [IsOpenImmersion j] (hj : j.opensRange = U1) (M : Y.Modules)
    (s1 : ((sPf j).obj M).val.obj (op ⊤)) :
    (twGen U0 U1 U01 h01 u 1).obj (sUn X.ringCatSheaf) ⟶ (sPf j).obj M :=
  let P := (sPf j).obj M
  have hpre : ∀ W : X.Opens, j ⁻¹ᵁ (U1 ⊓ W) = j ⁻¹ᵁ W := fun W =>
    Opens.ext (Set.ext fun x => ⟨fun h => h.2, fun h => ⟨hj ▸ ⟨x, rfl⟩, h⟩⟩)
  { val :=
      { app := fun U =>
          mHm (X := ((twGen U0 U1 U01 h01 u 1).obj (sUn X.ringCatSheaf)).val.obj U)
            (Y := P.val.obj U)
            { toFun := fun p =>
                let p1 : X.ringCatSheaf.obj.obj (op (U1 ⊓ U.unop)) := p.1.2
                mRes M (hpre U.unop).ge (p1 • mRes P (le_top : U1 ⊓ U.unop ≤ ⊤) s1)
              map_add' := fun a b => by
                let a1 : X.ringCatSheaf.obj.obj (op (U1 ⊓ U.unop)) := a.1.2
                let b1 : X.ringCatSheaf.obj.obj (op (U1 ⊓ U.unop)) := b.1.2
                exact (congrArg (mRes M (hpre U.unop).ge)
                  (add_smul a1 b1 (mRes P le_top s1))).trans (mRes_a M (hpre U.unop).ge _ _)
              map_smul' := fun r p => by
                let p1 : X.ringCatSheaf.obj.obj (op (U1 ⊓ U.unop)) := p.1.2
                let r1 : X.ringCatSheaf.obj.obj (op (U1 ⊓ U.unop)) := rRes ilR r
                let sW : P.val.obj (op (U1 ⊓ U.unop)) := mRes P le_top s1
                have h1 : mRes M (hpre U.unop).ge ((r1 * p1) • sW) =
                    rRes (hpre U.unop).ge ((j.app (U1 ⊓ U.unop)).hom r1) •
                      mRes M (hpre U.unop).ge (p1 • sW) :=
                  (congrArg (mRes M (hpre U.unop).ge) (mul_smul r1 p1 sW)).trans
                    (mRs M (hpre U.unop).ge _ _)
                let r2 : Y.ringCatSheaf.obj.obj (op (j ⁻¹ᵁ U.unop)) := (j.app U.unop).hom r
                have hnat : (j.app (U1 ⊓ U.unop)).hom r1 =
                    rRes (X := Y) (fun _ hx => (ilR : U1 ⊓ U.unop ≤ U.unop) hx) r2 :=
                  congrArg (fun φ => (CommRingCat.Hom.hom φ) r)
                    (j.naturality (hLE (ilR : U1 ⊓ U.unop ≤ U.unop)).op)
                have hr : rRes (hpre U.unop).ge ((j.app (U1 ⊓ U.unop)).hom r1) = r2 :=
                  (congrArg (rRes (hpre U.unop).ge) hnat).trans ((rRc (hpre U.unop).ge _ r2).trans
                      (congrArg (fun φ => (RingCat.Hom.hom φ) r2) (Y.ringCatSheaf.obj.map_id _)))
                exact h1.trans (congrArg (· • mRes M (hpre U.unop).ge (p1 • sW)) hr) }
        naturality := fun {U₁ U₂} i => by
          apply mEx; apply lEx; intro p
          let p1 : X.ringCatSheaf.obj.obj (op (U1 ⊓ U₁.unop)) := p.1.2
          let sW1 : P.val.obj (op (U1 ⊓ U₁.unop)) := mRes P le_top s1
          have h1 : mRes P (iiL U1 (leOfHom i.unop)) (p1 • sW1) =
              rRes (iiL U1 (leOfHom i.unop)) p1 • mRes P (le_top : U1 ⊓ U₂.unop ≤ ⊤) s1 :=
            (mRs P _ p1 sW1).trans (congrArg _ (mRc P _ le_top s1))
          exact (congrArg (mRes M (hpre U₂.unop).ge) h1.symm).trans
            ((mRc M _ _ _).trans (mRc M _ _ _).symm) } }
private lemma tw1T {X : Scheme.{u}} {U0 U1 U01 : X.Opens}
    (h01 : U01 = U0 ⊓ U1) (u : (X.ringCatSheaf.obj.obj (op U01))ˣ)
    {W : X.Opens} (hW : W ≤ U1) (r0 : X.ringCatSheaf.obj.obj (op ⊤)) :
    rRes (ilL : U01 ⊓ W ≤ U01) ((u ^ (1 : ℤ) : _) : X.ringCatSheaf.obj.obj (op U01)) *
      rRes (lIL U0 U1 U01 h01 W) (rRes (fun _ hy => h01.symm ▸ ⟨hy.1, hW hy.2⟩ : U0 ⊓ W ≤ U01)
          ((u ^ (-1 : ℤ) : _) : X.ringCatSheaf.obj.obj (op U01)) *
          rRes (le_top : U0 ⊓ W ≤ ⊤) r0) =
      rRes (lIR U0 U1 U01 h01 W) (rRes (le_top : U1 ⊓ W ≤ ⊤) r0) := by
  have hm : ((u ^ (1 : ℤ) : _) : X.ringCatSheaf.obj.obj (op U01)) *
      ((u ^ (-1 : ℤ) : _) : X.ringCatSheaf.obj.obj (op U01)) = 1 := by
    rw [zpow_one, zpow_neg_one]; exact u.mul_inv
  rw [map_mul, rRc, rRc, rRc, ← mul_assoc, ← map_mul, hm, map_one, one_mul]
private lemma x0_ker_glue {X : Scheme.{u}} {U0 U1 U01 U : X.Opens}
    (hcov : U0 ⊔ U1 = ⊤) (h01 : U01 = U0 ⊓ U1) (u : (X.ringCatSheaf.obj.obj (op U01))ˣ)
    (cr : X.ringCatSheaf.obj.obj (op U1))
    (hcr : (u : X.ringCatSheaf.obj.obj (op U01)) = rRes (h01 ▸ ilR) cr)
    (hinj : ∀ a : X.ringCatSheaf.obj.obj (op (U01 ⊓ U)),
      rRes (ilL.trans (h01 ▸ ilR) : U01 ⊓ U ≤ U1) cr * a = 0 → a = 0)
    (p : ((twGen U0 U1 U01 h01 u 1).obj (sUn X.ringCatSheaf)).val.obj (op U))
    (b1 : X.ringCatSheaf.obj.obj (op (U1 ⊓ U)))
    (hb1 : rRes (ilL : U1 ⊓ U ≤ U1) cr * b1 = p.1.2) :
    ∃ r, ((u2T1 h01 u cr hcr).val.app (op U)).hom r = p := by
  have hp2 : rRes (ilL : U01 ⊓ U ≤ U01) ((u ^ (1 : ℤ) : _) : X.ringCatSheaf.obj.obj (op U01)) *
      rRes (lIL U0 U1 U01 h01 U) p.1.1 =
      rRes (lIR U0 U1 U01 h01 U) p.1.2 := p.2
  have hu1 : rRes (ilL : U01 ⊓ U ≤ U01) ((u ^ (1 : ℤ) : _) : X.ringCatSheaf.obj.obj (op U01)) =
      rRes (ilL.trans (h01 ▸ ilR)) cr :=
    (congrArg (rRes ilL) ((congrArg Units.val (zpow_one u)).trans hcr)).trans
      (rRc _ (h01 ▸ ilR) cr)
  have hrhs : rRes (lIR U0 U1 U01 h01 U) p.1.2 = rRes (ilL.trans (h01 ▸ ilR)) cr *
        rRes (lIR U0 U1 U01 h01 U) b1 :=
    (congrArg (rRes _) hb1.symm).trans
      ((map_mul (rRes _) _ b1).trans (congrArg (· * _) (rRc _ ilL cr)))
  have hcompat : rRes (lIL U0 U1 U01 h01 U) p.1.1 = rRes (lIR U0 U1 U01 h01 U) b1 :=
    sub_eq_zero.mp (hinj _ ((mul_sub _ _ _).trans
      (sub_eq_zero.mpr ((congrArg (· * _) hu1.symm).trans (hp2.trans hrhs)))))
  obtain ⟨r, hr0, hr1⟩ := mod_glue_two_cover (sUn X.ringCatSheaf) hcov h01 p.1.1 b1 hcompat
  exact ⟨r, sEt (Prod.ext hr0 ((congrArg (rRes (ilL : U1 ⊓ U ≤ U1) cr * ·) hr1).trans hb1))⟩
def x0Ck (e1 : Polynomial k ≃+* ChR k 1) (h01 : iOp k = sOp k 0 ⊓ sOp k 1)
    (hmul : c0ToI k (cVar k 0) * c1ToI k (cVar k 1) = 1) :
    OSh k h01 hmul 1 ⟶ OpS k e1 :=
  twEP h01 (u01 k h01 hmul) (j1 k) (j1R k) (tilde (kMod1 k e1))
    ((tOp (kMod1 k e1) ((j1 k) ⁻¹ᵁ ⊤)).hom ((1 : k) : kMod1 k e1))
private lemma pf_app_res_eq {X Y : Scheme.{u}} {U1 U : X.Opens} {V : Y.Opens}
    (j : Y ⟶ X) [IsOpenImmersion j] (hj : j.opensRange = U1)
    (hpre : j ⁻¹ᵁ (U1 ⊓ U) = j ⁻¹ᵁ U) (ha : j ⁻¹ᵁ U = V)
    (p1 : X.ringCatSheaf.obj.obj (op (U1 ⊓ U))) :
    rRes (X := Y) (hpre.trans ha).ge ((j.app (U1 ⊓ U)).hom p1) =
      ((Y.presheaf.mapIso (eqToIso ha.symm).op).commRingCatIsoToRingEquiv (pfUI j hj U p1)) := by
  let eB := pfUI j hj U
  have heqW : (j.app (U1 ⊓ U)).hom p1 =
      rRes (X := Y) (fun _ hy => (ilR : U1 ⊓ U ≤ U) hy) (eB p1) :=
    (pfUa j hj (U1 ⊓ U) p1).symm.trans (pfUr j hj (ilR : U1 ⊓ U ≤ U) p1).symm
  exact (congrArg (rRes (X := Y) (hpre.trans ha).ge) heqW).trans
    ((rRc (X := Y) (hpre.trans ha).ge _ (eB p1)).trans
      (congrArg (fun φ => (CommRingCat.Hom.hom φ) (eB p1))
        (congrArg (fun i => Y.presheaf.map i) (Subsingleton.elim _ _))))
private lemma spec_div_of_kill {R : Type u} [CommRing R] (M : ModuleCat.{u} (cOf R))
    (ev : R →+* k) (x : R) (hdvd : ∀ r : R, ev r = 0 → ∃ q : R, r = x * q)
    (v1 : M) (sm : k → M) (hact : ∀ r : R, (r : cOf R) • v1 = sm (ev r))
    (a : R) (hinj : ev a ≠ 0 → ∀ c : k, (tOp M (bOp a)).hom (sm c) = 0 → c = 0)
    (rP : (Spec (cOf R)).ringCatSheaf.obj.obj (op (bOp a)))
    (hkill : ev a ≠ 0 → (let N : (Spec (cOf R)).Modules := tilde M
       let s0 : N.val.obj (op (bOp a)) := (tOp M (bOp a)).hom v1
       rP • s0 = 0)) :
    let Sa := (Spec.structureSheaf R).obj.obj (op (bOp a))
    ∃ z : Sa, @algebraMap R Sa _ _
      (StructureSheaf.openAlgebra (R := R) (op (bOp a))) x * z = (rP : Sa) := by
  let RC := cOf R
  let Sa := (Spec.structureSheaf R).obj.obj (op (bOp a))
  let _ : Algebra R Sa := StructureSheaf.openAlgebra (R := R) (op (bOp a))
  have _ : IsLocalization.Away a Sa := StructureSheaf.IsLocalization.to_basicOpen R a
  let ySa : Sa := rP
  obtain ⟨num, s, hns⟩ := IsLocalization.exists_mk'_eq (sPw a) ySa
  by_cases ha0 : ev a = 0
  · obtain ⟨q, ha_eq⟩ := hdvd a ha0
    let sa : sPw a := ⟨a, ⟨1, pow_one a⟩⟩
    refine ⟨IsLocalization.mk' Sa q sa * ySa, ?_⟩
    change algebraMap R Sa x * (IsLocalization.mk' Sa q sa * ySa) = ySa
    rw [← mul_assoc, IsLocalization.mul_mk'_eq_mk'_of_mul, ← ha_eq,
      IsLocalization.mk'_self Sa (Submonoid.mem_powers a), one_mul]
  · let rA0 : (Spec RC).ringCatSheaf.obj.obj (op (bOp a)) :=
      (Spec RC).presheaf.map (hLE le_top).op ((Scheme.ΓSpecIso RC).inv.hom num)
    let rS : (Spec RC).ringCatSheaf.obj.obj (op (bOp a)) :=
      (Spec RC).presheaf.map (hLE le_top).op ((Scheme.ΓSpecIso RC).inv.hom (s : R))
    have hsp' : rS * rP = rA0 := by
      let rSa : Sa := rS; let nSa : Sa := rA0
      have h1 : rSa = algebraMap R Sa (s : R) := sEt (funext fun _ => rfl)
      have h2 : nSa = algebraMap R Sa num := sEt (funext fun _ => rfl)
      show rSa * ySa = nSa
      rw [mul_comm, h1, h2, ← hns]; exact IsLocalization.mk'_spec Sa num s
    let toA := (tOp M (bOp a)).hom
    let N : (Spec RC).Modules := tilde M
    let sA : N.val.obj (op (bOp a)) := toA v1
    have hsm0 : rA0 • sA = 0 := by rw [← hsp', mul_smul, hkill ha0, smul_zero]
    have hto0 : toA (sm (ev num)) = 0 :=
      (congrArg toA (hact num).symm).trans ((toA.map_smul (num : RC) v1).trans hsm0)
    obtain ⟨q, hq⟩ := hdvd num (hinj ha0 (ev num) hto0)
    refine ⟨IsLocalization.mk' Sa q s, ?_⟩
    change algebraMap R Sa x * IsLocalization.mk' Sa q s = ySa
    rw [IsLocalization.mul_mk'_eq_mk'_of_mul, ← hq, hns]
lemma x0_ses (e1 : Polynomial k ≃+* ChR k 1) (heX : e1 pX = cVar k 1)
    (heC : ∀ c : k, e1 (pC c) = cSc k 1 c)
    (hcov : sOp k 0 ⊔ sOp k 1 = ⊤)
    (h01 : iOp k = sOp k 0 ⊓ sOp k 1)
    (hmul : c0ToI k (cVar k 0) * c1ToI k (cVar k 1) = 1)
    (hdom1 : IsDomain (ChR k 1)) (hvar1 : cVar k 1 ≠ 0)
    (hpid1 : ∀ U : (Spec (cOf (ChR k 1))).Opens, ∃ a : ChR k 1, U = bOp a)
    (hses : ∀ {A B C : (pLn k).Modules} (f : A ⟶ B) (g : B ⟶ C),
      (∀ U : (pLn k).Opens, fIn (f.val.app (op U)).hom) →
      ∀ (hfg : f ≫ g = 0),
      (∀ (U : (pLn k).Opens) (b : B.val.obj (op U)), (g.val.app (op U)).hom b = 0 →
        ∃ a : A.val.obj (op U), (f.val.app (op U)).hom a = b) →
      (∀ (U : (pLn k).Opens) (x : pLn k), x ∈ U → ∀ c : C.val.obj (op U),
        ∃ (W : (pLn k).Opens) (hW : W ≤ U), x ∈ W ∧ ∃ b : B.val.obj (op W),
            (g.val.app (op W)).hom b = (C.val.map (hLE hW).op).hom c) →
      SEx (sMk f g hfg)) :
    ∃ hfg : x0Hom k h01 hmul ≫ x0Ck k e1 h01 hmul = 0,
      SEx (sMk (x0Hom k h01 hmul) (x0Ck k e1 h01 hmul) hfg) := by
  let f := x0Hom k h01 hmul
  let g := x0Ck k e1 h01 hmul
  let RC1 := cOf (ChR k 1)
  let M1 := tilde (kMod1 k e1)
  have hevX : eval0 k e1 (cVar k 1) = 0 := by simp [eval0, ← heX]
  have hact1 : ∀ (W : (pLn k).Opens) (q : ChR k 1),
      let rQ : (Spec RC1).ringCatSheaf.obj.obj (op ((j1 k) ⁻¹ᵁ W)) :=
        (Spec RC1).presheaf.map (hLE le_top).op ((Scheme.ΓSpecIso RC1).inv.hom q)
      let sW : M1.val.obj (op ((j1 k) ⁻¹ᵁ W)) :=
        (tOp (kMod1 k e1) ((j1 k) ⁻¹ᵁ W)).hom ((1 : k) : kMod1 k e1)
      rQ • sW = (tOp (kMod1 k e1) ((j1 k) ⁻¹ᵁ W)).hom
        ((eval0 k e1 q : k) : kMod1 k e1) := fun W q => by
    have hsm := (tOp (kMod1 k e1) ((j1 k) ⁻¹ᵁ W)).hom.map_smul (q : RC1) ((1 : k) : kMod1 k e1)
    let oneM : kMod1 k e1 := (1 : k)
    have hq1 : (q : RC1) • oneM = ((eval0 k e1 q : k) : kMod1 k e1) :=
      congrArg (fun z : k => (z : kMod1 k e1)) (mul_one (eval0 k e1 q))
    exact hsm.symm.trans (congrArg _ hq1)
  have hj1_cr : ∀ (W : (pLn k).Opens) (hW : W ≤ sOp k 1),
      (((j1 k).app W).hom (rRes hW (coordRatio k)) :
        (Spec RC1).ringCatSheaf.obj.obj (op ((j1 k) ⁻¹ᵁ W))) =
        (Spec RC1).presheaf.map (hLE le_top).op
          ((Scheme.ΓSpecIso RC1).inv.hom (cVar k 1)) := fun _ hW => j1_app_coordRatio k hW
  have hsW_eq : ∀ W : (pLn k).Opens, mRes (OpS k e1) (le_top : W ≤ ⊤)
        ((tOp (kMod1 k e1) ((j1 k) ⁻¹ᵁ ⊤)).hom ((1 : k) : kMod1 k e1)) =
      (tOp (kMod1 k e1) ((j1 k) ⁻¹ᵁ W)).hom ((1 : k) : kMod1 k e1) :=
    fun W => congrArg (fun φ => (ModuleCat.Hom.hom φ) ((1 : k) : kMod1 k e1))
      (tOR (kMod1 k e1) ((j1 k) ⁻¹ᵁ ⊤) ((j1 k) ⁻¹ᵁ W) (hLE le_top))
  have hfg : f ≫ g = 0 := by
    apply sEx; apply pEx; funext U; apply mEx; apply lEx; intro r
    let W := sOp k 1 ⊓ U.unop
    let cr : (pLn k).ringCatSheaf.obj.obj (op W) := rRes (ilL : W ≤ sOp k 1) (coordRatio k)
    let rW : (pLn k).ringCatSheaf.obj.obj (op W) := rRes (ilR : W ≤ U.unop) r
    let s1T : (OpS k e1).val.obj (op ⊤) :=
      (tOp (kMod1 k e1) ((j1 k) ⁻¹ᵁ ⊤)).hom ((1 : k) : kMod1 k e1)
    suffices hk : (cr * rW) • mRes (OpS k e1) (le_top : W ≤ ⊤) s1T = 0 from
      (congrArg (mRes M1 _) hk).trans (mRes_0 M1 _)
    let sW : M1.val.obj (op ((j1 k) ⁻¹ᵁ W)) :=
      (tOp (kMod1 k e1) ((j1 k) ⁻¹ᵁ W)).hom ((1 : k) : kMod1 k e1)
    have hkill : cr • mRes (OpS k e1) (le_top : W ≤ ⊤) s1T = 0 :=
      (congrArg (cr • ·) (hsW_eq W)).trans
        ((congrArg (fun z : (Spec RC1).ringCatSheaf.obj.obj (op ((j1 k) ⁻¹ᵁ W)) => z • sW)
          (hj1_cr W ilL)).trans
          ((hact1 W (cVar k 1)).trans (by rw [hevX]; exact map_zero _)))
    exact ((mul_smul cr rW _).trans (mSmC (OpS k e1) cr rW _)).trans
      ((congrArg (rW • ·) hkill).trans (smul_zero rW))
  refine ⟨hfg, hses f g (fun U r₁ r₂ hr => ?_) hfg (fun U p hp => ?_) (fun U x hxU c => ?_)⟩
  · apply mEq2 (O0 k) hcov
    · exact congrArg (fun p => p.1.1) hr
    · have h1 : rRes (ilL : sOp k 1 ⊓ U ≤ sOp k 1) (coordRatio k) *
          (rRes (ilR : sOp k 1 ⊓ U ≤ U) r₁ - rRes (ilR : sOp k 1 ⊓ U ≤ U) r₂) = 0 := by
        rw [mul_sub]; exact sub_eq_zero.mpr (congrArg (fun p => p.1.2) hr)
      exact sub_eq_zero.mp (cRatInj k hdom1 hvar1 hpid1 ilL h1)
  ·
    let W := sOp k 1 ⊓ U
    have hpre : (j1 k) ⁻¹ᵁ W = (j1 k) ⁻¹ᵁ U :=
      Opens.ext (Set.ext fun x => ⟨fun h => h.2, fun h => ⟨(j1R k) ▸ ⟨x, rfl⟩, h⟩⟩)
    let p1 : (pLn k).ringCatSheaf.obj.obj (op W) := p.1.2
    let eB := pfUI (j1 k) (j1R k) U
    obtain ⟨a, ha⟩ := hpid1 ((j1 k) ⁻¹ᵁ U)
    have haW : (j1 k) ⁻¹ᵁ W = bOp a := hpre.trans ha
    let Sa := (Spec.structureSheaf (ChR k 1)).obj.obj (op (bOp a))
    let _ : Algebra (ChR k 1) Sa := StructureSheaf.openAlgebra (R := ChR k 1) (op (bOp a))
    have hlocA : IsLocalization.Away a Sa := StructureSheaf.IsLocalization.to_basicOpen (ChR k 1) a
    let eVa := ((Spec RC1).presheaf.mapIso (eqToIso ha.symm).op).commRingCatIsoToRingEquiv
    have hdiv : ∃ z : Sa, algebraMap (ChR k 1) Sa (cVar k 1) * z = (eVa (eB p1) : Sa) :=
      spec_div_of_kill k (kMod1 k e1) (eval0 k e1) (cVar k 1)
        (fun r hr => by
          obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr
            (show Polynomial.IsRoot (e1.symm r) 0 from hr)
          exact ⟨e1 q, by simpa only [e1.apply_symm_apply, map_mul, heX, map_zero, sub_zero]
            using congrArg e1 hq⟩)
        ((1 : k) : kMod1 k e1) (fun c => (c : kMod1 k e1))
        (fun r => congrArg (fun z : k => (z : kMod1 k e1)) (mul_one (eval0 k e1 r))) a
        (fun ha0 _ hc => ((kM1D k e1 a).2 ha0).1 (hc.trans (map_zero _).symm))
        (eVa (eB p1))
        (fun _ => by
          have hpW : (p1 • mRes (OpS k e1) (le_top : W ≤ ⊤) ((tOp (kMod1 k e1) ((j1 k) ⁻¹ᵁ ⊤)).hom
                ((1 : k) : kMod1 k e1)) : M1.val.obj (op ((j1 k) ⁻¹ᵁ W))) = 0 :=
            ((mRes_id M1 _ _).symm.trans (mRc M1 hpre.le hpre.ge _).symm).trans
              ((congrArg (mRes M1 hpre.le) hp).trans (mRes_0 M1 hpre.le))
          have hresA : mRes M1 haW.ge (mRes (OpS k e1) (le_top : W ≤ ⊤)
              ((tOp (kMod1 k e1) ((j1 k) ⁻¹ᵁ ⊤)).hom ((1 : k) : kMod1 k e1))) =
              (tOp (kMod1 k e1) (bOp a)).hom ((1 : k) : kMod1 k e1) :=
            (congrArg (mRes M1 haW.ge) (hsW_eq W)).trans
              (congrArg (fun φ => (ModuleCat.Hom.hom φ) ((1 : k) : kMod1 k e1))
                (tOR (kMod1 k e1) ((j1 k) ⁻¹ᵁ W) (bOp a) (hLE haW.ge)))
          exact ((congrArg₂ (· • ·) (pf_app_res_eq (j1 k) (j1R k) hpre ha p1)
            hresA).symm.trans (mRs M1 haW.ge _ _).symm).trans
            ((congrArg (mRes M1 haW.ge) hpW).trans (mRes_0 M1 haW.ge)))
    obtain ⟨z, hz⟩ := hdiv
    let b1 : (pLn k).ringCatSheaf.obj.obj (op W) := eB.symm (eVa.symm z)
    have hcr_b1 : rRes (ilL : W ≤ sOp k 1) (coordRatio k) * b1 = p1 := by
      apply eB.injective; apply eVa.injective
      have hcr : (eVa (eB (rRes (ilL : W ≤ sOp k 1) (coordRatio k))) : Sa) =
          algebraMap (ChR k 1) Sa (cVar k 1) := eB_coordRatio_eq k U a ha
      let cr1' : (pLn k).ringCatSheaf.obj.obj (op (sOp k 1)) := coordRatio k
      let xSa : Sa := eVa (eB (rRes (ilL : W ≤ sOp k 1) cr1'))
      have hm : (eVa (eB (rRes (ilL : W ≤ sOp k 1) cr1' * b1)) : Sa) = xSa * z := by
        have h1 : eVa (eB (rRes (ilL : W ≤ sOp k 1) cr1' * b1)) =
            eVa (eB (rRes (ilL : W ≤ sOp k 1) cr1') * eB b1) :=
          congrArg eVa (map_mul eB _ _)
        let bSa : Sa := eVa (eB b1)
        have h2 : (eVa (eB (rRes (ilL : W ≤ sOp k 1) cr1') * eB b1) : Sa) =
            xSa * bSa := map_mul eVa _ _
        have hb1z : bSa = z :=
          (congrArg eVa (eB.apply_symm_apply _)).trans (eVa.apply_symm_apply z)
        exact h1.trans (h2.trans (congrArg (xSa * ·) hb1z))
      exact hm.trans ((congrArg (· * z) hcr).trans hz)
    exact x0_ker_glue hcov h01 (u01 k h01 hmul) (coordRatio k) rfl
      (fun _ ha' => cRatInj k hdom1 hvar1 hpid1 (ilL.trans (h01 ▸ ilR) : iOp k ⊓ U ≤ sOp k 1) ha')
      p b1 hcr_b1
  ·
    rcases (show x ∈ sOp k 0 ⊔ sOp k 1 from hcov.symm ▸ trivial) with hx0 | hx1
    · refine ⟨sOp k 0 ⊓ U, ilR, ⟨hx0, hxU⟩, 0, ?_⟩
      exact (map_zero _).trans ((opSub0 k e1 heX h01 hmul hpid1 ilL).elim _ _)
    · let W := sOp k 1 ⊓ U
      obtain ⟨a, ha⟩ := hpid1 ((j1 k) ⁻¹ᵁ W)
      let eW := (M1.presheaf.mapIso (eqToIso ha.symm).op |> fun e =>
        Equiv.ofBijective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom))
      let cW : M1.val.obj (op ((j1 k) ⁻¹ᵁ W)) := mRes (OpS k e1) (ilR : W ≤ U) c
      by_cases ha0 : eval0 k e1 a = 0
      · refine ⟨W, ilR, ⟨hx1, hxU⟩, 0, ?_⟩
        exact eW.injective (((kM1D k e1 a).1 ha0).elim _ _)
      · obtain ⟨v, hv⟩ := ((kM1D k e1 a).2 ha0).2 (eW cW)
        let vk : k := v
        let rT : (pLn k).ringCatSheaf.obj.obj (op ⊤) := bScR k (op ⊤) vk
        let pW : (OSh k h01 hmul 1).val.obj (op W) := ⟨(_, rRes (le_top : sOp k 1 ⊓ W ≤ ⊤) rT),
            tw1T h01 (u01 k h01 hmul) ilL rT⟩
        refine ⟨W, ilR, ⟨hx1, hxU⟩, pW, ?_⟩
        let s1T : (OpS k e1).val.obj (op ⊤) :=
          (tOp (kMod1 k e1) ((j1 k) ⁻¹ᵁ ⊤)).hom ((1 : k) : kMod1 k e1)
        have hcW : (tOp (kMod1 k e1) ((j1 k) ⁻¹ᵁ W)).hom v = cW :=
          eW.injective ((congrArg (fun φ => (ModuleCat.Hom.hom φ) v)
            (tOR (kMod1 k e1) ((j1 k) ⁻¹ᵁ W) (bOp a) (hLE ha.ge))).trans hv)
        have hpreW : (j1 k) ⁻¹ᵁ (sOp k 1 ⊓ W) = (j1 k) ⁻¹ᵁ W := Opens.ext (Set.ext fun y =>
            ⟨fun h => h.2, fun h => ⟨(j1R k) ▸ ⟨y, rfl⟩, h⟩⟩)
        have htop_v : rT • s1T = (tOp (kMod1 k e1) ((j1 k) ⁻¹ᵁ ⊤)).hom v :=
          (opTopSc k e1 heC vk ((1 : k) : kMod1 k e1)).trans
            (congrArg (tOp (kMod1 k e1) ((j1 k) ⁻¹ᵁ ⊤)).hom
              (mul_one vk : ((vk * 1 : k) : kMod1 k e1) = v))
        have hto_res : mRes M1 (fun _ _ => trivial : (j1 k) ⁻¹ᵁ W ≤ (j1 k) ⁻¹ᵁ ⊤)
              ((tOp (kMod1 k e1) ((j1 k) ⁻¹ᵁ ⊤)).hom v) =
            (tOp (kMod1 k e1) ((j1 k) ⁻¹ᵁ W)).hom v :=
          congrArg (fun φ => (ModuleCat.Hom.hom φ) v)
            (tOR (kMod1 k e1) ((j1 k) ⁻¹ᵁ ⊤) ((j1 k) ⁻¹ᵁ W)
              (hLE (fun _ _ => trivial : (j1 k) ⁻¹ᵁ W ≤ (j1 k) ⁻¹ᵁ ⊤)))
        exact (pfCk (j1 k) M1 (sOp k 1) hpreW rT s1T _ htop_v).trans (hto_res.trans hcW)
lemma homOpO1 (e1 : Polynomial k ≃+* ChR k 1) (heX : e1 pX = cVar k 1)
    (hcov : sOp k 0 ⊔ sOp k 1 = ⊤)
    (h01 : iOp k = sOp k 0 ⊓ sOp k 1)
    (hmul : c0ToI k (cVar k 0) * c1ToI k (cVar k 1) = 1)
    (hdom1 : IsDomain (ChR k 1)) (hvar1 : cVar k 1 ≠ 0)
    (hpid1 : ∀ U : (Spec (cOf (ChR k 1))).Opens, ∃ a : ChR k 1, U = bOp a)
    (g : OpS k e1 ⟶ OSh k h01 hmul 1) : g = 0 := by
  let F := p1Tw k h01 hmul (-1)
  have : F.IsEquivalence := twEqv (sOp k 0) (sOp k 1) (iOp k) h01 (u01 k h01 hmul) hcov (-1)
  let eL : OpS k e1 ≅ F.obj (OpS k e1) := (twOpIso k e1 heX h01 hmul hpid1 (-1)).symm
  let eR : F.obj (OSh k h01 hmul 1) ≅ O0 k :=
    (twComp _ _ _ h01 (u01 k h01 hmul) 1 (-1)).app (O0 k) ≪≫
      (twZero _ _ _ h01 (u01 k h01 hmul) hcov).app (O0 k)
  have h0 : eL.hom ≫ F.map g ≫ eR.hom = 0 := homOpO0 k e1 heX hcov h01 hmul hdom1 hvar1 hpid1 _
  have hFg : F.map g = 0 := (cancel_epi eL.hom).mp ((cancel_mono eR.hom).mp
      (by simpa only [cAs, comp_zero, zero_comp] using h0))
  exact F.map_injective (hFg.trans (Functor.map_zero F _ _).symm)
private lemma hom_one_dim_of_equiv {X : Scheme.{u}} {A0 A B : X.Modules}
    (F G : X.Modules ⥤ X.Modules) [F.IsEquivalence] [G.IsEquivalence]
    (bs : ∀ U : X.Opensᵒᵖ, k → X.ringCatSheaf.obj.obj U)
    (hb0 : ∀ U, bs U 0 = 0) (hbm : ∀ U a b, bs U (a * b) = bs U a * bs U b)
    (hbs : ∀ {U₁ U₂ : X.Opensᵒᵖ} (h : U₂.unop ≤ U₁.unop) (c : k), rRes h (bs U₁ c) = bs U₂ c)
    (hFsm : ∀ (φ ψ : A ⟶ B) (c : k), (∀ V y, (ψ.val.app V).hom y = bs V c • (φ.val.app V).hom y) →
      ∀ (U : X.Opensᵒᵖ) (p : (F.obj A).val.obj U),
        ((F.map ψ).val.app U).hom p = bs U c • ((F.map φ).val.app U).hom p)
    (eOd : F.obj A ≅ A0) (eOpF : F.obj B ≅ B) (eOpG : G.obj B ≅ B)
    (hGA : G.obj A0 = A) (h₀ : A0 ⟶ B) (hh₀_ne : h₀ ≠ 0)
    (hh₀_span : ∀ g : A0 ⟶ B, ∃ c : k, ∀ U r, (g.val.app U).hom r = bs U c • (h₀.val.app U).hom r) :
    ∃ g₀ : A ⟶ B, g₀ ≠ 0 ∧ ∀ g : A ⟶ B, ∃ c : k,
      ∀ U x, (g.val.app U).hom x = bs U c • (g₀.val.app U).hom x := by
  let g₀ : A ⟶ B := eqToHom hGA.symm ≫ G.map h₀ ≫ eOpG.hom
  have hg₀_ne : g₀ ≠ 0 := fun h0 => hh₀_ne (G.map_injective
    (((cancel_mono eOpG.hom).mp (((cancel_epi (eqToHom hGA.symm)).mp
      (by simpa only [cAs, comp_zero] using h0)).trans zero_comp.symm)).trans
      (Functor.map_zero G _ _).symm))
  obtain ⟨c1, hc1⟩ := hh₀_span (eOd.inv ≫ F.map g₀ ≫ eOpF.hom)
  have hc1_ne : c1 ≠ 0 := fun h0 => hg₀_ne (F.map_injective
    (((cancel_epi eOd.inv).mp ((cancel_mono eOpF.hom).mp (by
      have hz : eOd.inv ≫ F.map g₀ ≫ eOpF.hom = 0 := by
        apply sEx; apply pEx; funext U; apply mEx; apply lEx; intro r
        rw [hc1 U r, h0, hb0 U, zero_smul]; rfl
      simpa only [cAs, comp_zero, zero_comp] using hz))).trans
      (Functor.map_zero F _ _).symm))
  refine ⟨g₀, hg₀_ne, fun g => ?_⟩
  obtain ⟨c, hc⟩ := hh₀_span (eOd.inv ≫ F.map g ≫ eOpF.hom)
  let lam : k := c * c1⁻¹
  let lg₀ : A ⟶ B := { val :=
    { app := fun V => mHm
        { toFun := fun y => bs V lam • (g₀.val.app V).hom y
          map_add' := fun a b => by rw [map_add, smul_add]
          map_smul' := fun r a => (congrArg (bs V lam • ·) (map_smul (g₀.val.app V).hom r a)).trans
            (mSmC B (bs V lam) r _) }
      naturality := fun i => mEx (lEx fun y =>
        (congrArg (bs _ lam • ·) (mHR g₀ (leOfHom i.unop) y)).trans
          ((congrArg (· • _) (hbs (leOfHom i.unop) lam).symm).trans
            (mRs B (leOfHom i.unop) (bs _ lam) _).symm)) } }
  suffices heq : g = lg₀ from ⟨lam, fun U x => congrArg (fun ψ : A ⟶ B => (ψ.val.app U).hom x) heq⟩
  refine F.map_injective ((cancel_epi eOd.inv).mp ((cancel_mono eOpF.hom).mp ?_))
  rw [cAs, cAs]; apply sEx; apply pEx; funext V; apply mEx; apply lEx; intro r
  have hrhs : ((eOd.inv ≫ F.map lg₀ ≫ eOpF.hom).val.app V).hom r =
      bs V lam • ((eOd.inv ≫ F.map g₀ ≫ eOpF.hom).val.app V).hom r :=
    (congrArg (eOpF.hom.val.app V).hom
      (hFsm g₀ lg₀ lam (fun _ _ => rfl) V ((eOd.inv.val.app V).hom r))).trans
      (map_smul (eOpF.hom.val.app V).hom (bs V lam) _)
  have hmid : bs V c • (h₀.val.app V).hom r =
      bs V lam • ((eOd.inv ≫ F.map g₀ ≫ eOpF.hom).val.app V).hom r := by
    rw [show c = lam * c1 from (inv_mul_cancel_right₀ hc1_ne c).symm, hbm V, mul_smul, ← hc1 V r]
  exact (hc V r).trans (hmid.trans hrhs.symm)
lemma dHomOOp [HasDerivedCategory.{u + 1} (pLn k).Modules] (e1 : Polynomial k ≃+* ChR k 1)
    (heX : e1 pX = cVar k 1)
    (heC : ∀ c : k, e1 (pC c) = cSc k 1 c)
    (hcov : sOp k 0 ⊔ sOp k 1 = ⊤)
    (h01 : iOp k = sOp k 0 ⊓ sOp k 1)
    (hmul : c0ToI k (cVar k 0) * c1ToI k (cVar k 1) = 1)
    (hpid1 : ∀ U : (Spec (cOf (ChR k 1))).Opens, ∃ a : ChR k 1, U = bOp a)
    (h0_other : ∀ m : ℤ, m ≠ 0 → ∀ α : (dSg (pLn k).Modules 0).obj (O0 k) ⟶
        ((dSg (pLn k).Modules 0).obj (OpS k e1))⟦m⟧,
      α = 0)
    (d : ℤ) :
    let s0 := dSg (pLn k).Modules 0
    (∀ m : ℤ, m ≠ 0 → ∀ α : s0.obj (OSh k h01 hmul d) ⟶ (s0.obj (OpS k e1))⟦m⟧, α = 0) ∧
    (∃ g₀ : OSh k h01 hmul d ⟶ OpS k e1, g₀ ≠ 0 ∧ ∀ g : OSh k h01 hmul d ⟶ OpS k e1, ∃ c : k,
        ∀ (U : ((pLn k).Opens)ᵒᵖ) (x : (OSh k h01 hmul d).val.obj U),
          (g.val.app U).hom x = bScR k U c • (g₀.val.app U).hom x) := by
  let s0 := dSg (pLn k).Modules 0
  let F := p1Tw k h01 hmul (-d)
  let G := p1Tw k h01 hmul d
  have : F.IsEquivalence := twEqv (sOp k 0) (sOp k 1) (iOp k) h01 (u01 k h01 hmul) hcov (-d)
  have : G.IsEquivalence := twEqv (sOp k 0) (sOp k 1) (iOp k) h01 (u01 k h01 hmul) hcov d
  have hFG : F ⋙ G ≅ 𝟭 (pLn k).Modules := twComp _ _ _ h01 (u01 k h01 hmul) (-d) d ≪≫
      eqToIso (congrArg (p1Tw k h01 hmul) (naC d)) ≪≫
      twZero _ _ _ h01 (u01 k h01 hmul) hcov
  refine ⟨fun m hm α => derived_zero_of_equiv F G hFG
    ((twZero _ _ _ h01 (u01 k h01 hmul) hcov).symm.app (O0 k) ≪≫
      eqToIso (congrArg (OSh k h01 hmul) (anC d).symm) ≪≫
      (twComp _ _ _ h01 (u01 k h01 hmul) d (-d)).symm.app (O0 k))
    (twOpIso k e1 heX h01 hmul hpid1 (-d)) m (h0_other m hm) α, ?_⟩
  · obtain ⟨h₀, hh₀_ne, hh₀_span⟩ := homO0Op1 k e1 heC
    let := grA (σ := Fin 2) (R := k)
    have hbs : ∀ {U₁ U₂ : ((pLn k).Opens)ᵒᵖ} (h : U₂.unop ≤ U₁.unop) (c : k),
        rRes h (bScR k U₁ c) = bScR k U₂ c := fun h _ =>
      rRc h le_top _
    have hb0 : ∀ U, bScR k U 0 = 0 := fun U => by
      have h0c : (⟨mvC (0 : k), mvHC (Fin 2) 0⟩ :
          P1G k 0) = 0 := sEt (map_zero (mvC (R := k) (σ := Fin 2)))
      dsimp [bScR, baseScalar]; rw [h0c, map_zero, map_zero, map_zero]; rfl
    have hbm : ∀ U a b, bScR k U (a * b) =
        bScR k U a * bScR k U b := fun U a b => by
      have hm : (⟨mvC (a * b), mvHC (Fin 2) (a * b)⟩ : P1G k 0) = ⟨mvC a, mvHC (Fin 2) a⟩ *
          ⟨mvC b, mvHC (Fin 2) b⟩ :=
        sEt (map_mul (mvC (R := k) (σ := Fin 2)) a b)
      dsimp [bScR, baseScalar]; rw [hm, map_mul, map_mul, map_mul]; rfl
    exact hom_one_dim_of_equiv k (A0 := O0 k) (A := OSh k h01 hmul d) (B := OpS k e1)
      F G (bScR k) hb0 hbm hbs
      (fun _ _ _ h _ p => sEt (Prod.ext (h _ p.1.1) (h _ p.1.2)))
      ((twComp _ _ _ h01 (u01 k h01 hmul) d (-d)).app (O0 k) ≪≫
        eqToIso (congrArg (fun z => (p1Tw k h01 hmul z).obj (O0 k)) (anC d)) ≪≫
        (twZero _ _ _ h01 (u01 k h01 hmul) hcov).app (O0 k))
      (twOpIso k e1 heX h01 hmul hpid1 (-d))
      (twOpIso k e1 heX h01 hmul hpid1 d) rfl h₀ hh₀_ne hh₀_span
end P1Sheaves
end P1Cohomology
end S2b
open AlgebraicGeometry CategoryTheory Limits Pretriangulated
open TopologicalSpace Opposite
namespace S2c
universe u
section BoundedCoherent
private lemma tToOp_eq {RC : CommRingCat.{u}} {P Q : ModuleCat.{u} RC}
    (φ : P ⟶ Q) (U : (Spec RC).Opens) (p : P) :
    (tOp Q U).hom (φ.hom p) = ((mSS.map (tilde.map φ)).1.app (op U)).hom ((tOp P U).hom p) :=
  (congrArg (fun ψ => (ModuleCat.Hom.hom ψ) p) (tilde.toOpen_map_app φ U)).symm
private lemma tilde_loc {R : Type u} [CommRing R] (Q : ModuleCat.{u} (cOf R)) (a : R) :
    IsLocalizedModule (sPw (a : cOf R)) (tOp Q (bOp a)).hom :=
  IsLocalizedModule.of_linearEquiv (sPw (a : cOf R)) (StructureSheaf.toOpenₗ (cOf R) Q (bOp a))
    ((tilde.modulesSpecToSheafIso Q).app _).toLinearEquiv.symm
private lemma tMpCj {RC : CommRingCat.{u}} {P₁ P₂ : ModuleCat.{u} RC} (f' : tilde P₁ ⟶ tilde P₂) :
    (tilde.functor (R := RC)).map
      ((tilde.isoTop P₁).hom ≫ (moduleSpecΓFunctor (R := RC)).map f' ≫ (tilde.isoTop P₂).inv) =
      f' := by
  let TF := tilde.functor (R := RC)
  let c₁ : tilde (moduleSpecΓFunctor.obj (tilde P₁)) ⟶ tilde P₁ := @fTG RC (tilde P₁)
  let c₂ : tilde (moduleSpecΓFunctor.obj (tilde P₂)) ⟶ tilde P₂ := @fTG RC (tilde P₂)
  have : IsIso c₂ := (isQuasicoherent_iff_isIso_fromTildeΓ (tilde P₂)).mp inferInstance
  have hnat : TF.map ((moduleSpecΓFunctor (R := RC)).map f') ≫ c₂ = c₁ ≫ f' :=
    (@Scheme.Modules.fromTildeΓNatTrans RC).naturality f'
  have hc1 : TF.map (tilde.isoTop P₁).hom ≫ c₁ = 𝟙 (tilde P₁) :=
    tilde.adjunction.left_triangle_components P₁
  have hc2 : TF.map (tilde.isoTop P₂).hom ≫ c₂ = 𝟙 (tilde P₂) :=
    tilde.adjunction.left_triangle_components P₂
  have hi2 : TF.map (tilde.isoTop P₂).inv ≫ TF.map (tilde.isoTop P₂).hom = 𝟙 _ := by
    rw [← TF.map_comp, Iso.inv_hom_id, TF.map_id]
  have : IsIso (TF.map (tilde.isoTop P₂).hom) := inferInstance
  apply (cancel_mono (TF.map (tilde.isoTop P₂).hom)).mp; apply (cancel_mono c₂).mp
  have hTF1 : TF.map ((tilde.isoTop P₁).hom ≫ (moduleSpecΓFunctor (R := RC)).map f' ≫
        (tilde.isoTop P₂).inv) =
      TF.map (tilde.isoTop P₁).hom ≫
        (TF.map ((moduleSpecΓFunctor (R := RC)).map f') ≫ TF.map (tilde.isoTop P₂).inv) :=
    (TF.map_comp (tilde.isoTop P₁).hom _).trans (congrArg (TF.map (tilde.isoTop P₁).hom ≫ ·)
        (TF.map_comp ((moduleSpecΓFunctor (R := RC)).map f') (tilde.isoTop P₂).inv))
  have he1 : (TF.map ((tilde.isoTop P₁).hom ≫ (moduleSpecΓFunctor (R := RC)).map f' ≫
        (tilde.isoTop P₂).inv) ≫ TF.map (tilde.isoTop P₂).hom) ≫ c₂ =
      TF.map (tilde.isoTop P₁).hom ≫ (TF.map ((moduleSpecΓFunctor (R := RC)).map f') ≫ c₂) := by
    refine (congrArg (fun g => (g ≫ TF.map (tilde.isoTop P₂).hom) ≫ c₂) hTF1).trans ?_
    let a := TF.map (tilde.isoTop P₁).hom
    let b := TF.map ((moduleSpecΓFunctor (R := RC)).map f')
    let u := TF.map (tilde.isoTop P₂).inv
    let v := TF.map (tilde.isoTop P₂).hom
    change ((a ≫ (b ≫ u)) ≫ v) ≫ c₂ = a ≫ (b ≫ c₂)
    have hmid : (u ≫ v) ≫ c₂ = c₂ := (congrArg (· ≫ c₂) hi2).trans (idC c₂)
    exact (cAs (a ≫ (b ≫ u)) v c₂).trans ((cAs a (b ≫ u) (v ≫ c₂)).trans
        (congrArg (a ≫ ·) ((cAs b u (v ≫ c₂)).trans
          (congrArg (b ≫ ·) ((cAs u v c₂).symm.trans hmid)))))
  have he2 : TF.map (tilde.isoTop P₁).hom ≫ (TF.map ((moduleSpecΓFunctor (R := RC)).map f') ≫ c₂) =
      f' := (congrArg (TF.map (tilde.isoTop P₁).hom ≫ ·) hnat).trans
        ((cAs _ c₁ f').symm.trans ((congrArg (· ≫ f') hc1).trans (idC f')))
  have he3 : (f' ≫ TF.map (tilde.isoTop P₂).hom) ≫ c₂ = f' :=
    (cAs f' _ c₂).trans ((congrArg (f' ≫ ·) hc2).trans (cId f'))
  exact (he1.trans he2).trans he3.symm
private lemma tMkMp {R : Type u} [CommRing R] {P Q : ModuleCat.{u} (cOf R)} (a : R)
    [IsLocalizedModule (sPw (a : cOf R)) (tOp P (bOp a)).hom]
    [IsLocalizedModule (sPw (a : cOf R)) (tOp Q (bOp a)).hom]
    (φ : P ⟶ Q) (p : P) (s : sPw (a : cOf R)) :
    ((mSS.map (tilde.map φ)).1.app (op (bOp a))).hom (lMk (tOp P (bOp a)).hom p s) =
      lMk (tOp Q (bOp a)).hom (φ.hom p) s := by
  let RC := cOf R
  let U := bOp a
  let mφ := ((mSS.map (tilde.map φ)).1.app (op U)).hom
  let x := lMk (tOp P U).hom p s
  have hc : (s : RC) • x = (tOp P U).hom p := lCn (tOp P U).hom p s
  symm; apply lEI.mpr
  exact (tToOp_eq φ U p).trans ((congrArg mφ hc).symm.trans (mφ.map_smul (s : RC) x))
private lemma tMp0 {R : Type u} [CommRing R]
    (hpid : ∀ U : (Spec (cOf R)).Opens, ∃ a : R, U = bOp a)
    (P Q : ModuleCat.{u} (cOf R)) : tilde.map (0 : P ⟶ Q) = 0 := by
  let RC := cOf R
  apply sEx; apply pEx; funext U; obtain ⟨a, ha⟩ := hpid U.unop
  have hU : U = op (bOp a) := congrArg op ha; subst hU
  have := tilde_loc P a; have := tilde_loc Q a
  apply mEx; apply lEx; intro v; obtain ⟨⟨p, s⟩, rfl⟩ := lSj (sPw (a : RC)) (tOp P (bOp a)).hom v
  exact (tMkMp (a : RC) (0 : P ⟶ Q) p s).trans ((lE0 (tOp Q (bOp a)).hom s).mpr
      ⟨1, one_smul RC (0 : Q)⟩)
private lemma isFinMp {C₁ : Type u} [Category.{u} C₁] {J₁ : GrothendieckTopology C₁}
    {R₁ : Sheaf J₁ RingCat.{u}} [HasWeakSheafify J₁ AddCommGrpCat.{u}]
    [J₁.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {C₂ : Type u} [Category.{u} C₂] {J₂ : GrothendieckTopology C₂}
    {R₂ : Sheaf J₂ RingCat.{u}} [HasWeakSheafify J₂ AddCommGrpCat.{u}]
    [J₂.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {M₁ : SheafOfModules.{u} R₁}
    (pr : M₁.Presentation) (hfin : pr.IsFinite)
    (F : SheafOfModules.{u} R₁ ⥤ SheafOfModules.{u} R₂)
    [PreservesColimitsOfSize.{u, u} F]
    (uIso : sUn R₂ ≅ F.obj (sUn R₁)) :
    (pr.map F uIso).IsFinite :=
  { isFiniteType_generators := ⟨by
      rw [SheafOfModules.Presentation.map_generators_I]; exact hfin.isFiniteType_generators.finite⟩
    isFiniteType_relations := ⟨by
      rw [SheafOfModules.Presentation.map_relations_I]; exact hfin.isFiniteType_relations.finite⟩ }
private lemma exFmI {C₁ : Type u} [Category.{u} C₁]
    {J₁ : GrothendieckTopology C₁} {R₁ : Sheaf J₁ RingCat.{u}}
    [HasWeakSheafify J₁ AddCommGrpCat.{u}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {C₂ : Type u} [Category.{u} C₂] {J₂ : GrothendieckTopology C₂}
    {R₂ : Sheaf J₂ RingCat.{u}} [HasWeakSheafify J₂ AddCommGrpCat.{u}]
    [J₂.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {M₁ : SheafOfModules.{u} R₁} {M₂ : SheafOfModules.{u} R₂}
    (pr : M₁.Presentation) (hfin : pr.IsFinite)
    (F : SheafOfModules.{u} R₁ ⥤ SheafOfModules.{u} R₂)
    (hF : PreservesColimitsOfSize.{u, u} F)
    (uIso : sUn R₂ ≅ F.obj (sUn R₁))
    (mIso : F.obj M₁ ≅ M₂) :
    ∃ pr' : M₂.Presentation, pr'.IsFinite := by
  have h1 : ∃ q : (F.obj M₁).Presentation, q.IsFinite :=
    ⟨@SheafOfModules.Presentation.map _ _ _ _ _ _ _ _ _ _ _ _ _ pr F hF uIso,
      @isFinMp _ _ _ _ _ _ _ _ _ _ _ _ _ pr hfin F hF uIso⟩
  obtain ⟨q, hq⟩ := h1
  exact ⟨q.ofIsIso mIso.hom, inferInstance⟩
private lemma exFpOv {Z Y : Scheme.{u}}
    (g : Z ⟶ Y) [IsOpenImmersion g] (M : Y.Modules) (W : Y.Opens) (hgW : g.opensRange ≤ W)
    (pr : (M.over W).Presentation) (hfin : pr.IsFinite) :
    ∃ pr' : ((sRf g).obj M).Presentation, pr'.IsFinite := by
  let gW : Z ⟶ W.toScheme := IsOpenImmersion.lift W.ι g (by rw [Scheme.Opens.range_ι]; exact hgW)
  have hgW_fac : gW ≫ W.ι = g := IsOpenImmersion.lift_fac W.ι g _
  let rG := sRf gW
  let F : SheafOfModules (Y.ringCatSheaf.over W) ⥤ Z.Modules :=
    (Scheme.Modules.overEquiv W).functor ⋙ rG
  let hF : PreservesColimitsOfSize.{u, u} F := inferInstance
  let uW : ((Scheme.Modules.overEquiv W).functor).obj (sUn (Y.ringCatSheaf.over W)) ≅
      sUn W.toScheme.ringCatSheaf :=
    (Scheme.Modules.overFunctorEquiv W).app (sUn Y.ringCatSheaf) ≪≫
      Scheme.Modules.restrictUnitIso W.ι
  let uIso : F.obj (sUn (Y.ringCatSheaf.over W)) ≅ sUn Z.ringCatSheaf :=
    rG.mapIso uW ≪≫ Scheme.Modules.restrictUnitIso gW
  let mIso : F.obj (M.over W) ≅ (sRf g).obj M :=
    rG.mapIso ((Scheme.Modules.overFunctorEquiv W).app M) ≪≫
      (Scheme.Modules.restrictFunctorComp gW W.ι).symm.app M ≪≫
      (Scheme.Modules.restrictFunctorCongr hgW_fac).app M
  exact exFmI pr hfin F hF uIso.symm mIso
private def HFinOv {X : Scheme.{u}} (M : X.Modules) (V : X.Opens) : Prop :=
  ∃ pr' : (M.over V).Presentation, pr'.IsFinite
private lemma hFinOp {X : Scheme.{u}} (M : X.Modules)
    (V : X.Opens) (pr0 : ((sRf V.ι).obj M).Presentation)
    (h0 : pr0.IsFinite) : HFinOv M V := by
  let ovV := Scheme.Modules.overEquiv V
  let hF : PreservesColimitsOfSize.{u, u} ovV.inverse :=
    ovV.symm.toAdjunction.leftAdjoint_preservesColimits
  let uV : sUn V.toScheme.ringCatSheaf ≅ ovV.functor.obj (sUn (X.ringCatSheaf.over V)) :=
    (Scheme.Modules.restrictUnitIso V.ι).symm ≪≫
      (Scheme.Modules.overFunctorEquiv V).symm.app (sUn X.ringCatSheaf)
  let uIso : ovV.inverse.obj (sUn V.toScheme.ringCatSheaf) ≅ sUn (X.ringCatSheaf.over V) :=
    ovV.inverse.mapIso uV ≪≫ ovV.unitIso.symm.app _
  let mIso : ovV.inverse.obj ((sRf V.ι).obj M) ≅ M.over V :=
    ovV.inverse.mapIso ((Scheme.Modules.overFunctorEquiv V).symm.app M) ≪≫
      ovV.unitIso.symm.app (M.over V)
  exact exFmI pr0 h0 ovV.inverse hF uIso.symm mIso
private lemma exists_ofIsIso_fin {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {S : Sheaf J RingCat.{u}} {A B : SheafOfModules.{u} S} (e : A ≅ B)
    (pr0 : A.Presentation) (h0 : pr0.IsFinite) : ∃ pr1 : B.Presentation, pr1.IsFinite :=
  ⟨@SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ _ e.hom (Iso.isIso_hom e) pr0,
    { isFiniteType_generators := ⟨h0.isFiniteType_generators.finite⟩
      isFiniteType_relations := ⟨h0.isFiniteType_relations.finite⟩ }⟩
private lemma isFp_of_pres {X : Scheme.{u}} {M : X.Modules}
    (pr : M.Presentation) (hf : pr.IsFinite) : M.IsFinitePresentation :=
  { exists_quasicoherentData := ⟨pr.quasicoherentData.shrink,
      { isFinite_presentation := fun _ =>
          { isFiniteType_generators := ⟨hf.isFiniteType_generators.finite⟩
            isFiniteType_relations := ⟨hf.isFiniteType_relations.finite⟩ } }⟩ }
lemma fpRes {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (M : Y.Modules) [M.IsFinitePresentation] :
    ((sRf f).obj M).IsFinitePresentation := by
  obtain ⟨σ, hσ⟩ := IFP.exists_quasicoherentData.{u} M
  have hpr : ∀ i : σ.I, HFinOv ((sRf f).obj M) (f ⁻¹ᵁ σ.X i) :=
    fun i => by
      have hrng : ((f ⁻¹ᵁ σ.X i).ι ≫ f).opensRange ≤ σ.X i := by rintro _ ⟨z, rfl⟩; exact z.2
      have hopen : IsOpenImmersion ((f ⁻¹ᵁ σ.X i).ι ≫ f) :=
        MorphismProperty.comp_mem _ (f ⁻¹ᵁ σ.X i).ι f inferInstance inferInstance
      obtain ⟨pr0, h0⟩ := @exFpOv _ _ _ hopen
        M (σ.X i) hrng (σ.presentation i) (hσ.isFinite_presentation i)
      obtain ⟨pr1, h1'⟩ := exists_ofIsIso_fin
        ((Scheme.Modules.restrictFunctorComp (f ⁻¹ᵁ σ.X i).ι f).app M) pr0 h0
      exact hFinOp ((sRf f).obj M) (f ⁻¹ᵁ σ.X i) pr1 h1'
  choose prF hprF using hpr
  let σ' : QcD.{u, u, u, u} ((sRf f).obj M) :=
    { I := σ.I
      X := fun i => f ⁻¹ᵁ σ.X i
      coversTop := by
        rw [Opens.coversTop_iff]; apply le_antisymm le_top; intro x _
        have hsup := (Opens.coversTop_iff _ σ.X).mp σ.coversTop
        obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (show f.base x ∈ ⨆ i, σ.X i from hsup.symm ▸ trivial)
        exact Opens.mem_iSup.mpr ⟨i, hxi⟩
      presentation := prF }
  exact { exists_quasicoherentData :=
    ⟨σ'.shrink, { isFinite_presentation := fun q => hprF q.2.choose }⟩ }
private lemma exFpImg {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) (Xi : U.toScheme.Opens)
    (pr : (((sRf U.ι).obj M).over Xi).Presentation)
    (hfin : pr.IsFinite) :
    ∃ pr' : (M.over (U.ι ''ᵁ Xi)).Presentation, pr'.IsFinite := by
  let Wi : X.Opens := U.ι ''ᵁ Xi
  have hrng : Set.range (Xi.ι ≫ U.ι).base = Set.range Wi.ι.base := by
    rw [Scheme.Opens.range_ι]; change Set.range (U.ι.base ∘ Xi.ι.base) = (U.ι ''ᵁ Xi : Set X)
    rw [Set.range_comp, Scheme.Opens.range_ι]; rfl
  let eWi : Xi.toScheme ≅ Wi.toScheme := iRE (Xi.ι ≫ U.ι) Wi.ι hrng
  have hcomp_wi : eWi.inv ≫ Xi.ι ≫ U.ι = Wi.ι := iRI (Xi.ι ≫ U.ι) Wi.ι hrng
  have hle : (eWi.inv ≫ Xi.ι).opensRange ≤ Xi := by
    rintro _ ⟨z, rfl⟩; exact (eWi.inv.base z).2
  have hopen : IsOpenImmersion (eWi.inv ≫ Xi.ι) :=
    MorphismProperty.comp_mem _ eWi.inv Xi.ι inferInstance inferInstance
  obtain ⟨pr1, h1⟩ := @exFpOv _ _ (eWi.inv ≫ Xi.ι) hopen ((sRf U.ι).obj M) Xi hle pr hfin
  let eM : (sRf (eWi.inv ≫ Xi.ι)).obj ((sRf U.ι).obj M) ≅ (sRf Wi.ι).obj M :=
    (Scheme.Modules.restrictFunctorComp (eWi.inv ≫ Xi.ι) U.ι).symm.app M ≪≫
      (Scheme.Modules.restrictFunctorCongr (by rw [cAs, hcomp_wi])).app M
  obtain ⟨pr2, h2'⟩ := exists_ofIsIso_fin eM pr1 h1
  exact hFinOp M Wi pr2 h2'
private lemma fpResRng {X Y : Scheme.{u}}
    (M : X.Modules) (j : Y ⟶ X) [IsOpenImmersion j] {U : X.Opens} (hU : j.opensRange = U)
    [((sRf j).obj M).IsFinitePresentation] :
    ((sRf U.ι).obj M).IsFinitePresentation := by
  have hrng : Set.range j.base = Set.range U.ι.base :=
    congrArg (fun V : X.Opens => (V : Set X)) (hU.trans U.opensRange_ι.symm)
  let eOpen : Y ≅ U.toScheme := iRE j U.ι hrng
  have hej : eOpen.inv ≫ j = U.ι := iRI j U.ι hrng
  have h1 := fpRes eOpen.inv ((sRf j).obj M)
  let eRes := ((Scheme.Modules.restrictFunctorComp eOpen.inv j).symm ≪≫
    Scheme.Modules.restrictFunctorCongr hej).app M
  exact (iFP U.toScheme.ringCatSheaf).prop_of_iso eRes h1
private lemma cov2Le {X : Scheme.{u}} {U0 U1 : X.Opens} (hcov : U0 ⊔ U1 = ⊤)
    (I : Bool → Type u) (D : ∀ b, I b → (cond b U1 U0).toScheme.Opens)
    (hc : ∀ b, ⨆ l, D b l = ⊤) :
    (⊤ : X.Opens) ≤ ⨆ p : Σ b : ULift.{u} Bool, I b.down,
      (cond p.1.down U1 U0).ι ''ᵁ (D p.1.down p.2) := fun x _ => by
  have hpick : ∃ b : Bool, x ∈ cond b U1 U0 :=
    (show x ∈ U0 ⊔ U1 from hcov.symm ▸ trivial).elim (⟨false, ·⟩) (⟨true, ·⟩)
  obtain ⟨b, hxb⟩ := hpick
  obtain ⟨l, hxl⟩ := Opens.mem_iSup.mp
    (show (⟨x, hxb⟩ : (cond b U1 U0).toScheme) ∈ ⨆ l, D b l from (hc b).symm ▸ trivial)
  exact Opens.mem_iSup.mpr ⟨⟨⟨b⟩, l⟩, ⟨x, hxb⟩, hxl, rfl⟩
lemma fpTwoCov {X Y0 Y1 : Scheme.{u}} {U0 U1 : X.Opens} (hcov : U0 ⊔ U1 = ⊤)
    (j0 : Y0 ⟶ X) [IsOpenImmersion j0] (hj0 : j0.opensRange = U0)
    (j1 : Y1 ⟶ X) [IsOpenImmersion j1] (hj1 : j1.opensRange = U1)
    (M : X.Modules)
    [((sRf j0).obj M).IsFinitePresentation]
    [((sRf j1).obj M).IsFinitePresentation] :
    M.IsFinitePresentation := by
  have hMU : ∀ b : Bool, ((sRf (cond b U1 U0).ι).obj M).IsFinitePresentation
  | false => fpResRng M j0 hj0
  | true => fpResRng M j1 hj1
  choose D hD using fun b => (hMU b).exists_quasicoherentData
  choose prF hprF using fun p : Σ b : ULift.{u} Bool, (D b.down).I =>
    @exFpImg X M (cond p.1.down U1 U0) ((D p.1.down).X p.2)
      ((D p.1.down).presentation p.2) ((hD p.1.down).isFinite_presentation p.2)
  have htop := cov2Le hcov (fun b => (D b).I) (fun b => (D b).X)
    (fun b => (Opens.coversTop_iff _ ((D b).X)).mp (D b).coversTop)
  exact { exists_quasicoherentData :=
    ⟨{ I := Σ b : ULift.{u} Bool, (D b.down).I
       X := fun p => (cond p.1.down U1 U0).ι ''ᵁ ((D p.1.down).X p.2)
       coversTop := (Opens.coversTop_iff _ _).mpr (le_antisymm le_top htop)
       presentation := prF },
     { isFinite_presentation := hprF }⟩ }
lemma pidFpOfFin {R : Type u} [CommRing R] [IsNoetherianRing R] (N : (Spec (cOf R)).Modules)
    (hIso : IsIso (@fTG (cOf R) N))
    (hFin : Module.Finite R ((mSS.obj N).presheaf.obj (op ⊤))) :
    N.IsFinitePresentation := by
  let RC := cOf R
  let P : ModuleCat.{u} RC := (mSS.obj N).presheaf.obj (op ⊤)
  have hFinP : Module.Finite RC P := hFin
  obtain ⟨sFin, hsFin⟩ := Module.Finite.fg_top (R := RC) (M := P)
  let s : Set P := (sFin : Set P)
  have : Finite s := sFin.finite_toSet
  have hNoeth : IsNoetherian RC (s →₀ RC) := inferInstance
  obtain ⟨tFin, htFin⟩ := hNoeth.noetherian
    (LinearMap.ker (Finsupp.linearCombination RC ((↑) : s → P)))
  let t : Set (s →₀ RC) := (tFin : Set (s →₀ RC))
  have : Finite t := tFin.finite_toSet
  have hTilde : (tilde P).IsFinitePresentation :=
    isFp_of_pres (presentationTilde.{u} P s hsFin t htFin)
      { isFiniteType_generators := ⟨sFin.finite_toSet⟩
        isFiniteType_relations := ⟨tFin.finite_toSet⟩ }
  exact (iFP (Spec RC).ringCatSheaf).prop_of_iso (@asIso _ _ _ _ (@fTG (cOf R) N) hIso) hTilde
private def bdR {X : Scheme.{u}} (M : X.Modules) {W U : X.Opens} (h : W ≤ U)
    (t : M.val.obj (op U)) : M.val.obj (op W) :=
  (M.val.map (hLE h).op).hom t
private lemma bdCmp {X : Scheme.{u}} (M : X.Modules) {W₁ W₂ U : X.Opens}
    (h₁ : W₁ ≤ W₂) (h₂ : W₂ ≤ U) (t : M.val.obj (op U)) :
    bdR M h₁ (bdR M h₂ t) = bdR M (h₁.trans h₂) t :=
  (congrArg (fun ψ => (ModuleCat.Hom.hom ψ) t) (M.val.map_comp (hLE h₂).op (hLE h₁).op)).symm
private def bdS {X : Scheme.{u}} (M : X.Modules) (W : X.Opens)
    (r : X.ringCatSheaf.obj.obj (op W)) (v : M.val.obj (op W)) : M.val.obj (op W) :=
  r • v
private lemma bdS0 {X : Scheme.{u}} (M : X.Modules) (W : X.Opens)
    (v : M.val.obj (op W)) : bdS M W 0 v = 0 :=
  zero_smul (X.ringCatSheaf.obj.obj (op W)) v
private lemma bdSa {X : Scheme.{u}} (M : X.Modules) (W : X.Opens)
    (r₁ r₂ : X.ringCatSheaf.obj.obj (op W)) (v : M.val.obj (op W)) :
    bdS M W (r₁ + r₂) v = bdS M W r₁ v + bdS M W r₂ v :=
  add_smul r₁ r₂ v
private lemma bdSum {R : Type u} [CommRing R] (M : (Spec (cOf R)).Modules)
    {U₀ V : (Spec (cOf R)).Opens} (hVU : V ≤ U₀) {I : Type u} (g0 : I → M.val.obj (op U₀))
    {d d' : R} (hd : (bOp d : (Spec (cOf R)).Opens) ≤ V)
    (hle : (bOp d' : (Spec (cOf R)).Opens) ≤ bOp d)
    (c : I →₀ (Spec (cOf R)).ringCatSheaf.obj.obj (op (bOp d)))
    (t : M.val.obj (op V))
    (hc : ∑ l ∈ c.support, bdS M _ (c l) (bdR M (hd.trans hVU) (g0 l)) = bdR M hd t) :
    (c.mapRange (((Spec (cOf R)).ringCatSheaf.obj.map (hLE hle).op).hom) (map_zero _)).sum
      (fun l r => bdS M _ r (bdR M ((hle.trans hd).trans hVU) (g0 l))) =
      bdR M (hle.trans hd) t := by
  refine (Finsupp.sum_mapRange_index (fun l => bdS0 M (bOp d')
      (bdR M ((hle.trans hd).trans hVU) (g0 l)))).trans ?_
  let mL := (M.val.map (hLE hle).op).hom
  have happ : ∑ l ∈ c.support,
      mL (bdS M _ (c l) (bdR M (hd.trans hVU) (g0 l))) = mL (bdR M hd t) :=
    (map_sum mL _ c.support).symm.trans (congrArg mL hc)
  refine (Finset.sum_congr rfl fun l _ => ?_).trans (happ.trans (bdCmp M hle hd t))
  exact (congrArg (bdS M _ _) (bdCmp M hle (hd.trans hVU) (g0 l)).symm).trans
    (M.val.map_smul (hLE hle).op (c l) _).symm
private def lSpSb {R : Type u} [CommRing R]
    (M : (Spec (cOf R)).Modules) (U₀ : (Spec (cOf R)).Opens)
    {I : Type u} (g0 : I → M.val.obj (op U₀)) (V : (Over U₀)ᵒᵖ) :
    Submodule (((Spec (cOf R)).ringCatSheaf.over U₀).obj.obj V) ((M.over U₀).val.obj V) where
  carrier := {t | ∀ z ∈ V.unop.left, ∃ (d : R) (hd : (bOp d : (Spec (cOf R)).Opens) ≤ V.unop.left),
      z ∈ bOp d ∧
      ∃ coeff : I →₀ (Spec (cOf R)).ringCatSheaf.obj.obj (op (bOp d)), ∑ l ∈ coeff.support,
          bdS M _ (coeff l) (bdR M (hd.trans (leOfHom V.unop.hom)) (g0 l)) =
          bdR M hd t}
  zero_mem' z hz := by
    obtain ⟨_, ⟨_, ⟨d, rfl⟩, rfl⟩, hzd, hd⟩ := bBs.exists_subset_of_mem_open hz V.unop.left.2
    exact ⟨d, hd, hzd, 0, by rw [Finsupp.support_zero, Finset.sum_empty]; exact (map_zero _).symm⟩
  add_mem' {t₁ t₂} h₁ h₂ z hz := by
    classical
    obtain ⟨d₁, hd₁, hzd₁, c₁, hc₁⟩ := h₁ z hz
    obtain ⟨d₂, hd₂, hzd₂, c₂, hc₂⟩ := h₂ z hz
    have h1 : (bOp (d₁ * d₂) : (Spec (cOf R)).Opens) ≤
        bOp d₁ := (PrimeSpectrum.basicOpen_mul d₁ d₂).le.trans ilL
    have h2 : (bOp (d₁ * d₂) : (Spec (cOf R)).Opens) ≤
        bOp d₂ := (PrimeSpectrum.basicOpen_mul d₁ d₂).le.trans ilR
    let c₁' := c₁.mapRange (((Spec (cOf R)).ringCatSheaf.obj.map (hLE h1).op).hom) (map_zero _)
    let c₂' := c₂.mapRange (((Spec (cOf R)).ringCatSheaf.obj.map (hLE h2).op).hom) (map_zero _)
    refine ⟨d₁ * d₂, h1.trans hd₁,
      (PrimeSpectrum.basicOpen_mul d₁ d₂).symm ▸ ⟨hzd₁, hzd₂⟩, c₁' + c₂', ?_⟩
    exact (Finsupp.sum_add_index' (f := c₁') (g := c₂') (h := fun l r => bdS M (bOp (d₁ * d₂)) r
          (bdR M ((h1.trans hd₁).trans (leOfHom V.unop.hom)) (g0 l)))
        (fun l => bdS0 M (bOp (d₁ * d₂)) _)
        (fun l r₁ r₂ => bdSa M (bOp (d₁ * d₂)) r₁ r₂ _)).trans
      ((congrArg₂ (· + ·) (bdSum M (leOfHom V.unop.hom) g0 hd₁ h1 c₁ t₁ hc₁)
        (bdSum M (leOfHom V.unop.hom) g0 hd₂ h2 c₂ t₂ hc₂)).trans
        (map_add _ t₁ t₂).symm)
  smul_mem' r {t} ht z hz := by
    obtain ⟨d, hd, hzd, c, hc⟩ := ht z hz
    let rd : (Spec (cOf R)).ringCatSheaf.obj.obj (op (bOp d)) :=
      ((Spec (cOf R)).ringCatSheaf.obj.map (hLE hd).op).hom r
    let rc := c.mapRange (fun s => rd * s) (mul_zero rd)
    refine ⟨d, hd, hzd, rc, (Finsupp.sum_mapRange_index (h := fun l s => bdS M (bOp d) s
        (bdR M (hd.trans (leOfHom V.unop.hom)) (g0 l)))
      (fun _ => bdS0 M (bOp d) _)).trans ?_⟩
    have h1 : ∑ l ∈ c.support, bdS M _ (rd * c l) (bdR M (hd.trans (leOfHom V.unop.hom)) (g0 l)) =
        bdS M _ rd (∑ l ∈ c.support,
          bdS M _ (c l) (bdR M (hd.trans (leOfHom V.unop.hom)) (g0 l))) := by
      change _ = rd • _; rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_smul rd _ _
    exact h1.trans ((congrArg (bdS M _ rd) hc).trans (M.val.map_smul (hLE hd).op r t).symm)
private def sbMP {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {S : Sheaf J RingCat.{u}} (M' : SheafOfModules.{u} S)
    (sp : ∀ V : Cᵒᵖ, Submodule (S.obj.obj V) (M'.val.obj V))
    (hres : ∀ {V₁ V₂ : Cᵒᵖ} (i : V₁ ⟶ V₂) {t : M'.val.obj V₁},
      t ∈ sp V₁ → (M'.val.map i).hom t ∈ sp V₂) : PresheafOfModules.{u} S.obj where
  obj V := mOf (S.obj.obj V) (sp V)
  map {V₁ V₂} i := mHm (X := mOf (S.obj.obj V₁) (sp V₁))
    (Y := (rSc (S.obj.map i).hom).obj (mOf (S.obj.obj V₂) (sp V₂)))
    { toFun := fun a => (⟨(M'.val.map i).hom a.1, hres i a.2⟩ : sp V₂)
      map_add' := fun a b => sEt (map_add (M'.val.map i).hom a.1 b.1)
      map_smul' := fun r a => sEt (map_smul (M'.val.map i).hom r a.1) }
  map_id V := mEx (lEx fun a => sEt
    (congrArg (fun ψ => (ModuleCat.Hom.hom ψ) a.1) (M'.val.map_id V)))
  map_comp i j := mEx (lEx fun a => sEt
    (congrArg (fun ψ => (ModuleCat.Hom.hom ψ) a.1) (M'.val.map_comp i j)))
private lemma lSpI {R : Type u} [CommRing R]
    (M : (Spec (cOf R)).Modules) (U₀ : (Spec (cOf R)).Opens)
    {I : Type u} (g0 : I → M.val.obj (op U₀))
    (hres : ∀ {V₁ V₂ : (Over U₀)ᵒᵖ} (i : V₁ ⟶ V₂) {t : ((M.over U₀).val.obj V₁)},
      t ∈ lSpSb M U₀ g0 V₁ → ((M.over U₀).val.map i).hom t ∈ lSpSb M U₀ g0 V₂) :
    Presheaf.IsSheaf ((Opens.grothendieckTopology (Spec (cOf R))).over U₀)
      (sbMP (M.over U₀) (lSpSb M U₀ g0) hres).presheaf := by
  let M' := M.over U₀
  let spanSub := lSpSb M U₀ g0
  let subVal := sbMP M' spanSub hres
  rw [Presheaf.isSheaf_iff_isLimit]; intro V S hS
  have hlimM := Classical.choice ((Presheaf.isSheaf_iff_isLimit _ _).mp M'.isSheaf S hS)
  let mkCone (s : Cone (S.arrows.diagram.op ⋙ subVal.presheaf)) :
      Cone (S.arrows.diagram.op ⋙ M'.val.presheaf) :=
    { pt := s.pt
      π :=
        { app := fun W => s.π.app W ≫
            AddCommGrpCat.ofHom (spanSub (op W.unop.obj.left)).subtype.toAddMonoidHom
          naturality := fun {W₁ W₂} k => by
            ext u : 2; exact congrArg Subtype.val
              (congrArg (fun ψ => (AddCommGrpCat.Hom.hom ψ) u) (s.π.naturality k)) } }
  exact ⟨{
    lift := fun s => AddCommGrpCat.ofHom
      { toFun := fun g =>
          let sM := mkCone s
          let gl : M'.val.obj (op V) := (hlimM.lift sM).hom g
          ⟨gl, fun z hz => by
            have hcov : Sieve.overEquiv V S ∈ Opens.grothendieckTopology _ V.left := hS
            obtain ⟨W, hWV, hmemS, hzW⟩ := hcov z hz
            let arrW : S.arrows.category :=
              ⟨Over.mk (Over.homMk hWV rfl : Over.mk (hWV ≫ V.hom) ⟶ V),
                (Sieve.overEquiv_iff _ _).mp hmemS⟩
            obtain ⟨d, hd, hzd, c, hc⟩ := ((s.π.app (op arrW)).hom g).2 z hzW
            refine ⟨d, hd.trans (leOfHom hWV), hzd, c, hc.trans ?_⟩
            have hfac : bdR M (leOfHom hWV) gl = ((s.π.app (op arrW)).hom g).1 :=
              congrArg (fun ψ => (AddCommGrpCat.Hom.hom ψ) g) (hlimM.fac sM (op arrW))
            exact (congrArg (bdR M hd) hfac.symm).trans (bdCmp M hd (leOfHom hWV) gl)⟩
        map_zero' := sEt (map_zero _)
        map_add' := fun g₁ g₂ => sEt (map_add _ g₁ g₂) }
    fac := fun s W => by
      apply AddCommGrpCat.ext; intro g; apply sEt
      exact congrArg (fun ψ => (AddCommGrpCat.Hom.hom ψ) g) (hlimM.fac (mkCone s) W)
    uniq := fun s m hm => by
      apply AddCommGrpCat.ext; intro g; apply sEt
      refine congrArg (fun ψ => (AddCommGrpCat.Hom.hom ψ) g) (hlimM.uniq (mkCone s)
          (m ≫ AddCommGrpCat.ofHom (spanSub (op V)).subtype.toAddMonoidHom) fun W => ?_)
      apply AddCommGrpCat.ext; intro u
      exact congrArg Subtype.val (congrArg (fun ψ => (AddCommGrpCat.Hom.hom ψ) u) (hm W)) }⟩
private def sRd {R : Type u} [CommRing R] (d : R) (r : R) :
    (Spec (cOf R)).ringCatSheaf.obj.obj (op (bOp d)) :=
  @algebraMap R ((Spec.structureSheaf R).obj.obj (op (bOp d))) _ _
    (StructureSheaf.openAlgebra R (op (bOp d))) r
private lemma sRdM {R : Type u} [CommRing R] (d u v : R) :
    sRd d (u * v) = sRd d u * sRd d v := by
  let Sd := (Spec.structureSheaf R).obj.obj (op (bOp d))
  let _ : Algebra R Sd := StructureSheaf.openAlgebra R (op (bOp d))
  exact map_mul (algebraMap R Sd) u v
private lemma clrDen {R : Type u} [CommRing R] (d : R)
    (cl : (Spec (cOf R)).ringCatSheaf.obj.obj (op (bOp d))) :
    ∃ (a : R) (n : ℕ), sRd d (d ^ n) * cl = sRd d a := by
  let Sd := (Spec.structureSheaf R).obj.obj (op (bOp d))
  let _ : Algebra R Sd := StructureSheaf.openAlgebra R (op (bOp d))
  have : IsLocalization.Away d Sd := StructureSheaf.IsLocalization.to_basicOpen R d
  let cs : Sd := cl
  obtain ⟨n, a, hsp⟩ := IsLocalization.Away.surj (S := Sd) d cs
  exact ⟨a, n, (mul_comm (algebraMap R Sd (d ^ n)) cs).trans
    ((congrArg (cs * ·) (map_pow (algebraMap R Sd) d n)).trans hsp)⟩
private lemma clr1 {R : Type u} [CommRing R] (P : ModuleCat.{u} (cOf R)) {bx d : R}
    (hd : (bOp d : (Spec (cOf R)).Opens) ≤ bOp bx)
    (cl : (Spec (cOf R)).ringCatSheaf.obj.obj (op (bOp d)))
    (sec : (tilde P).val.obj (op (bOp bx)))
    (p0 : P) (s0 : sPw (bx : cOf R))
    [IsLocalizedModule (sPw (bx : cOf R)) (tOp P (bOp bx)).hom]
    (hp0 : lMk (tOp P (bOp bx)).hom p0 s0 = sec)
    (r_l : R) (n2 : ℕ) (hrl : r_l * (s0 : R) = d ^ n2) :
    ∃ (a_l : R) (n1 : ℕ), (tOp P (bOp d)).hom (((a_l * r_l : R) : cOf R) • p0) =
        bdS (tilde P) _ (sRd d (d ^ (n1 + n2))) (bdS (tilde P) _ cl (bdR (tilde P) hd sec)) := by
  let RC := cOf R
  let toD := tOp P (bOp d)
  let rSm (r : R) (v : (tilde P).val.obj (op (bOp d))) := bdS (tilde P) (bOp d) (sRd d r) v
  have hmc (u v) (w : (tilde P).val.obj (op (bOp d))) :
      bdS (tilde P) _ (u * v) w = bdS (tilde P) _ u (bdS (tilde P) _ v w) :=
    mul_smul u v w
  have hrMul (u v : R) (w) : rSm (u * v) w = rSm u (rSm v w) :=
    (congrArg (fun s => bdS (tilde P) _ s w) (sRdM d u v)).trans (hmc (sRd d u) (sRd d v) w)
  obtain ⟨a_l, n1, hca⟩ := clrDen d cl
  refine ⟨a_l, n1, ?_⟩
  have hmc0 : (s0 : RC) • lMk (tOp P (bOp bx)).hom p0 s0 = (tOp P (bOp bx)).hom p0 :=
    lCn (tOp P (bOp bx)).hom p0 s0
  have h1 : bdS (tilde P) (bOp bx) (sRd bx (s0 : R)) sec = (tOp P (bOp bx)).hom p0 :=
    (congrArg (bdS (tilde P) (bOp bx) (sRd bx (s0 : R))) hp0).symm.trans hmc0
  have hsec : rSm (s0 : R) (bdR (tilde P) hd sec) = toD.hom p0 :=
    ((tilde P).val.map_smul (hLE hd).op (sRd bx (s0 : R)) sec).symm.trans
      ((congrArg (bdR (tilde P) hd) h1).trans (congrArg (fun φ => (ModuleCat.Hom.hom φ) p0)
          (tOR P (bOp bx) (bOp d) (hLE hd))))
  have hmr : ∀ x y z : (Spec RC).ringCatSheaf.obj.obj (op (bOp d)),
      x * y * z = x * z * y := by
    let Sd := (Spec.structureSheaf R).obj.obj (op (bOp d))
    exact fun (x : Sd) (y : Sd) (z : Sd) => mul_right_comm x y z
  have heq : sRd d (d ^ (n1 + n2)) * cl = sRd d a_l * sRd d (d ^ n2) :=
    (congrArg (· * cl) ((congrArg (sRd d) (pow_add d n1 n2)).trans
      (sRdM d (d ^ n1) (d ^ n2)))).trans
      ((hmr (sRd d (d ^ n1)) (sRd d (d ^ n2)) cl).trans (congrArg (· * sRd d (d ^ n2)) hca))
  have hlhs : rSm (d ^ (n1 + n2)) (bdS (tilde P) _ cl (bdR (tilde P) hd sec)) =
      rSm a_l (rSm (d ^ n2) (bdR (tilde P) hd sec)) :=
    (hmc (sRd d (d ^ (n1 + n2))) cl _).symm.trans
      ((congrArg (fun u => bdS (tilde P) _ u _) heq).trans (hmc (sRd d a_l) (sRd d (d ^ n2)) _))
  exact (toD.hom.map_smul (a_l * r_l : RC) p0).trans
    (((hrMul a_l r_l (toD.hom p0)).trans (congrArg (rSm a_l) ((congrArg (rSm r_l) hsec.symm).trans
        ((hrMul r_l (s0 : R) (bdR (tilde P) hd sec)).symm.trans
          (congrArg (fun r => rSm r (bdR (tilde P) hd sec)) hrl))))).trans hlhs.symm)
private lemma clrS {R : Type u} [CommRing R]
    (P : ModuleCat.{u} (cOf R)) (K : Submodule R P) {I : Type u}
    {bx d : R}
    (hd : (bOp d : (Spec (cOf R)).Opens) ≤ bOp bx)
    [IsLocalizedModule (sPw (bx : cOf R)) (tOp P (bOp bx)).hom]
    [IsLocalizedModule (sPw (d : cOf R)) (tOp P (bOp d)).hom]
    (sec : I → (tilde P).val.obj (op (bOp bx)))
    (pn : I → P) (sn : I → sPw (bx : cOf R))
    (hpnK : ∀ l, pn l ∈ K)
    (hpn : ∀ l, lMk (tOp P (bOp bx)).hom (pn l) (sn l) = sec l)
    (coeff : I →₀ (Spec (cOf R)).ringCatSheaf.obj.obj (op (bOp d)))
    (m : P)
    (hcoeff : ∑ l ∈ coeff.support, bdS (tilde P) _ (coeff l) (bdR (tilde P) hd (sec l)) =
      (tOp P (bOp d)).hom m) :
    ∃ M : ℕ, (d ^ M : R) • m ∈ K := by
  classical
  let RC := cOf R
  have hb_inv : ∀ s : sPw (bx : RC), ∃ (r : R) (k : ℕ), r * (s : R) = d ^ k := by
    rintro ⟨_, e, rfl⟩
    have hle : Ideal.span {d} ≤ (Ideal.span {bx}).radical := by
      rw [← zSb]; intro q hq; change Ideal.span {d} ≤ q.asIdeal
      rw [Ideal.span_singleton_le_iff_mem]
      by_contra hqd; exact (hd hqd) (hq (Ideal.subset_span rfl))
    obtain ⟨k0, hk0⟩ := hle (Ideal.subset_span rfl)
    obtain ⟨r0, hr0⟩ := Ideal.mem_span_singleton.mp hk0
    exact ⟨r0 ^ e, k0 * e, by
      change r0 ^ e * bx ^ e = d ^ (k0 * e); rw [← mul_pow, mul_comm r0, ← hr0, pow_mul]⟩
  let toD := tOp P (bOp d)
  let rSm (r : R) (v : (tilde P).val.obj (op (bOp d))) := bdS (tilde P) (bOp d) (sRd d r) v
  have hrMul (u v : R) (w) : rSm (u * v) w = rSm u (rSm v w) :=
    (congrArg (fun s => bdS (tilde P) _ s w) (sRdM d u v)).trans (mul_smul (sRd d u) (sRd d v) w)
  have hterm : ∀ l : I, ∃ (N : ℕ) (k0 : P), k0 ∈ K ∧
      toD.hom k0 = rSm (d ^ N) (bdS (tilde P) _ (coeff l) (bdR (tilde P) hd (sec l))) :=
    fun l => by
      obtain ⟨r_l, n2, hrl⟩ := hb_inv (sn l)
      obtain ⟨a_l, n1, heq⟩ := clr1 P hd (coeff l) (sec l) (pn l) (sn l) (hpn l) r_l n2 hrl
      exact ⟨n1 + n2, (a_l * r_l : R) • pn l, K.smul_mem (a_l * r_l) (hpnK l), heq⟩
  choose Nt kt hktK hkt using hterm
  let Ntot : ℕ := coeff.support.sup Nt
  let k0 : P := ∑ l ∈ coeff.support, (d ^ (Ntot - Nt l) : R) • kt l
  have hk0eq : toD.hom k0 = toD.hom ((d ^ Ntot : RC) • m) := by
    have h1 : toD.hom k0 = ∑ l ∈ coeff.support,
        rSm (d ^ Ntot) (bdS (tilde P) _ (coeff l) (bdR (tilde P) hd (sec l))) :=
      (map_sum toD.hom _ _).trans (Finset.sum_congr rfl fun l hl =>
        (toD.hom.map_smul (d ^ (Ntot - Nt l) : RC) (kt l)).trans
          ((congrArg (rSm (d ^ (Ntot - Nt l))) (hkt l)).trans
            ((hrMul (d ^ (Ntot - Nt l)) (d ^ Nt l) _).symm.trans
              (congrArg (fun r : R => rSm r _) ((pow_add d _ _).symm.trans
                (congrArg (d ^ ·) (Nat.sub_add_cancel (Finset.le_sup hl))))))))
    have h2 : toD.hom ((d ^ Ntot : RC) • m) = ∑ l ∈ coeff.support,
        rSm (d ^ Ntot) (bdS (tilde P) _ (coeff l) (bdR (tilde P) hd (sec l))) :=
      (toD.hom.map_smul (d ^ Ntot : RC) m).trans
        ((congrArg (rSm (d ^ Ntot)) hcoeff.symm).trans (Finset.smul_sum (r := sRd d (d ^ Ntot))))
    exact h1.trans h2.symm
  obtain ⟨⟨_, n3, rfl⟩, hn3⟩ := (IsLocalizedModule.eq_iff_exists (sPw (d : RC)) toD.hom).mp hk0eq
  have hkn : (d ^ n3 : R) • k0 = (d ^ (n3 + Ntot) : R) • m := by
    rw [pow_add, mul_smul]; exact hn3
  exact ⟨n3 + Ntot, hkn ▸ K.smul_mem (d ^ n3) (K.sum_mem fun l _ => K.smul_mem _ (hktK l))⟩
private lemma lSpR {R : Type u} [CommRing R]
    (M : (Spec (cOf R)).Modules) (U₀ : (Spec (cOf R)).Opens)
    {I : Type u} (g0 : I → M.val.obj (op U₀))
    {V₁ V₂ : (Over U₀)ᵒᵖ} (i : V₁ ⟶ V₂) {t : (M.over U₀).val.obj V₁}
    (ht : t ∈ lSpSb M U₀ g0 V₁) :
    ((M.over U₀).val.map i).hom t ∈ lSpSb M U₀ g0 V₂ := fun z hz => by
  obtain ⟨d, hd, hzd, c, hc⟩ := ht z ((leOfHom i.unop.left) hz)
  obtain ⟨_, ⟨_, ⟨d', rfl⟩, rfl⟩, hzd', hd'⟩ := bBs.exists_subset_of_mem_open
      (show z ∈ (bOp d ⊓ V₂.unop.left :
        (Spec (cOf R)).Opens) from ⟨hzd, hz⟩)
      (bOp d ⊓ V₂.unop.left).2
  have h1 : (bOp d' : (Spec (cOf R)).Opens) ≤ bOp d :=
    (show (bOp d' : (Spec (cOf R)).Opens) ≤ _ from hd').trans
      ilL
  have h2 : (bOp d' : (Spec (cOf R)).Opens) ≤ V₂.unop.left :=
    (show (bOp d' : (Spec (cOf R)).Opens) ≤ _ from hd').trans
      ilR
  exact ⟨d', h2, hzd',
    c.mapRange (((Spec (cOf R)).ringCatSheaf.obj.map (hLE h1).op).hom) (map_zero _),
    (bdSum M (leOfHom V₁.unop.hom) g0 hd h1 c t hc).trans
      (bdCmp M h2 (leOfHom i.unop.left) t).symm⟩
private lemma lSpG {R : Type u} [CommRing R]
    (M : (Spec (cOf R)).Modules) (U₀ : (Spec (cOf R)).Opens)
    {I : Type u} (g0 : I → M.val.obj (op U₀)) (l : I) :
    g0 l ∈ lSpSb M U₀ g0 (op (Over.mk (𝟙 U₀))) := fun z hz => by
  classical
  obtain ⟨_, ⟨_, ⟨d, rfl⟩, rfl⟩, hzd, hd⟩ := bBs.exists_subset_of_mem_open hz U₀.2
  let r1 : (Spec (cOf R)).ringCatSheaf.obj.obj (op (bOp d)) := 1
  exact ⟨d, hd, hzd, Finsupp.single l r1, (Finsupp.sum_single_index (a := l) (b := r1)
      (h := fun l' r => bdS M (bOp d) r (bdR M (hd.trans (leOfHom (𝟙 U₀))) (g0 l')))
      (bdS0 M (bOp d) _)).trans (one_smul _ _)⟩
private lemma isIso_of_app_bij {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {S : Sheaf J RingCat.{u}} {M N : SheafOfModules.{u} S} (φ : M ⟶ N)
    (hb : ∀ U, fBj (φ.val.app U).hom) : IsIso φ := by
  let invA : ∀ U, N.val.obj U ⟶ M.val.obj U := fun U =>
    (LinearEquiv.ofBijective (φ.val.app U).hom (hb U)).symm.toModuleIso.hom
  have hl : ∀ U x, (invA U).hom ((φ.val.app U).hom x) = x := fun U x =>
    (LinearEquiv.ofBijective (φ.val.app U).hom (hb U)).symm_apply_apply x
  have hr : ∀ U y, (φ.val.app U).hom ((invA U).hom y) = y := fun U y =>
    (LinearEquiv.ofBijective (φ.val.app U).hom (hb U)).apply_symm_apply y
  exact ⟨⟨{ val :=
    { app := invA
      naturality := fun {U V} i => mEx (lEx fun y => (hb V).1
        ((hr V _).trans ((congrArg (fun ψ => (ModuleCat.Hom.hom ψ) ((invA U).hom y))
          (φ.val.naturality i)).trans (congrArg (N.val.map i).hom (hr U y))).symm)) } },
    sEx (pEx (funext fun U => mEx (lEx (hl U)))),
    sEx (pEx (funext fun U => mEx (lEx (hr U))))⟩⟩
private lemma mnAp {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {S : Sheaf J RingCat.{u}} {A B : SheafOfModules.{u} S} (ι : A ⟶ B)
    (hinj : ∀ V, fIn (ι.val.app V).hom) : Mono ι :=
  ⟨fun _ _ hg => sEx (pEx (funext fun V => mEx (lEx fun z => hinj V
      (congrArg (fun ψ : _ ⟶ B => (ψ.val.app V).hom z) hg))))⟩
private lemma mkSb {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {S : Sheaf J RingCat.{u}} (M' : SheafOfModules.{u} S)
    (sp : ∀ V : Cᵒᵖ, Submodule (S.obj.obj V) (M'.val.obj V))
    (hres : ∀ {V₁ V₂ : Cᵒᵖ} (i : V₁ ⟶ V₂) {t : M'.val.obj V₁},
      t ∈ sp V₁ → (M'.val.map i).hom t ∈ sp V₂)
    (hsh : Presheaf.IsSheaf J (sbMP M' sp hres).presheaf)
    (V₀ : Cᵒᵖ) (e : ∀ V : Cᵒᵖ, V₀ ⟶ V)
    (he : ∀ {V₁ V₂ : Cᵒᵖ} (k : V₁ ⟶ V₂), e V₁ ≫ k = e V₂)
    {I : Type u} (g0 : I → M'.val.obj V₀) (hg0 : ∀ l, g0 l ∈ sp V₀) :
    ∃ (subSh : SheafOfModules.{u} S) (ι : subSh ⟶ M') (s : I → subSh.sections), Mono ι ∧
      (∀ l V, (ι.val.app V).hom ((s l).val V) = (M'.val.map (e V)).hom (g0 l)) ∧
      (∀ V (a : subSh.val.obj V), (ι.val.app V).hom a ∈ sp V) := by
  let subSh : SheafOfModules.{u} S := { val := sbMP M' sp hres, isSheaf := hsh }
  let ι : subSh ⟶ M' :=
    { val := { app := fun V => mHm (X := subSh.val.obj V) (Y := M'.val.obj V)
                 (sp V).subtype
               naturality := fun _ => rfl } }
  exact ⟨subSh, ι, fun l =>
    { val := fun V => ⟨(M'.val.map (e V)).hom (g0 l), hres (e V) (hg0 l)⟩
      property := fun {V₁ V₂} k => sEt
        ((congrArg (fun ψ => (ModuleCat.Hom.hom ψ) (g0 l)) (M'.val.map_comp (e V₁) k)).symm.trans
          (congrArg (fun φ : V₀ ⟶ V₂ => ((M'.val.map φ).hom (g0 l) : M'.val.obj V₂)) (he k))) },
    mnAp ι fun _ _ _ h => sEt h,
    fun _ _ => rfl, fun _ a => a.2⟩
private lemma exLS {R : Type u} [CommRing R]
    (M : (Spec (cOf R)).Modules) (U₀ : (Spec (cOf R)).Opens)
    {I : Type u} (g0 : I → M.val.obj (op U₀)) :
    ∃ (subSh : SheafOfModules (((Spec (cOf R)).ringCatSheaf).over U₀))
      (ιSub : subSh ⟶ M.over U₀) (sSub : I → subSh.sections),
      Mono ιSub ∧
      (∀ (l : I) (V : (Over U₀)ᵒᵖ), (ιSub.val.app V).hom ((sSub l).val V) =
        ((M.over U₀).val.map (Over.homMk V.unop.hom : V.unop ⟶ Over.mk (𝟙 U₀)).op).hom (g0 l)) ∧
      (∀ (V : (Over U₀)ᵒᵖ) (a : subSh.val.obj V), (ιSub.val.app V).hom a ∈ lSpSb M U₀ g0 V) :=
  mkSb (M.over U₀) (lSpSb M U₀ g0) (fun {_ _} i {_} ht => lSpR M U₀ g0 i ht) (lSpI M U₀ g0 _)
    (op (Over.mk (𝟙 U₀)))
    (fun V => (Over.homMk V.unop.hom : V.unop ⟶ Over.mk (𝟙 U₀)).op)
    (fun {_ _} _ => Quiver.Hom.unop_inj (Over.OverMorphism.ext (Subsingleton.elim _ _)))
    g0 (lSpG M U₀ g0)
private lemma exLocGen {R : Type u} [CommRing R]
    (M : (Spec (cOf R)).Modules) (U₀ : (Spec (cOf R)).Opens)
    (gen : (M.over U₀).GeneratingSections) {W : (Spec (cOf R)).Opens} (hW : W ≤ U₀)
    (mU : M.val.obj (op W)) (y : PrimeSpectrum R) (hy : y ∈ W) :
    ∃ (d : R) (hd : (bOp d : (Spec (cOf R)).Opens) ≤ W), y ∈ bOp d ∧
      ∃ coeff : gen.I →₀ (Spec (cOf R)).ringCatSheaf.obj.obj (op (bOp d)), ∑ l ∈ coeff.support,
          bdS M _ (coeff l) (bdR M (hd.trans hW)
            ((gen.s l).val (op (Over.mk (𝟙 U₀))))) = bdR M hd mU := by
  obtain ⟨subSh, ιSub, sSub, hmono, hs, hmem⟩ :=
    exLS M U₀ (fun l => (gen.s l).val (op (Over.mk (𝟙 U₀))))
  have hfac_π : subSh.freeHomEquiv.symm sSub ≫ ιSub = gen.π :=
    (SheafOfModules.freeHomEquiv_symm_comp _ _).trans (congrArg (M.over U₀).freeHomEquiv.symm
      (funext fun l => sEt (funext fun V => (hs l V).trans
        ((gen.s l).2 (Over.homMk V.unop.hom : V.unop ⟶ Over.mk (𝟙 U₀)).op))))
  have hEpi : Epi (subSh.freeHomEquiv.symm sSub ≫ ιSub) := hfac_π.symm ▸ gen.epi
  have : Epi ιSub := @epi_of_epi _ _ _ _ _ (subSh.freeHomEquiv.symm sSub) ιSub hEpi
  have : IsIso ιSub := isIso_of_mono_of_epi ιSub
  let VW := op (Over.mk (hLE hW))
  let a := ((asIso ιSub).inv.val.app VW).hom mU
  have ha : (ιSub.val.app VW).hom a = mU :=
    congrArg (fun ψ => (SheafOfModules.Hom.val ψ |>.app VW).hom mU) (asIso ιSub).inv_hom_id
  exact ha ▸ hmem VW a y hy
private lemma spec_tilde_finite_of_fp {R : Type u} [CommRing R]
    (P : ModuleCat.{u} (cOf R)) (htp : (tilde P).IsFinitePresentation) :
    Module.Finite R P := by
  let RC := cOf R
  have hlocR : ∀ a : R, IsLocalizedModule (sPw (a : RC)) (tOp P (bOp a)).hom := fun a =>
    IsLocalizedModule.of_linearEquiv (sPw (a : RC)) (StructureSheaf.toOpenₗ RC P (bOp a))
      ((tilde.modulesSpecToSheafIso P).app _).toLinearEquiv.symm
  obtain ⟨σ, hσ⟩ :=
    @SheafOfModules.IsFiniteType.exists_localGeneratorsData.{u} _ _ _ _ _ _ (tilde P)
      (@SheafOfModules.instIsFiniteTypeOfIsFinitePresentation _ _ _ _ _ _ (tilde P) htp)
  have hloc : ∀ x : PrimeSpectrum R, ∃ (b : R) (i : σ.I) (hb : (bOp b : (Spec RC).Opens) ≤ σ.X i),
        x ∈ bOp b := fun x => by
    have hsup := (Opens.coversTop_iff _ σ.X).mp σ.coversTop
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ i, σ.X i from hsup.symm ▸ trivial)
    obtain ⟨_, ⟨_, ⟨b, rfl⟩, rfl⟩, hxb, hbi⟩ := bBs.exists_subset_of_mem_open hxi (σ.X i).2
    exact ⟨b, i, hbi, hxb⟩
  choose b idx hble hxb using hloc
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun x : PrimeSpectrum R => (bOp (b x) : Set (PrimeSpectrum R)))
    (fun x => (bOp (b x)).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hxb x⟩)
  let genType (x : PrimeSpectrum R) := (σ.generators (idx x)).I
  have hgenFin : ∀ x, Finite (genType x) := fun x => (hσ.isFiniteType (idx x)).finite
  let genTop (x : PrimeSpectrum R) (l : genType x) : (tilde P).val.obj (op (σ.X (idx x))) :=
    ((σ.generators (idx x)).s l).val (op (Over.mk (𝟙 (σ.X (idx x)))))
  let secAt (x : PrimeSpectrum R) (l : genType x) : (tilde P).val.obj (op (bOp (b x))) :=
    ((tilde P).val.map (hLE (hble x)).op).hom (genTop x l)
  have hlocP : ∀ x, IsLocalizedModule (sPw (b x : RC))
      (tOp P (bOp (b x))).hom := fun x => hlocR (b x)
  have hnum : ∀ (x : PrimeSpectrum R) (l : genType x), ∃ (p : P) (s : sPw (b x : RC)),
        lMk (tOp P (bOp (b x))).hom p s = secAt x l := fun x l => by
    obtain ⟨⟨p, s⟩, hps⟩ := lSj (sPw (b x : RC)) (tOp P (bOp (b x))).hom (secAt x l)
    exact ⟨p, s, hps⟩
  choose pnum snum hpnum using hnum
  let S : Set P := ⋃ x ∈ (F : Set (PrimeSpectrum R)), Set.range (pnum x)
  have hSfin : S.Finite := F.finite_toSet.biUnion fun x _ => Set.finite_range (pnum x)
  refine Module.Finite.of_fg_top ⟨hSfin.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset, eq_top_iff]; intro m _
  let K : Submodule R P := Submodule.span R S
  change m ∈ K
  have hpoint : ∀ y : PrimeSpectrum R, ∃ c : R, y ∈ bOp c ∧ c • m ∈ K := by
    intro y
    have hyu : y ∈ ⋃ x ∈ (F : Set (PrimeSpectrum R)),
        (bOp (b x) : Set (PrimeSpectrum R)) := hF (Set.mem_univ y)
    simp only [Set.mem_iUnion] at hyu; obtain ⟨x, hxF, hyx⟩ := hyu
    classical
    obtain ⟨d, hd, hyd, coeff, hcoeff0⟩ := exLocGen (tilde P) (σ.X (idx x))
      (σ.generators (idx x)) (hble x)
      ((tOp P (bOp (b x : RC))).hom m) y hyx
    have hcoeff : ∑ l ∈ coeff.support, bdS (tilde P) _ (coeff l) (bdR (tilde P) hd (secAt x l)) =
        (tOp P (bOp d)).hom m := by
      refine (Finset.sum_congr rfl fun l _ =>
        congrArg (bdS (tilde P) _ (coeff l))
          (bdCmp (tilde P) hd (hble x) (genTop x l))).trans (hcoeff0.trans ?_)
      exact congrArg (fun ψ => (ModuleCat.Hom.hom ψ) m) (tOR P (bOp (b x : RC)) (bOp d) (hLE hd))
    have := hlocP x; have := hlocR d
    obtain ⟨M, hM⟩ := clrS P K hd (secAt x) (pnum x) (snum x)
      (fun l => Submodule.subset_span (Set.mem_biUnion hxF ⟨l, rfl⟩)) (hpnum x) coeff m hcoeff
    exact ⟨d ^ M, fun hmem => hyd (y.isPrime.mem_of_pow_mem M hmem), hM⟩
  choose c hyc hcm using hpoint
  have hItop : Ideal.span (Set.range c) = (⊤ : Ideal R) := by
    by_contra hne
    obtain ⟨M, hMmax, hleM⟩ := Ideal.exists_le_maximal _ hne
    let y : PrimeSpectrum R := ⟨M, hMmax.isPrime⟩
    exact hyc y (hleM (Ideal.subset_span ⟨y, rfl⟩))
  have h1 : (1 : R) ∈ Ideal.span (Set.range c) := hItop.symm ▸ Submodule.mem_top
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at h1; obtain ⟨w, hw⟩ := h1
  have hm1 : m = (1 : R) • m := (one_smul R m).symm
  rw [hm1, ← hw, Finsupp.sum, Finset.sum_smul]
  exact K.sum_mem fun y _ => by rw [smul_eq_mul, mul_smul]; exact K.smul_mem (w y) (hcm y)
lemma finOfFp {R : Type u} [CommRing R]
    (N : (Spec (cOf R)).Modules) [hN : N.IsFinitePresentation] :
    IsIso (@fTG (cOf R) N) ∧
    Module.Finite R ((mSS.obj N).presheaf.obj (op ⊤)) := by
  have hIso : IsIso (@fTG (cOf R) N) := (isQuasicoherent_iff_isIso_fromTildeΓ N).mp
      (@SheafOfModules.instIsQuasicoherentOfIsFinitePresentation _ _ _ _ _ _ N hN)
  exact ⟨hIso, spec_tilde_finite_of_fp _ ((iFP (Spec (cOf R)).ringCatSheaf).prop_of_iso
      (@asIso _ _ _ _ (@fTG (cOf R) N) hIso).symm hN)⟩
lemma pidKer {R : Type u} [CommRing R] [IsNoetherianRing R]
    (hmono_app : ∀ {A B : (Spec (cOf R)).Modules} (g : A ⟶ B) [Mono g]
      (U : (Spec (cOf R)).Opens), fIn (g.val.app (op U)).hom)
    (hpid : ∀ U : (Spec (cOf R)).Opens, ∃ a : R, U = bOp a)
    {M₁ M₂ : (Spec (cOf R)).Modules} (f : M₁ ⟶ M₂)
    [M₁.IsFinitePresentation] [M₂.IsFinitePresentation] :
    (kernel f).IsFinitePresentation := by
  let RC := cOf R
  obtain ⟨hI1, hF1⟩ := finOfFp M₁
  obtain ⟨hI2, hF2⟩ := finOfFp M₂
  let P₁ : ModuleCat.{u} RC := (mSS.obj M₁).presheaf.obj (op ⊤)
  let P₂ : ModuleCat.{u} RC := (mSS.obj M₂).presheaf.obj (op ⊤)
  let f' : tilde P₁ ⟶ tilde P₂ := @fTG RC M₁ ≫ f ≫ inv (@fTG RC M₂)
  let φ : P₁ ⟶ P₂ := (tilde.isoTop P₁).hom ≫ (moduleSpecΓFunctor (R := RC)).map f' ≫
    (tilde.isoTop P₂).inv
  have hφ : (tilde.functor RC).map φ = f' := tMpCj f'
  let K : ModuleCat.{u} RC := kernel φ
  have hKfin : Module.Finite R K := by
    have : Module.Finite RC P₁ := hF1
    have : IsNoetherian RC P₁ := inferInstance
    exact Module.Finite.of_injective (kernel.ι φ).hom
      ((ModuleCat.mono_iff_injective (kernel.ι φ)).mp inferInstance)
  let ιT : tilde K ⟶ tilde P₁ := tilde.map (kernel.ι φ)
  have hcond : ιT ≫ f' = 0 := (congrArg (ιT ≫ ·) hφ.symm).trans
      (((tilde.functor (R := RC)).map_comp (kernel.ι φ) φ).symm.trans
        ((congrArg (tilde.functor (R := RC)).map (kernel.condition φ)).trans (tMp0 hpid K P₂)))
  let liftK : tilde K ⟶ kernel f' := kernel.lift f' ιT hcond
  have hbij : ∀ U : ((Spec RC).Opens)ᵒᵖ, fBj (liftK.val.app U).hom := fun U => by
    obtain ⟨a, ha⟩ := hpid U.unop
    let a' : RC := a
    have := tilde_loc K a; have := tilde_loc P₁ a; have := tilde_loc P₂ a
    suffices hb : fBj
        (liftK.val.app (op (bOp a'))).hom by
      have hU : U = op (bOp a') := congrArg op ha
      rw [hU]; exact hb
    have hinj_ι : fIn (ιT.val.app (op (bOp a'))).hom := by
      intro x y hxy; obtain ⟨⟨k₁, s₁⟩, rfl⟩ := lSj (sPw a') (tOp K (bOp a')).hom x
      obtain ⟨⟨k₂, s₂⟩, rfl⟩ := lSj (sPw a') (tOp K (bOp a')).hom y
      have hxy' : lMk (tOp P₁ (bOp a)).hom ((kernel.ι φ).hom k₁) s₁ = lMk (tOp P₁ (bOp a)).hom
            ((kernel.ι φ).hom k₂) s₂ :=
        ((tMkMp a' (kernel.ι φ) k₁ s₁).symm.trans hxy).trans (tMkMp a' (kernel.ι φ) k₂ s₂)
      obtain ⟨t, ht⟩ := (lEM (tOp P₁ (bOp a)).hom _ _ s₁ s₂).mp hxy'
      refine (lEM (tOp K (bOp a)).hom k₁ k₂ s₁ s₂).mpr ⟨t, ?_⟩
      exact ((ModuleCat.mono_iff_injective (kernel.ι φ)).mp inferInstance)
        (by change (kernel.ι φ).hom _ = (kernel.ι φ).hom _
            simpa only [map_smul, Submonoid.smul_def] using ht)
    refine ⟨fun x y hxy => hinj_ι (by
        have hcomp : liftK ≫ kernel.ι f' = ιT := kernel.lift_ι f' ιT hcond
        rw [← hcomp]; exact congrArg ((kernel.ι f').val.app _).hom hxy),
      fun z => ?_⟩
    let p1 := ((kernel.ι f').val.app (op (bOp a'))).hom z
    have hp1 : (f'.val.app (op (bOp a'))).hom p1 = 0 := by
      change ((kernel.ι f' ≫ f').val.app _).hom z = 0
      rw [kernel.condition]; rfl
    obtain ⟨⟨x₁, s₁⟩, hx₁⟩ := lSj (sPw a') (tOp P₁ (bOp a')).hom p1
    have hfx : lMk (tOp P₂ (bOp a')).hom (φ.hom x₁) s₁ = 0 := (tMkMp a' φ x₁ s₁).symm.trans
        ((congrArg (fun g : tilde P₁ ⟶ tilde P₂ => (g.val.app _).hom _) hφ).trans
          ((congrArg (f'.val.app _).hom hx₁).trans hp1))
    obtain ⟨t, ht⟩ := (lE0 (tOp P₂ (bOp a')).hom s₁).mp hfx
    have hker : φ.hom ((t : RC) • x₁) = 0 := (φ.hom.map_smul (t : RC) x₁).trans ht
    obtain ⟨k₀, hk₀⟩ := KernelFork.IsLimit.lift' (kernelIsKernel φ) (mHm (X := mOf RC RC) (Y := P₁)
        (LinearMap.toSpanSingleton RC (P₁ : Type u) ((t : RC) • x₁)))
      (by apply mEx; apply lEx; intro (r : RC)
          exact (φ.hom.map_smul r _).trans ((congrArg (r • ·) hker).trans (smul_zero r)))
    let kElem : K := k₀.hom (1 : RC)
    have hkElem : (kernel.ι φ).hom kElem = (t : RC) • x₁ :=
      (congrArg (fun ψ => (ModuleCat.Hom.hom ψ) (1 : RC)) hk₀).trans (one_smul RC _)
    let xK := lMk (tOp K (bOp a')).hom kElem (t * s₁)
    refine ⟨xK, ?_⟩
    have hmono : fIn ((kernel.ι f').val.app (op (bOp a'))).hom := hmono_app (kernel.ι f') (bOp a')
    apply hmono; change ((liftK ≫ kernel.ι f').val.app _).hom xK = p1
    rw [kernel.lift_ι, ← hx₁]
    exact (tMkMp a' (kernel.ι φ) kElem (t * s₁)).trans ((lEM (tOp P₁ (bOp a)).hom
        _ x₁ (t * s₁) s₁).mpr ⟨1, by
          rw [hkElem]; simp only [one_smul, Submonoid.smul_def, mul_smul]
          exact smul_comm (t : RC) (s₁ : RC) x₁⟩)
  have hIsoK : IsIso liftK := isIso_of_app_bij liftK hbij
  have hTK : (tilde K).IsFinitePresentation := by
    have : Module.Finite R ((mSS.obj (tilde K)).presheaf.obj (op ⊤)) :=
      Module.Finite.equiv (tilde.isoTop K).toLinearEquiv
    exact pidFpOfFin (tilde K)
      ((isQuasicoherent_iff_isIso_fromTildeΓ (tilde K)).mp inferInstance) this
  have : IsIso (@fTG RC M₁) := hI1
  have : IsIso (@fTG RC M₂) := hI2
  let eKer : kernel f' ≅ kernel f := kernel.mapIso f' f (asIso (@fTG RC M₁)) (asIso (@fTG RC M₂))
      (by dsimp [f']; rw [cAs, cAs, IsIso.inv_hom_id, cId])
  exact (iFP (Spec RC).ringCatSheaf).prop_of_iso (@asIso _ _ _ _ liftK hIsoK ≪≫ eKer) hTK
lemma pidCok {R : Type u} [CommRing R] [IsNoetherianRing R]
    {M₁ M₂ : (Spec (cOf R)).Modules} (f : M₁ ⟶ M₂)
    [M₁.IsFinitePresentation] [M₂.IsFinitePresentation] :
    (cokernel f).IsFinitePresentation := by
  let RC := cOf R
  obtain ⟨hI1, _⟩ := finOfFp M₁
  obtain ⟨hI2, hF2⟩ := finOfFp M₂
  let P₁ : ModuleCat.{u} RC := (mSS.obj M₁).presheaf.obj (op ⊤)
  let P₂ : ModuleCat.{u} RC := (mSS.obj M₂).presheaf.obj (op ⊤)
  let f' : tilde P₁ ⟶ tilde P₂ := @fTG RC M₁ ≫ f ≫ inv (@fTG RC M₂)
  let φ : P₁ ⟶ P₂ := (tilde.isoTop P₁).hom ≫ (moduleSpecΓFunctor (R := RC)).map f' ≫
    (tilde.isoTop P₂).inv
  have hφ : (tilde.functor RC).map φ = f' := tMpCj f'
  let Q : ModuleCat.{u} RC := cokernel φ
  have hQfin : Module.Finite R Q := by
    have : Module.Finite RC P₂ := hF2
    exact Module.Finite.of_surjective (cokernel.π φ).hom
      ((ModuleCat.epi_iff_surjective (cokernel.π φ)).mp inferInstance)
  have hTQ : (tilde Q).IsFinitePresentation := by
    have : Module.Finite R ((mSS.obj (tilde Q)).presheaf.obj (op ⊤)) :=
      Module.Finite.equiv (tilde.isoTop Q).toLinearEquiv
    exact pidFpOfFin (tilde Q)
      ((isQuasicoherent_iff_isIso_fromTildeΓ (tilde Q)).mp inferInstance) this
  have : (tilde.functor (R := RC)).IsLeftAdjoint := tilde.adjunction.isLeftAdjoint
  have : PreservesColimitsOfSize.{u, u} (tilde.functor (R := RC)) :=
    tilde.adjunction.leftAdjoint_preservesColimits
  let eCok : tilde Q ≅ cokernel f := PreservesCokernel.iso (tilde.functor (R := RC)) φ ≪≫
      cokernel.mapIso ((tilde.functor (R := RC)).map φ) f (@asIso _ _ _ _ (@fTG RC M₁) hI1)
        (@asIso _ _ _ _ (@fTG RC M₂) hI2)
        (by
          have : IsIso (@fTG RC M₂) := hI2
          have h2 : f' ≫ @fTG RC M₂ = @fTG RC M₁ ≫ f := by
            dsimp [f']; rw [cAs, cAs, IsIso.inv_hom_id, cId]
          exact (congrArg (· ≫ @fTG RC M₂) hφ).trans h2)
  exact (iFP (Spec RC).ringCatSheaf).prop_of_iso eCok hTQ
lemma pidExt
    (hker_app : ∀ {X : Scheme.{u}} {A B C : X.Modules} {f : A ⟶ B} {g : B ⟶ C} (hfg : f ≫ g = 0),
      (sMk f g hfg).Exact → [Mono f] →
      ∀ (U : X.Opens) (b : B.val.obj (op U)), (g.val.app (op U)).hom b = 0 →
        ∃ a : A.val.obj (op U), (f.val.app (op U)).hom a = b)
    (hses_app : ∀ {X : Scheme.{u}} {A B C : X.Modules} (f : A ⟶ B) (g : B ⟶ C),
      (∀ U : X.Opens, fIn (f.val.app (op U)).hom) →
      ∀ (hfg : f ≫ g = 0),
      (∀ (U : X.Opens) (b : B.val.obj (op U)), (g.val.app (op U)).hom b = 0 →
        ∃ a : A.val.obj (op U), (f.val.app (op U)).hom a = b) →
      (∀ (U : X.Opens) (x : X), x ∈ U → ∀ c : C.val.obj (op U),
        ∃ (W : X.Opens) (hW : W ≤ U), x ∈ W ∧
          ∃ b : B.val.obj (op W), (g.val.app (op W)).hom b = (C.val.map (hLE hW).op).hom c) →
      SEx (sMk f g hfg))
    (hepi_loc : ∀ {X : Scheme.{u}} {B C : X.Modules} (g : B ⟶ C) [Epi g]
      (U : X.Opens) (c : C.val.obj (op U)) (x : X), x ∈ U →
      ∃ (W : X.Opens) (hW : W ≤ U), x ∈ W ∧
        ∃ b : B.val.obj (op W), (g.val.app (op W)).hom b = (C.val.map (hLE hW).op).hom c)
    (hmono_app : ∀ {X : Scheme.{u}} {A B : X.Modules} (f : A ⟶ B) [Mono f] (U : X.Opens),
      fIn (f.val.app (op U)).hom)
    (hsurj_qc : ∀ (S : Type u) [CommRing S] [IsDomain S] [IsPrincipalIdealRing S]
      {A B C : (Spec (cOf S)).Modules} {f : A ⟶ B} {g : B ⟶ C} (hfg : f ≫ g = 0),
      SEx (sMk f g hfg) → [A.IsFinitePresentation] →
      fSj (g.val.app (op ⊤)).hom)
    (hloc_pid : ∀ (S : Type u) [CommRing S] (M : Submonoid S) (T : Type u) [CommRing T]
      [Algebra S T] [IsLocalization M T] [IsPrincipalIdealRing S], IsPrincipalIdealRing T)
    (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (hpid : ∀ U : (Spec (cOf R)).Opens, ∃ a : R, U = bOp a)
    {A B C : (Spec (cOf R)).Modules} {f : A ⟶ B} {g : B ⟶ C} (hfg : f ≫ g = 0)
    (hS : SEx (sMk f g hfg))
    [A.IsFinitePresentation] [C.IsFinitePresentation] :
    B.IsFinitePresentation := by
  let RC := cOf R
  have hsurj_basic : ∀ a : R,
      fSj (g.val.app (op (bOp a))).hom := fun a => by
    by_cases ha0 : a = 0
    · subst ha0
      intro y
      have hbot : (bOp (0 : R) : (Spec RC).Opens) = ⊥ := PrimeSpectrum.basicOpen_zero
      have hsub : Subsingleton (C.val.obj (op (bOp (0 : R)))) := by
        rw [hbot]; obtain ⟨gl, _, huniq⟩ :=
          (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing C.presheaf).mp C.isSheaf
            (fun _ : PEmpty => (⊥ : (Spec RC).Opens)) PEmpty.elim (fun i => i.elim)
        have hbot_eq : (⨆ _ : PEmpty, (⊥ : (Spec RC).Opens)) = ⊥ :=
          le_antisymm (iSup_le fun i => i.elim) bot_le
        let eBot := C.presheaf.mapIso (eqToIso hbot_eq).op
        refine ⟨fun u v => (ConcreteCategory.bijective_of_isIso eBot.hom).1 ?_⟩
        exact (huniq (eBot.hom.hom u) fun i => i.elim).trans
          (huniq (eBot.hom.hom v) fun i => i.elim).symm
      exact ⟨0, hsub.elim _ y⟩
    · let Ra := Localization.Away a
      have hdom : IsDomain Ra := IsLocalization.isDomain_localization
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ha0))
      have hlocRa : IsLocalization (sPw a) Ra := inferInstanceAs (IsLocalization.Away a Ra)
      have hpir : IsPrincipalIdealRing Ra := @hloc_pid R _ (sPw a) Ra _ _ hlocRa inferInstance
      let j : Spec (cOf Ra) ⟶ Spec RC := Spec.map (CommRingCat.ofHom (algebraMap R Ra))
      have : IsOpenImmersion j := @IsOpenImmersion.of_isLocalization R Ra _ _ _ a inferInstance
      have hrng : j.opensRange = bOp a :=
        Opens.ext (PrimeSpectrum.localization_away_comap_range Ra a)
      let rF := sRf j
      have hfg' : rF.map f ≫ rF.map g = 0 := by rw [← rF.map_comp, hfg, rF.map_zero]
      have hS' : SEx (sMk (rF.map f) (rF.map g) hfg') := by
        have := hS.mono_f; have := hS.epi_g
        refine hses_app (rF.map f) (rF.map g) (fun U => hmono_app f (j ''ᵁ U)) hfg'
          (fun U b hb => hker_app hfg hS.exact (j ''ᵁ U) b hb) (fun U x hx c => ?_)
        obtain ⟨W, hW, hxW, b, hb⟩ := hepi_loc g (j ''ᵁ U) c (j.base x) ⟨x, hx, rfl⟩
        have hpre : j ''ᵁ (j ⁻¹ᵁ W) ≤ W := fun _ ⟨z, hz, he⟩ => he ▸ hz
        have hsubU : j ⁻¹ᵁ W ≤ U := fun z hz => by
          obtain ⟨z', hz', hzz'⟩ := hW hz
          exact (j.isOpenEmbedding.injective hzz') ▸ hz'
        refine ⟨j ⁻¹ᵁ W, hsubU, hxW, (B.val.map (hLE hpre).op).hom b, ?_⟩
        have hn : (g.val.app (op (j ''ᵁ (j ⁻¹ᵁ W)))).hom ((B.val.map (hLE hpre).op).hom b) =
            (C.val.map (hLE hpre).op).hom ((g.val.app (op W)).hom b) :=
          (congrArg (fun ψ => (ModuleCat.Hom.hom ψ) b) (g.val.naturality (hLE hpre).op))
        have hccomp : (C.val.map (hLE hpre).op).hom ((C.val.map (hLE hW).op).hom c) =
            (C.val.map (hLE (hpre.trans hW)).op).hom c :=
          (congrArg (fun ψ => (AddCommGrpCat.Hom.hom ψ) c)
            (C.presheaf.map_comp (hLE hW).op (hLE hpre).op)).symm
        exact hn.trans ((congrArg (C.val.map (hLE hpre).op).hom hb).trans hccomp)
      have : (rF.obj A).IsFinitePresentation := fpRes j A
      have hsurj_top := hsurj_qc Ra hfg' hS'
      have himg : j ''ᵁ (⊤ : (Spec (cOf Ra)).Opens) = bOp a := by
        rw [← hrng]; ext z; simp [Scheme.Hom.opensRange]
      intro y
      let y' : (rF.obj C).val.obj (op ⊤) := (C.val.map (eqToHom himg).op).hom y
      obtain ⟨x', hx'⟩ := hsurj_top y'
      let x'' : B.val.obj (op (j ''ᵁ ⊤)) := x'
      have hn : (g.val.app (op (bOp a))).hom ((B.val.map (hLE himg.symm.le).op).hom x'') =
          (C.val.map (hLE himg.symm.le).op).hom ((g.val.app (op (j ''ᵁ ⊤))).hom x'') :=
        congrArg (fun ψ => (ModuleCat.Hom.hom ψ) x'') (g.val.naturality (hLE himg.symm.le).op)
      refine ⟨(B.val.map (hLE himg.symm.le).op).hom x'',
        hn.trans ((congrArg (C.val.map (hLE himg.symm.le).op).hom hx').trans
          ((congrArg (fun ψ => (ModuleCat.Hom.hom ψ) y)
            (C.val.map_comp (eqToHom himg).op (hLE himg.symm.le).op)).symm.trans
            (congrArg (fun ψ => (ModuleCat.Hom.hom ψ) y) (C.val.map_id _))))⟩
  obtain ⟨hIA, hFA⟩ := finOfFp A
  obtain ⟨hIC, hFC⟩ := finOfFp C
  have hsurjT : fSj (g.val.app (op ⊤)).hom := by
    have h1 : (⊤ : (Spec RC).Opens) = bOp (1 : R) := PrimeSpectrum.basicOpen_one.symm
    rw [h1]; exact hsurj_basic 1
  have hFB : Module.Finite R ((mSS.obj B).presheaf.obj (op ⊤)) := by
    let PA : ModuleCat.{u} RC := (mSS.obj A).presheaf.obj (op ⊤)
    let PB : ModuleCat.{u} RC := (mSS.obj B).presheaf.obj (op ⊤)
    let PC : ModuleCat.{u} RC := (mSS.obj C).presheaf.obj (op ⊤)
    have : Module.Finite RC PA := hFA
    have : Module.Finite RC PC := hFC
    let fT : PA →ₗ[RC] PB := ((moduleSpecΓFunctor (R := RC)).map f).hom
    let gT : PB →ₗ[RC] PC := ((moduleSpecΓFunctor (R := RC)).map g).hom
    have hker : LinearMap.ker gT = LinearMap.range fT := by
      ext b; refine ⟨fun hb => ?_, fun ⟨a, ha⟩ => ?_⟩
      · have := hS.mono_f
        exact hker_app hfg hS.exact ⊤ b hb
      · rw [← ha]; change ((f ≫ g).val.app (op ⊤)).hom a = 0
        rw [hfg]; rfl
    have : Module.Finite RC (LinearMap.range fT) := Module.Finite.range fT
    have : Module.Finite RC (LinearMap.ker gT) := hker.symm ▸ this
    have hquot : Module.Finite RC (PB ⧸ LinearMap.ker gT) :=
      Module.Finite.equiv (LinearMap.quotKerEquivOfSurjective gT hsurjT).symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker gT)
  have hIB : IsIso (@fTG RC B) := by
    let PA := (moduleSpecΓFunctor (R := RC)).obj A
    let PB := (moduleSpecΓFunctor (R := RC)).obj B
    let PC := (moduleSpecΓFunctor (R := RC)).obj C
    have hbij : ∀ U : ((Spec RC).Opens)ᵒᵖ,
        fBj ((@fTG RC B).val.app U).hom := fun U => by
      obtain ⟨a, ha⟩ := hpid U.unop
      suffices hb : fBj ((@fTG RC B).val.app
            (op (bOp (a : RC)))).hom by
        have hU : U = op (bOp (a : RC)) := congrArg op ha
        rw [hU]; exact hb
      let Ua : ((Spec RC).Opens)ᵒᵖ := op (bOp (a : RC))
      let αA := ((@fTG RC A).val.app Ua).hom
      let αB := ((@fTG RC B).val.app Ua).hom
      let αC := ((@fTG RC C).val.app Ua).hom
      have hbA : fBj αA := by
        let e := asIso (@fTG RC A)
        exact ⟨fun x y h => by
            have := congrArg (e.inv.val.app Ua).hom h
            simpa only [show ∀ z, (e.inv.val.app Ua).hom (αA z) = z from fun z =>
              congrArg (fun ψ => ((SheafOfModules.Hom.val ψ).app Ua).hom z) e.hom_inv_id] using
                this,
          fun y => ⟨(e.inv.val.app Ua).hom y,
            congrArg (fun ψ => ((SheafOfModules.Hom.val ψ).app Ua).hom y) e.inv_hom_id⟩⟩
      have hbC : fBj αC := by
        let e := asIso (@fTG RC C)
        exact ⟨fun x y h => by
            have := congrArg (e.inv.val.app Ua).hom h
            simpa only [show ∀ z, (e.inv.val.app Ua).hom (αC z) = z from fun z =>
              congrArg (fun ψ => ((SheafOfModules.Hom.val ψ).app Ua).hom z) e.hom_inv_id] using
                this,
          fun y => ⟨(e.inv.val.app Ua).hom y,
            congrArg (fun ψ => ((SheafOfModules.Hom.val ψ).app Ua).hom y) e.inv_hom_id⟩⟩
      let f1 := (((tilde.functor RC).map ((moduleSpecΓFunctor (R := RC)).map f)).val.app Ua).hom
      let g1 := (((tilde.functor RC).map ((moduleSpecΓFunctor (R := RC)).map g)).val.app Ua).hom
      let f2 := (f.val.app Ua).hom
      let g2 := (g.val.app Ua).hom
      have hcommF : ∀ x, f2 (αA x) = αB (f1 x) := fun x =>
        (congrArg (fun ψ => ((SheafOfModules.Hom.val ψ).app Ua).hom x)
          ((@Scheme.Modules.fromTildeΓNatTrans RC).naturality f)).symm
      have hcommG : ∀ x, g2 (αB x) = αC (g1 x) := fun x =>
        (congrArg (fun ψ => ((SheafOfModules.Hom.val ψ).app Ua).hom x)
          ((@Scheme.Modules.fromTildeΓNatTrans RC).naturality g)).symm
      have hf2_inj : fIn f2 := by
        have := hS.mono_f
        exact hmono_app f (bOp (a : RC))
      have hrow2_ex : ∀ y, g2 y = 0 → ∃ x, f2 x = y := fun y hy => by
        have := hS.mono_f
        exact hker_app hfg hS.exact (bOp (a : RC)) y hy
      let a' : RC := a
      have hlocQ : ∀ Q : ModuleCat.{u} RC, IsLocalizedModule (sPw a')
            (tOp Q (bOp a')).hom := fun Q =>
        IsLocalizedModule.of_linearEquiv (sPw a') (StructureSheaf.toOpenₗ RC Q (bOp a'))
          ((tilde.modulesSpecToSheafIso Q).app _).toLinearEquiv.symm
      have := hlocQ PA; have := hlocQ PB; have := hlocQ PC
      have hrow1_ex : ∀ y, g1 y = 0 → ∃ x, f1 x = y := fun y hy => by
        obtain ⟨⟨b0, s0⟩, rfl⟩ := lSj (sPw a') (tOp PB (bOp a)).hom y
        have hgb : lMk (tOp PC (bOp a)).hom
            (((moduleSpecΓFunctor (R := RC)).map g).hom b0) s0 = 0 :=
          (tMkMp a' ((moduleSpecΓFunctor (R := RC)).map g) b0 s0).symm.trans hy
        obtain ⟨t, ht⟩ := (lE0 (tOp PC (bOp a)).hom s0).mp hgb
        have htb : (g.val.app (op ⊤)).hom ((t : RC) • b0) = 0 :=
          (((moduleSpecΓFunctor (R := RC)).map g).hom.map_smul (t : RC) b0).trans ht
        obtain ⟨a0, ha0⟩ : ∃ a0 : PA,
            ((moduleSpecΓFunctor (R := RC)).map f).hom a0 = (t : RC) • b0 := by
          have := hS.mono_f
          exact hker_app hfg hS.exact ⊤ ((t : RC) • b0) htb
        let xa : (mSS.obj (tilde PA)).presheaf.obj (op (bOp a)) :=
          lMk (tOp PA (bOp a)).hom a0 (t * s0)
        exact ⟨xa, (tMkMp a' ((moduleSpecΓFunctor (R := RC)).map f) a0 (t * s0)).trans
          ((lEM (tOp PB (bOp a)).hom
            _ b0 (t * s0) s0).mpr ⟨1, by
              rw [ha0]; simp only [one_smul, Submonoid.smul_def, mul_smul]
              exact smul_comm (t : RC) (s0 : RC) b0⟩)⟩
      have hg1_surj : fSj g1 := fun z => by
        obtain ⟨⟨c0, s0⟩, rfl⟩ := lSj (sPw a') (tOp PC (bOp a)).hom z
        obtain ⟨b0, hb0⟩ := hsurjT c0
        let xb : (mSS.obj (tilde PB)).presheaf.obj (op (bOp a)) := lMk (tOp PB (bOp a)).hom b0 s0
        exact ⟨xb, (tMkMp a' ((moduleSpecΓFunctor (R := RC)).map g) b0 s0).trans
          (congrArg (fun w => lMk (tOp PC (bOp a)).hom w s0) hb0)⟩
      refine ⟨fun x y hxy => ?_, fun y => ?_⟩
      · have hd : αB (x - y) = 0 := (map_sub αB x y).trans (sub_eq_zero.mpr hxy)
        have hgd : g1 (x - y) = 0 :=
          hbC.1 (((hcommG (x - y)).symm.trans ((congrArg g2 hd).trans (map_zero g2))).trans
            (map_zero αC).symm)
        obtain ⟨w, hw⟩ := hrow1_ex (x - y) hgd
        have hfw : αA w = 0 :=
          hf2_inj (((hcommF w).trans ((congrArg αB hw).trans hd)).trans (map_zero f2).symm)
        have hw0 : w = 0 := hbA.1 (hfw.trans (map_zero αA).symm)
        exact sub_eq_zero.mp (hw.symm.trans ((congrArg f1 hw0).trans (map_zero f1)))
      · obtain ⟨z, hz⟩ := hbC.2 (g2 y)
        obtain ⟨x0, hx0⟩ := hg1_surj z
        let y' : B.val.obj Ua := y
        have hdiff : g2 (y' - αB x0) = 0 := (map_sub g2 y' (αB x0)).trans
            (sub_eq_zero.mpr (((hcommG x0).trans ((congrArg αC hx0).trans hz)).symm))
        obtain ⟨u2, hu2⟩ := hrow2_ex (y' - αB x0) hdiff
        obtain ⟨u1, hu1⟩ := hbA.2 u2
        refine ⟨x0 + f1 u1, ?_⟩
        exact (map_add αB x0 (f1 u1)).trans ((congrArg (αB x0 + ·) ((hcommF u1).symm.trans
            ((congrArg f2 hu1).trans hu2))).trans (add_sub_cancel (αB x0) y'))
    exact isIso_of_app_bij (@fTG RC B) hbij
  exact pidFpOfFin B hIB hFB
lemma propOf5 {C : Type (u + 1)} [Category.{u} C] [Abelian C]
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    (hker : ∀ {X Y : C} (f : X ⟶ Y), P X → P Y → P (kernel f))
    (hcok : ∀ {X Y : C} (f : X ⟶ Y), P X → P Y → P (cokernel f))
    (hext : ∀ {A B D : C} {f : A ⟶ B} {g : B ⟶ D} (hfg : f ≫ g = 0),
      SEx (sMk f g hfg) → P A → P D → P B)
    {A₁ A₂ M A₃ A₄ : C} (f₁ : A₁ ⟶ A₂) (f₂ : A₂ ⟶ M) (f₃ : M ⟶ A₃) (f₄ : A₃ ⟶ A₄)
    (h12 : f₁ ≫ f₂ = 0) (h23 : f₂ ≫ f₃ = 0) (h34 : f₃ ≫ f₄ = 0)
    (hex1 : (sMk f₁ f₂ h12).Exact)
    (hex2 : (sMk f₂ f₃ h23).Exact)
    (hex3 : (sMk f₃ f₄ h34).Exact)
    (hA₁ : P A₁) (hA₂ : P A₂) (hA₃ : P A₃) (hA₄ : P A₄) : P M := by
  let K := cokernel f₁
  let Q := kernel f₄
  let ι : K ⟶ M := cokernel.desc f₁ f₂ h12
  let π : M ⟶ Q := kernel.lift f₄ f₃ h34
  have hι_mono : Mono ι := hex1.mono_cokernelDesc
  have hπ_epi : Epi π := hex3.epi_kernelLift
  have hιπ : ι ≫ π = 0 := by
    rw [← cancel_epi (cokernel.π f₁), ← cancel_mono (kernel.ι f₄)]; simp [ι, π, h23]
  have hex : (sMk ι π hιπ).Exact := by
    rw [ShortComplex.exact_iff_epi_kernel_lift]
    have hπf : ∀ {Z : C} (u : Z ⟶ M), u ≫ π = 0 ↔ u ≫ f₃ = 0 := fun u =>
      ⟨fun h => by rw [show f₃ = π ≫ kernel.ι f₄ from (kernel.lift_ι _ _ _).symm,
          ← cAs, h, zero_comp],
       fun h => (cancel_mono (kernel.ι f₄)).mp (by simp [π, h])⟩
    have hfac : cokernel.π f₁ ≫ kernel.lift π ι hιπ =
        kernel.lift f₃ f₂ h23 ≫ kernel.lift π (kernel.ι f₃) ((hπf _).mpr (kernel.condition f₃)) :=
          by
      rw [← cancel_mono (kernel.ι π)]; simp [ι]
    have hepi1 : Epi (kernel.lift f₃ f₂ h23) := (ShortComplex.exact_iff_epi_kernel_lift _).mp hex2
    have hiso2 : IsIso (kernel.lift π (kernel.ι f₃) ((hπf _).mpr (kernel.condition f₃))) :=
      ⟨⟨kernel.lift f₃ (kernel.ι π) ((hπf _).mp (kernel.condition π)),
        by rw [← cancel_mono (kernel.ι f₃)]; simp,
        by rw [← cancel_mono (kernel.ι π)]; simp⟩⟩
    have hepi_comp : Epi (cokernel.π f₁ ≫ kernel.lift π ι hιπ) := by
      rw [hfac]; exact epi_comp _ _
    exact epi_of_epi (cokernel.π f₁) (kernel.lift π ι hιπ)
  exact hext hιπ { exact := hex, mono_f := hι_mono, epi_g := hπ_epi }
    (hcok f₁ hA₁ hA₂) (hker f₄ hA₃ hA₄)
open scoped ZeroObject in
lemma triOf5 {C : Type (u + 1)} [Category.{u} C] [Abelian C] [HasDerivedCategory.{u + 1} C]
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    (h0 : P (0 : C))
    (h5 : ∀ {A₁ A₂ M A₃ A₄ : C} (f₁ : A₁ ⟶ A₂) (f₂ : A₂ ⟶ M) (f₃ : M ⟶ A₃) (f₄ : A₃ ⟶ A₄)
      (h12 : f₁ ≫ f₂ = 0) (h23 : f₂ ≫ f₃ = 0) (h34 : f₃ ≫ f₄ = 0),
      (sMk f₁ f₂ h12).Exact → (sMk f₂ f₃ h23).Exact →
      (sMk f₃ f₄ h34).Exact → P A₁ → P A₂ → P A₃ → P A₄ → P M) :
    let Db : ObjectProperty (dCt C) := fun E =>
      (∃ a b : ℤ, DerivedCategory.IsGE E a ∧ DerivedCategory.IsLE E b) ∧
      ∀ n : ℤ, P ((dHm C n).obj E)
    Db.IsTriangulated := by
  intro Db
  have hP0 : ∀ Z : C, IsZero Z → P Z := fun Z hZ => P.prop_of_iso hZ.isoZero.symm h0
  have hclosed : Db.IsClosedUnderIsomorphisms := ⟨fun {X Y} e ⟨⟨a, b, ha, hb⟩, hH⟩ => ⟨⟨a, b,
        (DerivedCategory.isGE_iff Y a).mpr fun i hi =>
          IsZero.of_iso (DerivedCategory.isZero_of_isGE X a i hi) ((dHm C i).mapIso e.symm),
        (DerivedCategory.isLE_iff Y b).mpr fun i hi =>
          IsZero.of_iso (DerivedCategory.isZero_of_isLE X b i hi) ((dHm C i).mapIso e.symm)⟩,
       fun n => P.prop_of_iso ((dHm C n).mapIso e) (hH n)⟩⟩
  refine
    { exists_zero := ⟨0, Limits.isZero_zero _,
        ⟨0, 0, (DerivedCategory.isGE_iff _ 0).mpr fun i _ =>
            (dHm C i).map_isZero (Limits.isZero_zero _),
          (DerivedCategory.isLE_iff _ 0).mpr fun i _ =>
            (dHm C i).map_isZero (Limits.isZero_zero _)⟩,
        fun n => hP0 _ ((dHm C n).map_isZero (Limits.isZero_zero _))⟩
      isStableUnderShiftBy := fun m => ⟨fun E ⟨⟨a, b, ha, hb⟩, hH⟩ => by
        refine ⟨⟨a - m, b - m, ?_, ?_⟩, fun n => ?_⟩
        · rw [DerivedCategory.isGE_iff]; intro i hi
          exact IsZero.of_iso (DerivedCategory.isZero_of_isGE E a (i + m) (by omega))
            (((dHm C 0).shiftIso m i (i + m) (by omega)).app E)
        · rw [DerivedCategory.isLE_iff]; intro i hi
          exact IsZero.of_iso (DerivedCategory.isZero_of_isLE E b (i + m) (by omega))
            (((dHm C 0).shiftIso m i (i + m) (by omega)).app E)
        · let e := ((dHm C 0).shiftIso m n (n + m) (by omega)).app E
          exact P.prop_of_iso e.symm (hH (n + m))⟩
      ext₂' := fun T hT ⟨⟨a₁, b₁, ha₁, hb₁⟩, hH₁⟩ ⟨⟨a₃, b₃, ha₃, hb₃⟩, hH₃⟩ =>
        ObjectProperty.le_isoClosure Db _ (by
          have hcoh : ∀ n : ℤ, P ((dHm C n).obj T.obj₂) := fun n =>
            h5 (DerivedCategory.HomologySequence.δ T (n - 1) n (by omega)) ((dHm C n).map T.mor₁)
              ((dHm C n).map T.mor₂)
              (DerivedCategory.HomologySequence.δ T n (n + 1) (by omega))
              (DerivedCategory.HomologySequence.δ_comp T hT (n - 1) n (by omega))
              (by rw [← Functor.map_comp, comp_distTriang_mor_zero₁₂ _ hT, Functor.map_zero])
              (DerivedCategory.HomologySequence.comp_δ T hT n (n + 1) (by omega))
              (DerivedCategory.HomologySequence.exact₁ T hT (n - 1) n (by omega))
              (DerivedCategory.HomologySequence.exact₂ T hT n)
              (DerivedCategory.HomologySequence.exact₃ T hT n (n + 1) (by omega))
              (hH₃ (n - 1)) (hH₁ n) (hH₃ n) (hH₁ (n + 1))
          have hGE : DerivedCategory.IsGE T.obj₂ (min a₁ a₃) := by
            rw [DerivedCategory.isGE_iff]; intro n hn
            have h1 := DerivedCategory.isZero_of_isGE T.obj₁ a₁ n (by omega)
            have h3 := DerivedCategory.isZero_of_isGE T.obj₃ a₃ n (by omega)
            exact (DerivedCategory.HomologySequence.exact₂ T hT n).isZero_of_both_zeros
              (h1.eq_of_src _ _) (h3.eq_of_tgt _ _)
          have hLE : DerivedCategory.IsLE T.obj₂ (max b₁ b₃) := by
            rw [DerivedCategory.isLE_iff]; intro n hn
            have h1 := DerivedCategory.isZero_of_isLE T.obj₁ b₁ n (by omega)
            have h3 := DerivedCategory.isZero_of_isLE T.obj₃ b₃ n (by omega)
            exact (DerivedCategory.HomologySequence.exact₂ T hT n).isZero_of_both_zeros
              (h1.eq_of_src _ _) (h3.eq_of_tgt _ _)
          exact ⟨⟨min a₁ a₃, max b₁ b₃, hGE, hLE⟩, hcoh⟩) }
open scoped ZeroObject in
lemma memBd0 {C : Type (u + 1)} [Category.{u} C] [Abelian C] [HasDerivedCategory.{u + 1} C]
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] (h0 : P (0 : C))
    (M : C) (hM : P M) :
    let E := (dSg C 0).obj M
    (∃ a b : ℤ, DerivedCategory.IsGE E a ∧ DerivedCategory.IsLE E b) ∧
    ∀ n : ℤ, P ((dHm C n).obj E) := by
  refine ⟨⟨0, 0, inferInstance, inferInstance⟩, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    let e0 : (dHm C 0).obj ((dSg C 0).obj M) ≅ M :=
      (DerivedCategory.homologyFunctorFactors C 0).app
        ((CochainComplex.singleFunctor C 0).obj M) ≪≫
        HomologicalComplex.singleObjHomologySelfIso (cUp ℤ) 0 M
    exact P.prop_of_iso e0.symm hM
  · have hZ : IsZero ((dHm C n).obj
        ((dSg C 0).obj M)) := by
      by_cases hlt : n < 0
      · exact DerivedCategory.isZero_of_isGE _ 0 n hlt
      · exact DerivedCategory.isZero_of_isLE _ 0 n (by omega)
    exact P.prop_of_iso hZ.isoZero.symm h0
end BoundedCoherent
end S2c
open CategoryTheory Limits Pretriangulated CochainComplex.HomComplex
namespace S3
open OMA.S_mo_195102
universe u
def hCx (k : Type u) [Field k] {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]
    (K L : cCh C ℤ) : cCh (ModuleCat.{u} k) ℤ where
  X n := mOf k (Cochain K L n)
  d p q := mHm
    { toFun := fun z => δ p q z
      map_add' := fun z₁ z₂ => δ_add p q z₁ z₂
      map_smul' := fun c z => δ_smul p q c z }
  shape p q hpq := by apply mEx; ext z : 1; exact δ_shape p q hpq z
  d_comp_d' p q r _ _ := by apply mEx; ext z : 1; exact δ_δ p q r z
def homCmp (k : Type u) [Field k] {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]
    {X Y Z : cCh C ℤ} {p q pq : ℤ} (h : p + q = pq) :
    (hCx k Y Z).X p →ₗ[k] (hCx k X Y).X q →ₗ[k] (hCx k X Z).X pq where
  toFun g :=
    { toFun := fun f => Cochain.comp f g ((add_comm q p).trans h)
      map_add' := fun f₁ f₂ => Cochain.add_comp f₁ f₂ g _
      map_smul' := fun c f => Cochain.smul_comp c f g _ }
  map_add' g₁ g₂ := by ext f : 1; exact Cochain.comp_add f g₁ g₂ ((add_comm q p).trans h)
  map_smul' c g := by ext f : 1; exact Cochain.comp_smul f c g ((add_comm q p).trans h)
def shToC {C : Type (u + 1)} [Category.{u} C] [Preadditive C]
    (K : cCh C ℤ) (n : ℤ) : Cochain K (K⟦n⟧) (-n) :=
  Cochain.mk fun p q _ => (K.shiftFunctorObjXIso n q p (by omega)).inv
def shFrC {C : Type (u + 1)} [Category.{u} C] [Preadditive C]
    (K : cCh C ℤ) (n : ℤ) : Cochain (K⟦n⟧) K n :=
  Cochain.mk fun p q hpq => (K.shiftFunctorObjXIso n p q hpq.symm).hom
lemma sh_d {C : Type (u + 1)} [Category.{u} C] [Preadditive C]
    (K : cCh C ℤ) (n i j i' j' : ℤ) (hi : i' = i + n) (hj : j' = j + n) :
    (K⟦n⟧).d i j = (n.negOnePow : ℤ) • ((K.shiftFunctorObjXIso n i i' hi).hom ≫ K.d i' j' ≫
        (K.shiftFunctorObjXIso n j j' hj).inv) := by
  subst hi hj; change (n.negOnePow : ℤ) • K.d (i + n) (j + n) =
    (n.negOnePow : ℤ) • ((K.shiftFunctorObjXIso n i (i + n) rfl).hom ≫ K.d (i + n) (j + n) ≫
      (K.shiftFunctorObjXIso n j (j + n) rfl).inv)
  exact congrArg ((n.negOnePow : ℤ) • ·)
    (by change K.d (i + n) (j + n) = 𝟙 _ ≫ K.d (i + n) (j + n) ≫ 𝟙 _; simp)
lemma d_shTo {C : Type (u + 1)} [Category.{u} C] [Preadditive C] (K : cCh C ℤ) (n : ℤ) :
    δ (-n) (-n + 1) (shToC K n) = 0 := by
  ext p q hpq; rw [δ_v (-n) (-n + 1) rfl (shToC K n) p q hpq (p + -n) (p + 1) (by omega) rfl,
    Cochain.zero_v, shToC, Cochain.mk_v, Cochain.mk_v,
    sh_d K n (p + -n) q p (p + 1) (by omega) (by omega),
    Preadditive.comp_zsmul, Iso.inv_hom_id_assoc, Units.smul_def]
  have hsign : ((-n + 1).negOnePow : ℤ) = -(n.negOnePow : ℤ) := by simp [Int.negOnePow_add]
  rw [hsign, neg_zsmul, anC]
lemma d_shFr {C : Type (u + 1)} [Category.{u} C] [Preadditive C] (K : cCh C ℤ) (n : ℤ) :
    δ n (n + 1) (shFrC K n) = 0 := by
  ext p q hpq; rw [δ_v n (n + 1) rfl (shFrC K n) p q hpq (p + n) (p + 1) (by omega) rfl,
    Cochain.zero_v, shFrC, Cochain.mk_v, Cochain.mk_v,
    sh_d K n p (p + 1) (p + n) q rfl (by omega),
    Preadditive.zsmul_comp, cAs, cAs, Iso.inv_hom_id, cId,
    Units.smul_def, smul_smul]
  have hsign : ((n + 1).negOnePow : ℤ) * (n.negOnePow : ℤ) = -1 := by
    rw [← Units.val_mul, Int.negOnePow_add, Int.negOnePow_one, mul_neg, mul_one,
      neg_mul, Int.units_mul_self, Units.val_neg, Units.val_one]
  rw [hsign, neg_one_zsmul, anC]
lemma shToFr {C : Type (u + 1)} [Category.{u} C] [Preadditive C] (K : cCh C ℤ) (n : ℤ) :
    (shToC K n).comp (shFrC K n) (naC n) = Cochain.ofHom (𝟙 K) := by
  ext p; rw [Cochain.comp_v _ _ (naC n) p (p + -n) p rfl (by omega)]
  simp [shToC, shFrC]
lemma shFrTo {C : Type (u + 1)} [Category.{u} C] [Preadditive C] (K : cCh C ℤ) (n : ℤ) :
    (shFrC K n).comp (shToC K n) (anC n) = Cochain.ofHom (𝟙 (K⟦n⟧)) := by
  ext p; rw [Cochain.comp_v _ _ (anC n) p (p + n) p rfl (by omega)]
  simp [shToC, shFrC]
def fullDG (k : Type u) [Field k] {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]
    (S : cCh C ℤ → Prop) : DGCategory.{u} k where
  Obj := { K : cCh C ℤ // S K }
  hom X Y := hCx k X.1 Y.1
  id X := Cochain.ofHom (𝟙 X.1)
  d_id X := δ_ofHom (𝟙 X.1)
  comp h := homCmp k h
  id_comp _ f := Cochain.comp_id f
  comp_id _ g := Cochain.id_comp g
  comp_assoc {_ _ _ _ p q r pq _ _} hpq hqr _ h2 h g f :=
    Cochain.comp_assoc f g h ((add_comm r q).trans hqr) ((add_comm q p).trans hpq)
      ((add_assoc r q p).trans
        ((congrArg (r + ·) ((add_comm q p).trans hpq)).trans ((add_comm r pq).trans h2)))
  d_comp hpq hp hq hpq1 _ _ g f := δ_comp f g ((add_comm _ _).trans hpq) _ _ _ hpq1 hq hp
lemma kInjFld (k : Type u) [Field k]
    (W : cCh (ModuleCat.{u} k) ℤ) : W.IsKInjective := by
  refine ⟨fun {A} f hA => ?_⟩
  have hexact : ∀ n : ℤ,
      LinearMap.range (A.d (n - 1) n).hom = LinearMap.ker (A.d n (n + 1)).hom := fun n => by
    have hsc := (A.exactAt_iff' (n - 1) n (n + 1)
      (ComplexShape.prev_eq' _ (show (cUp ℤ).Rel (n - 1) n from sub_add_cancel n 1))
      (ComplexShape.next_eq' _ (show (cUp ℤ).Rel n (n + 1) from rfl))).mp (hA n)
    refine le_antisymm (fun _ ⟨y, hy⟩ => ?_)
      (fun x hx => (ShortComplex.moduleCat_exact_iff _).mp hsc x hx)
    rw [← hy]; change (A.d (n - 1) n ≫ A.d n (n + 1)).hom y = 0; simp
  choose C hC using fun n : ℤ => Submodule.exists_isCompl (LinearMap.ker (A.d n (n + 1)).hom)
  let projKer (n : ℤ) : (A.X n) →ₗ[k] LinearMap.ker (A.d n (n + 1)).hom :=
    Submodule.projectionOnto _ (C n) (hC n)
  have hsubC : ∀ (n : ℤ) (x : A.X n), x - (projKer n x).1 ∈ C n := fun n x => by
    have hp := eq_sub_of_add_eq' (Submodule.projection_add_projection_eq_self (hC n) x)
    change x - Submodule.projection _ (C n) (hC n) x ∈ C n
    rw [← hp]; exact ((C n).projectionOnto _ (hC n).symm x).2
  let dRestr (n : ℤ) : C n →ₗ[k] LinearMap.ker (A.d (n + 1) (n + 1 + 1)).hom :=
    { toFun := fun c => ⟨(A.d n (n + 1)).hom c.1, by
        change (A.d n (n + 1) ≫ A.d (n + 1) (n + 1 + 1)).hom c.1 = 0; simp⟩
      map_add' := fun _ _ => sEt (map_add _ _ _)
      map_smul' := fun _ _ => sEt (map_smul _ _ _) }
  have hbij : ∀ n : ℤ, fBj (dRestr n) := fun n => by
    refine ⟨fun c₁ c₂ h => sEt ?_, fun y => ?_⟩
    · have hker : c₁.1 - c₂.1 ∈ LinearMap.ker (A.d n (n + 1)).hom := by
        change (A.d n (n + 1)).hom (c₁.1 - c₂.1) = 0
        rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val h
      have hsub : c₁.1 - c₂.1 ∈ LinearMap.ker (A.d n (n + 1)).hom ⊓ C n :=
        ⟨hker, (C n).sub_mem c₁.2 c₂.2⟩
      rw [(hC n).inf_eq_bot, Submodule.mem_bot] at hsub; exact sub_eq_zero.mp hsub
    · have hy : y.1 ∈ LinearMap.range (A.d (n + 1 - 1) (n + 1)).hom := by
        rw [hexact (n + 1)]; exact y.2
      rw [add_sub_cancel_right] at hy; obtain ⟨x, hx_eq⟩ := hy
      refine ⟨⟨x - (projKer n x).1, hsubC n x⟩, sEt ?_⟩
      change (A.d n (n + 1)).hom (x - (projKer n x).1) = y.1
      rw [map_sub, (projKer n x).2, sub_zero, hx_eq]
  let dEquiv (n : ℤ) : C n ≃ₗ[k] LinearMap.ker (A.d (n + 1) (n + 1 + 1)).hom :=
    LinearEquiv.ofBijective (dRestr n) (hbij n)
  let stepBack (i : ℤ) : A.X (i + 1) ⟶ A.X i :=
    mHm ((C i).subtype.comp ((dEquiv i).symm.toLinearMap.comp (projKer (i + 1))))
  have hstep_eq : ∀ (m n : ℤ) (hm : m + 1 = n) (x : A.X n),
      (A.d m n).hom ((stepBack m).hom ((eqToHom (congrArg A.X hm.symm)).hom x)) =
        (projKer n x).1 := by
    intro m n hm x; subst hm
    exact congrArg Subtype.val ((dEquiv m).apply_symm_apply (projKer (m + 1) x))
  let hmap (j i : ℤ) : A.X j ⟶ A.X i :=
    if h : i + 1 = j then eqToHom (congrArg A.X h.symm) ≫ stepBack i else 0
  have hId : Homotopy (𝟙 A) 0 :=
    { hom := hmap
      zero := fun j i hji => dif_neg hji
      comm := fun n => by
        rw [dNext_eq hmap (show (cUp ℤ).Rel n (n + 1) from rfl),
          prevD_eq hmap (show (cUp ℤ).Rel (n - 1) n from sub_add_cancel n 1)]
        apply mEx; ext x : 1; simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f,
          ModuleCat.hom_id, LinearMap.id_apply, add_zero, ModuleCat.hom_add, LinearMap.add_apply,
          ModuleCat.hom_comp, LinearMap.comp_apply, hmap,
          dif_pos (show n + 1 = n + 1 from rfl),
          dif_pos (show n - 1 + 1 = n from sub_add_cancel n 1), eqToHom_refl, idC]
        rw [hstep_eq (n - 1) n (sub_add_cancel n 1) x]
        let cx : C n := ⟨x - (projKer n x).1, hsubC n x⟩
        have hdx : (A.d n (n + 1)).hom x = (dRestr n cx).1 := by
          change (A.d n (n + 1)).hom x = (A.d n (n + 1)).hom (x - (projKer n x).1)
          rw [map_sub, (projKer n x).2, sub_zero]
        have hpj : projKer (n + 1) ((A.d n (n + 1)).hom x) = dEquiv n cx :=
          sEt (hdx ▸ congrArg Subtype.val
            (Submodule.projectionOnto_apply_left (hC (n + 1)) ⟨_, (dRestr n cx).2⟩))
        change x = ((dEquiv n).symm (projKer (n + 1) ((A.d n (n + 1)).hom x))).1 +
          (projKer n x).1
        rw [hpj, (dEquiv n).symm_apply_apply]; simp [cx] }
  exact ⟨(hId.compRight f).trans (Homotopy.ofEq (by simp))⟩
def cocToD (k : Type u) [Field k] {C : Type (u + 1)} [Category.{u} C] [Abelian C] [Linear k C]
    [HasDerivedCategory.{u + 1} C] (X Y : cCh C ℤ) :
    LinearMap.ker ((hCx k X Y).d 0 1).hom →ₗ[k]
      (DerivedCategory.Q.obj X ⟶ DerivedCategory.Q.obj Y) where
  toFun f := DerivedCategory.Q.map (Cocycle.homOf ⟨f.1, f.2⟩)
  map_add' f₁ f₂ := by
    have h : Cocycle.homOf (⟨f₁.1 + f₂.1, (f₁ + f₂).2⟩ : Cocycle X Y 0) =
        Cocycle.homOf ⟨f₁.1, f₁.2⟩ + Cocycle.homOf ⟨f₂.1, f₂.2⟩ := by ext p; rfl
    change DerivedCategory.Q.map (Cocycle.homOf ⟨f₁.1 + f₂.1, (f₁ + f₂).2⟩) = _
    rw [h, Functor.map_add]
  map_smul' c f := by
    have h : Cocycle.homOf (⟨c • f.1, (c • f).2⟩ : Cocycle X Y 0) =
        c • Cocycle.homOf ⟨f.1, f.2⟩ := by ext p; rfl
    change DerivedCategory.Q.map (Cocycle.homOf ⟨c • f.1, (c • f).2⟩) = _
    rw [h, Functor.map_smul]; rfl
lemma c2Ds (k : Type u) [Field k] {C : Type (u + 1)} [Category.{u} C] [Abelian C] [Linear k C]
    [HasDerivedCategory.{u + 1} C] (X Y : cCh C ℤ) [Y.IsKInjective] :
    fSj (cocToD k X Y) ∧ ∀ f : LinearMap.ker ((hCx k X Y).d 0 1).hom, cocToD k X Y f = 0 ↔
          f.1 ∈ LinearMap.range ((hCx k X Y).d (-1) 0).hom := by
  have hbij := CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient C (cUp ℤ)).obj X) Y
  have eIso := DerivedCategory.quotientCompQhIso C
  refine ⟨fun g => ?_, fun f => ?_⟩
  · obtain ⟨h, hh⟩ := hbij.2 ((eIso.hom.app X) ≫ g ≫ (eIso.inv.app Y))
    obtain ⟨φ, rfl⟩ := (HomotopyCategory.quotient C (cUp ℤ)).map_surjective h
    refine ⟨⟨Cochain.ofHom φ, (Cocycle.mem_iff 0 1 rfl _).mp (Cocycle.ofHom φ).2⟩, ?_⟩
    change DerivedCategory.Q.map (Cocycle.homOf (Cocycle.ofHom φ)) = g
    rw [Cocycle.homOf_ofHom_eq_self φ]
    have hn := eIso.hom.naturality φ
    dsimp at hn
    have hQ : DerivedCategory.Q.map φ = (eIso.inv.app X) ≫ DerivedCategory.Qh.map
          ((HomotopyCategory.quotient C (cUp ℤ)).map φ) ≫ (eIso.hom.app Y) :=
      (cancel_epi (eIso.hom.app X)).mp (by simpa [cAs] using hn.symm)
    rw [hQ, hh]; simp
  · have hn := eIso.hom.naturality (Cocycle.homOf ⟨f.1, f.2⟩)
    dsimp at hn
    have hQ : DerivedCategory.Q.map (Cocycle.homOf ⟨f.1, f.2⟩) = 0 ↔
        (HomotopyCategory.quotient C (cUp ℤ)).map (Cocycle.homOf ⟨f.1, f.2⟩) = 0 :=
      ⟨fun h0 => hbij.1 (by
          rw [Functor.map_zero]
          have hn' := hn; rw [h0, comp_zero] at hn'
          exact (cancel_mono (eIso.hom.app Y)).mp (by simpa using hn')),
       fun h0 => by
          have hn' := hn; rw [h0, Functor.map_zero, zero_comp] at hn'
          exact (cancel_epi (eIso.hom.app X)).mp (by simpa using hn'.symm)⟩
    change DerivedCategory.Q.map (Cocycle.homOf ⟨f.1, f.2⟩) = 0 ↔ _
    rw [hQ, HomotopyCategory.quotient_map_eq_zero_iff]
    refine ⟨fun ⟨ho⟩ => ⟨Cochain.ofHomotopy ho, ?_⟩, fun ⟨z, hz⟩ => ?_⟩
    · change δ (-1) 0 (Cochain.ofHomotopy ho) = f.1
      rw [δ_ofHomotopy, Cochain.ofHom_zero, sub_zero,
        Cocycle.cochain_ofHom_homOf_eq_coe ⟨f.1, f.2⟩]
    · change δ (-1) 0 z = f.1 at hz
      exact ⟨(Cochain.equivHomotopy _ _).symm ⟨z, by
        rw [Cochain.ofHom_zero, add_zero, Cocycle.cochain_ofHom_homOf_eq_coe ⟨f.1, f.2⟩, hz]⟩⟩
lemma cpxCone (k : Type u) [Field k] {C : Type (u + 1)} [Category.{u} C] [Abelian C] [Linear k C]
    {S : cCh C ℤ → Prop}
    (hcone : ∀ {X Y : cCh C ℤ} (φ : X ⟶ Y), S X → S Y → S (mCn φ))
    {X Y : (fullDG k S).Obj} (f : cocycle0 (fullDG k S) X Y) :
    let dg := fullDG k S
    let φ : X.1 ⟶ Y.1 := Cocycle.homOf ⟨f.1, f.2⟩
    let K : dg.Obj := ⟨mCn φ, hcone φ X.2 Y.2⟩
    let iY : (dg.hom Y K).X 0 := Cochain.ofHom (CochainComplex.mappingCone.inr φ)
    let pY : (dg.hom K Y).X 0 := CochainComplex.mappingCone.snd φ
    let iX : (dg.hom X K).X (-1) := -CochainComplex.mappingCone.inl φ
    let pX : (dg.hom K X).X 1 := -(CochainComplex.mappingCone.fst φ).1
    ∃ (_ : iY ∈ cocycle0 dg Y K) (hw : δ 0 1 (pX.comp (shToC X.1 1) (anC 1)) = 0), δ 1 2 pX = 0 ∧
      ((dg.hom X K).d (-1) 0).hom iX = -dg.comp (zero_add 0) iY f.1 ∧
      ((dg.hom K Y).d 0 1).hom pY = dg.comp (zero_add 1) f.1 pX ∧
      dg.comp (zero_add 0) pY iY = dg.id Y ∧
      dg.comp (anC 1) pX iX = dg.id X ∧
      dg.comp (zero_add (-1)) pY iX = 0 ∧
      dg.comp (add_zero 1) pX iY = 0 ∧
      dg.comp (zero_add 0) iY pY + dg.comp (naC 1) iX pX = dg.id K ∧
      Cocycle.homOf ⟨pX.comp (shToC X.1 1) (anC 1), hw⟩ =
        (CochainComplex.mappingCone.triangle φ).mor₃ := by
  intro dg φ K iY pY iX pX
  have hfφ : Cochain.ofHom φ = f.1 := Cocycle.cochain_ofHom_homOf_eq_coe ⟨f.1, f.2⟩
  have hpX0 : δ 1 2 pX = 0 := by
    change δ 1 2 (-(CochainComplex.mappingCone.fst φ).1) = 0
    rw [δ_neg, (Cocycle.mem_iff 1 2 rfl _).mp (CochainComplex.mappingCone.fst φ).2, neg_zero]
  have hiY : iY ∈ cocycle0 dg Y K := δ_ofHom (CochainComplex.mappingCone.inr φ)
  have hw : δ 0 1 (pX.comp (shToC X.1 1) (anC 1)) = 0 := by
    rw [δ_comp pX (shToC X.1 1) (anC 1) 2 (-1 + 1) 1
      (zero_add 1) rfl rfl, hpX0, d_shTo, Cochain.comp_zero, Cochain.zero_comp,
      smul_zero, add_zero]
  refine ⟨hiY, hw, hpX0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change δ (-1) 0 (-CochainComplex.mappingCone.inl φ) =
      -f.1.comp (Cochain.ofHom (CochainComplex.mappingCone.inr φ)) (zero_add 0)
    rw [δ_neg, CochainComplex.mappingCone.δ_inl, ← hfφ, Cochain.ofHom_comp]
  · change δ 0 1 (CochainComplex.mappingCone.snd φ) =
      (-(CochainComplex.mappingCone.fst φ).1).comp f.1 (add_zero 1)
    rw [CochainComplex.mappingCone.δ_snd, ← hfφ, Cochain.neg_comp]
  · exact CochainComplex.mappingCone.inr_snd φ
  · change (-CochainComplex.mappingCone.inl φ).comp (-(CochainComplex.mappingCone.fst φ).1)
      (naC 1) = _
    rw [Cochain.neg_comp, Cochain.comp_neg, neg_neg, CochainComplex.mappingCone.inl_fst]; rfl
  · change (-CochainComplex.mappingCone.inl φ).comp (CochainComplex.mappingCone.snd φ)
      (add_zero (-1)) = 0
    rw [Cochain.neg_comp, CochainComplex.mappingCone.inl_snd, neg_zero]
  · change (Cochain.ofHom (CochainComplex.mappingCone.inr φ)).comp
      (-(CochainComplex.mappingCone.fst φ).1) (zero_add 1) = 0
    rw [Cochain.comp_neg, CochainComplex.mappingCone.inr_fst, neg_zero]
  · change (CochainComplex.mappingCone.snd φ).comp
        (Cochain.ofHom (CochainComplex.mappingCone.inr φ)) (add_zero 0) +
      (-(CochainComplex.mappingCone.fst φ).1).comp (-CochainComplex.mappingCone.inl φ) (anC 1) = _
    rw [Cochain.neg_comp, Cochain.comp_neg, neg_neg, add_comm]
    exact CochainComplex.mappingCone.id φ
  · ext p
    change (pX.comp (shToC X.1 1) (anC 1)).v p p (add_zero p) =
      ((-CochainComplex.mappingCone.fst φ).rightShift 1 0 (zero_add 1)).1.v p p (add_zero p)
    rw [Cochain.comp_v _ _ (anC 1) p (p + 1) p rfl (by omega)]
    exact (Cochain.rightShift_v (-(CochainComplex.mappingCone.fst φ).1) 1 0 (zero_add 1) p p
      (add_zero p) (p + 1) rfl).symm
lemma cocShH {C : Type (u + 1)} [Category.{u} C] [Preadditive C]
    {X Y : cCh C ℤ} (n : ℤ) (f : Cocycle X Y 0)
    (hfn : δ 0 1 (((shFrC X n).comp f.1 (add_zero n)).comp (shToC Y n) (anC n)) = 0) :
    Cocycle.homOf ⟨_, hfn⟩ = (Cocycle.homOf f)⟦n⟧' := by
  ext p; change (((shFrC X n).comp f.1 (add_zero n)).comp
    (shToC Y n) (anC n)).v p p (add_zero p) =
    (f.1.v (p + n) (p + n) (add_zero _))
  rw [Cochain.comp_v _ _ (anC n) p (p + n) p rfl (by omega),
    Cochain.comp_v _ _ (add_zero n) p (p + n) (p + n) rfl (add_zero _)]
  dsimp [shFrC, shToC]
  change (𝟙 (X.X (p + n)) ≫ f.1.v (p + n) (p + n) (add_zero _)) ≫ 𝟙 (Y.X (p + n)) = _
  simp
open scoped ZeroObject in
def zCpx (C : Type (u + 1)) [Category.{u} C] [Preadditive C] [HasZeroObject C] : cCh C ℤ :=
  (CochainComplex.singleFunctor C (0 : ℤ)).obj 0
open scoped ZeroObject in
lemma isZzCpx (C : Type (u + 1)) [Category.{u} C] [Preadditive C]
    [HasZeroObject C] (n : ℤ) : IsZero ((zCpx C).X n) := by
  by_cases hn : n = 0
  · subst hn
    exact IsZero.of_iso (isZero_zero C) (HomologicalComplex.singleObjXSelf (cUp ℤ) 0 (0 : C))
  · exact HomologicalComplex.isZero_single_obj_X (cUp ℤ) 0 (0 : C) n hn
def subDGE (k : Type u) [Field k] {C : Type (u + 1)} [Category.{u} C] [Abelian C] [Linear k C]
    [HasDerivedCategory.{u + 1} C]
    (P : ObjectProperty (dCt C)) [P.IsTriangulated]
    (S : cCh C ℤ → Prop)
    (h0 : S (zCpx C))
    (hshift : ∀ K, S K → ∀ n : ℤ, S (K⟦n⟧))
    (hcone : ∀ {X Y : cCh C ℤ} (φ : X ⟶ Y), S X → S Y → S (mCn φ))
    (hKInj : ∀ K, S K → K.IsKInjective)
    (hP : ∀ K, S K → P (DerivedCategory.Q.obj K))
    (hess : ∀ Z : dCt C, P Z → ∃ K, S K ∧ Nonempty (DerivedCategory.Q.obj K ≅ Z)) :
    DGEnhancement k P.FullSubcategory where
  dg := fullDG k S
  zeroObj := ⟨zCpx C, h0⟩
  hom_zero_subsingleton X p := by
    refine ⟨⟨fun a b => Cochain.ext _ _ fun i j hij =>
        (isZzCpx C i).eq_of_src (a.v i j hij) (b.v i j hij)⟩,
      ⟨fun a b => Cochain.ext _ _ fun i j hij =>
        (isZzCpx C j).eq_of_tgt (a.v i j hij) (b.v i j hij)⟩⟩
  shiftObj X n := ⟨X.1⟦n⟧, hshift X.1 X.2 n⟩
  shiftTo X n := shToC X.1 n
  shiftFrom X n := shFrC X.1 n
  d_shiftTo X n := d_shTo X.1 n
  d_shiftFrom X n := d_shFr X.1 n
  shiftFrom_shiftTo X n := shToFr X.1 n
  shiftTo_shiftFrom X n := shFrTo X.1 n
  toT X := ⟨DerivedCategory.Q.obj X.1, hP X.1 X.2⟩
  mapT {X Y} :=
    { toFun := fun f => oHM (cocToD k X.1 Y.1 f)
      map_add' := fun f₁ f₂ => by ext; exact map_add (cocToD k X.1 Y.1) f₁ f₂
      map_smul' := fun c f => by ext; exact map_smul (cocToD k X.1 Y.1) c f }
  mapT_id X := by
    ext
    have h1 : Cocycle.homOf (⟨Cochain.ofHom (𝟙 X.1), δ_ofHom (𝟙 X.1)⟩ : Cocycle X.1 X.1 0) =
        𝟙 X.1 := Cocycle.homOf_ofHom_eq_self (𝟙 X.1)
    exact (congrArg DerivedCategory.Q.map h1).trans (DerivedCategory.Q.map_id X.1)
  mapT_comp g f hgf := by
    ext
    have hc : Cocycle.homOf (⟨f.1.comp g.1 (add_zero 0), hgf⟩ : Cocycle _ _ 0) =
        Cocycle.homOf ⟨f.1, f.2⟩ ≫ Cocycle.homOf ⟨g.1, g.2⟩ := by
      refine HomologicalComplex.Hom.ext (funext fun p =>
        Cochain.comp_v f.1 g.1 (add_zero 0) p p p (add_zero p) (add_zero p))
    exact (congrArg DerivedCategory.Q.map hc).trans (DerivedCategory.Q.map_comp _ _)
  mapT_surjective {X Y} g := by
    have := hKInj Y.1 Y.2
    obtain ⟨f, hf⟩ := (c2Ds k X.1 Y.1).1 g.hom
    exact ⟨f, ObjectProperty.hom_ext _ hf⟩
  mapT_eq_zero_iff {X Y} f := by
    have := hKInj Y.1 Y.2
    refine Iff.trans ?_ ((c2Ds k X.1 Y.1).2 f)
    refine ⟨fun h => ?_, fun h => ObjectProperty.hom_ext _ h⟩
    exact congrArg (fun φ : (⟨_, hP X.1 X.2⟩ : P.FullSubcategory) ⟶ ⟨_, hP Y.1 Y.2⟩ => φ.hom) h
  toT_essSurj Z := by
    obtain ⟨K, hK, ⟨e⟩⟩ := hess Z.1 Z.2
    exact ⟨⟨K, hK⟩, ⟨P.isoMk e⟩⟩
  shiftIso X n := P.isoMk (((DerivedCategory.Q.commShiftIso n).app X.1) ≪≫
      ((P.ι.commShiftIso n).app ⟨DerivedCategory.Q.obj X.1, hP X.1 X.2⟩).symm)
  shiftIso_natural {X Y} n f hfn := by
    apply ObjectProperty.hom_ext
    have hcs := cocShH n ⟨f.1, f.2⟩ hfn
    have h1 : DerivedCategory.Q.map (Cocycle.homOf ⟨_, hfn⟩) ≫
        (DerivedCategory.Q.commShiftIso n).hom.app Y.1 =
        (DerivedCategory.Q.commShiftIso n).hom.app X.1 ≫
          (DerivedCategory.Q.map (Cocycle.homOf ⟨f.1, f.2⟩))⟦n⟧' :=
      (congrArg (fun q => DerivedCategory.Q.map q ≫
          (DerivedCategory.Q.commShiftIso n).hom.app Y.1) hcs).trans
        ((DerivedCategory.Q.commShiftIso n).hom.naturality (Cocycle.homOf ⟨f.1, f.2⟩))
    let zX : P.FullSubcategory := ⟨DerivedCategory.Q.obj X.1, hP X.1 X.2⟩
    let zY : P.FullSubcategory := ⟨DerivedCategory.Q.obj Y.1, hP Y.1 Y.2⟩
    have h2 : (DerivedCategory.Q.map (Cocycle.homOf ⟨f.1, f.2⟩))⟦n⟧' ≫
        (P.ι.commShiftIso n).inv.app zY =
        (P.ι.commShiftIso n).inv.app zX ≫ P.ι.map ((P.homMk (cocToD k X.1 Y.1 f) : zX ⟶ zY)⟦n⟧') :=
      (P.ι.commShiftIso n).inv.naturality (P.homMk (cocToD k X.1 Y.1 f) : zX ⟶ zY)
    exact (cAs (DerivedCategory.Q.map (Cocycle.homOf ⟨_, hfn⟩))
        ((DerivedCategory.Q.commShiftIso n).hom.app Y.1)
        ((P.ι.commShiftIso n).inv.app zY)).symm.trans
      ((congrArg (· ≫ (P.ι.commShiftIso n).inv.app zY) h1).trans
        ((cAs ((DerivedCategory.Q.commShiftIso n).hom.app X.1) _ _).trans
          ((congrArg ((DerivedCategory.Q.commShiftIso n).hom.app X.1 ≫ ·) h2).trans
            (cAs ((DerivedCategory.Q.commShiftIso n).hom.app X.1)
              ((P.ι.commShiftIso n).inv.app zX) _).symm)))
  has_cone {X Y} f := by
    let φ : X.1 ⟶ Y.1 := Cocycle.homOf ⟨f.1, f.2⟩
    obtain ⟨hiY, hw, h1, h2, h3, h4, h5, h6, h7, h8, hmor3⟩ := cpxCone k hcone f
    refine ⟨⟨mCn φ, hcone φ X.2 Y.2⟩, Cochain.ofHom (CochainComplex.mappingCone.inr φ),
      CochainComplex.mappingCone.snd φ,
      -CochainComplex.mappingCone.inl φ,
      -(CochainComplex.mappingCone.fst φ).1,
      hiY, hw, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
    have hinr : Cocycle.homOf (⟨Cochain.ofHom (CochainComplex.mappingCone.inr φ), hiY⟩ :
        Cocycle _ _ 0) = CochainComplex.mappingCone.inr φ :=
      Cocycle.homOf_ofHom_eq_self _
    let zX : P.FullSubcategory := ⟨DerivedCategory.Q.obj X.1, hP X.1 X.2⟩
    change tMk (DerivedCategory.Q.map φ)
        (DerivedCategory.Q.map
          (Cocycle.homOf ⟨Cochain.ofHom (CochainComplex.mappingCone.inr φ), hiY⟩))
        ((DerivedCategory.Q.map (Cocycle.homOf ⟨_, hw⟩) ≫
          ((DerivedCategory.Q.commShiftIso 1).hom.app X.1 ≫ (P.ι.commShiftIso 1).inv.app zX)) ≫
          (P.ι.commShiftIso 1).hom.app zX) ∈
      distTriang (dCt C)
    have hcid : ((DerivedCategory.Q.map (Cocycle.homOf ⟨_, hw⟩) ≫
          ((DerivedCategory.Q.commShiftIso 1).hom.app X.1 ≫ (P.ι.commShiftIso 1).inv.app zX)) ≫
          (P.ι.commShiftIso 1).hom.app zX) =
        DerivedCategory.Q.map (Cocycle.homOf ⟨_, hw⟩) ≫
          (DerivedCategory.Q.commShiftIso 1).hom.app X.1 := by
      have hi : (P.ι.commShiftIso 1).inv.app zX ≫ (P.ι.commShiftIso 1).hom.app zX =
          𝟙 ((DerivedCategory.Q.obj X.1)⟦(1 : ℤ)⟧) :=
        (P.ι.commShiftIso 1).inv_hom_id_app zX
      exact (cAs _ _ _).trans (congrArg (DerivedCategory.Q.map (Cocycle.homOf ⟨_, hw⟩) ≫ ·)
          ((cAs _ _ _).trans
            ((congrArg ((DerivedCategory.Q.commShiftIso 1).hom.app X.1 ≫ ·) hi).trans (cId _))))
    rw [hcid, hinr, hmor3]; exact DerivedCategory.mappingCone_triangle_distinguished φ
def modDGE (k : Type u) [Field k] [HasDerivedCategory.{u + 1} (ModuleCat.{u} k)] :
    DGEnhancement k (dCt (ModuleCat.{u} k)) where
  dg := fullDG k (fun _ : cCh (ModuleCat.{u} k) ℤ => True)
  zeroObj := ⟨zCpx (ModuleCat.{u} k), trivial⟩
  hom_zero_subsingleton X p := ⟨⟨fun a b => Cochain.ext _ _ fun i j hij =>
        (isZzCpx _ i).eq_of_src (a.v i j hij) (b.v i j hij)⟩,
     ⟨fun a b => Cochain.ext _ _ fun i j hij =>
        (isZzCpx _ j).eq_of_tgt (a.v i j hij) (b.v i j hij)⟩⟩
  shiftObj X n := ⟨X.1⟦n⟧, trivial⟩
  shiftTo X n := shToC X.1 n
  shiftFrom X n := shFrC X.1 n
  d_shiftTo X n := d_shTo X.1 n
  d_shiftFrom X n := d_shFr X.1 n
  shiftFrom_shiftTo X n := shToFr X.1 n
  shiftTo_shiftFrom X n := shFrTo X.1 n
  toT X := DerivedCategory.Q.obj X.1
  mapT {X Y} := cocToD k X.1 Y.1
  mapT_id X := (congrArg DerivedCategory.Q.map (Cocycle.homOf_ofHom_eq_self (𝟙 X.1))).trans
    (DerivedCategory.Q.map_id X.1)
  mapT_comp g f hgf := by
    have hc : Cocycle.homOf (⟨f.1.comp g.1 (add_zero 0), hgf⟩ : Cocycle _ _ 0) =
        Cocycle.homOf ⟨f.1, f.2⟩ ≫ Cocycle.homOf ⟨g.1, g.2⟩ := by
      refine HomologicalComplex.Hom.ext (funext fun p =>
        Cochain.comp_v f.1 g.1 (add_zero 0) p p p (add_zero p) (add_zero p))
    exact (congrArg DerivedCategory.Q.map hc).trans (DerivedCategory.Q.map_comp _ _)
  mapT_surjective {X Y} :=
    have := kInjFld k Y.1
    (c2Ds k X.1 Y.1).1
  mapT_eq_zero_iff {X Y} :=
    have := kInjFld k Y.1
    (c2Ds k X.1 Y.1).2
  toT_essSurj Z := ⟨⟨DerivedCategory.Q.objPreimage Z, trivial⟩,
    ⟨DerivedCategory.Q.objObjPreimageIso Z⟩⟩
  shiftIso X n := (DerivedCategory.Q.commShiftIso n).app X.1
  shiftIso_natural {X Y} n f hfn := (congrArg (fun q => DerivedCategory.Q.map q ≫
        (DerivedCategory.Q.commShiftIso n).hom.app Y.1)
      (cocShH n ⟨f.1, f.2⟩ hfn)).trans
      ((DerivedCategory.Q.commShiftIso n).hom.naturality (Cocycle.homOf ⟨f.1, f.2⟩))
  has_cone {X Y} f := by
    let φ : X.1 ⟶ Y.1 := Cocycle.homOf ⟨f.1, f.2⟩
    obtain ⟨hiY, hw, h1, h2, h3, h4, h5, h6, h7, h8, hmor3⟩ := cpxCone k (fun _ _ _ => trivial) f
    refine ⟨⟨mCn φ, trivial⟩, Cochain.ofHom (CochainComplex.mappingCone.inr φ),
      CochainComplex.mappingCone.snd φ,
      -CochainComplex.mappingCone.inl φ,
      -(CochainComplex.mappingCone.fst φ).1,
      hiY, hw, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
    have hinr : Cocycle.homOf (⟨Cochain.ofHom (CochainComplex.mappingCone.inr φ), hiY⟩ :
        Cocycle _ _ 0) = CochainComplex.mappingCone.inr φ :=
      Cocycle.homOf_ofHom_eq_self _
    change tMk (DerivedCategory.Q.map φ)
      (DerivedCategory.Q.map (Cocycle.homOf ⟨_, hiY⟩))
      (DerivedCategory.Q.map (Cocycle.homOf ⟨_, hw⟩) ≫
        (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app X.1) ∈ distTriang _
    rw [hinr, hmor3]; exact DerivedCategory.mappingCone_triangle_distinguished φ
def repPost (k : Type u) [Field k] {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]
    (I K L : cCh C ℤ) (p : ℤ) :
    Cochain K L p →ₗ[k] Cochain (hCx k I K) (hCx k I L) p where
  toFun γ := Cochain.mk fun q r hqr => mHm
    { toFun := fun (α : Cochain I K q) => α.comp γ hqr
      map_add' := fun α₁ α₂ => Cochain.add_comp α₁ α₂ γ hqr
      map_smul' := fun c α => Cochain.smul_comp c α γ hqr }
  map_add' γ₁ γ₂ := Cochain.ext _ _ fun q r hqr => by
    apply mEx; apply lEx; intro (α : Cochain I K q); exact Cochain.comp_add α γ₁ γ₂ hqr
  map_smul' c γ := Cochain.ext _ _ fun q r hqr => by
    apply mEx; apply lEx; intro (α : Cochain I K q); exact Cochain.comp_smul α c γ hqr
def repDGF (k : Type u) [Field k] {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]
    (S : cCh C ℤ → Prop) (I : cCh C ℤ) :
    DGFunctor (fullDG k S) (fullDG k (fun _ : cCh (ModuleCat.{u} k) ℤ => True)) where
  obj K := ⟨hCx k I K.1, trivial⟩
  map K L :=
    { f := fun p => mHm (repPost k I K.1 L.1 p)
      comm' := fun p p1 hp => by
        change p + 1 = p1 at hp; subst hp; apply mEx; apply lEx; intro (γ : Cochain K.1 L.1 p)
        refine Cochain.ext _ _ fun q r hqr => ?_
        let K0 : cCh C ℤ := K.1
        let L0 : cCh C ℤ := L.1
        change (δ p (p + 1) (repPost k I K0 L0 p γ)).v q r hqr =
          (repPost k I K0 L0 (p + 1) (δ p (p + 1) γ)).v q r hqr
        rw [δ_v p (p + 1) rfl _ q r hqr (q + p) (q + 1) (by omega) rfl]
        apply mEx; apply lEx; intro (α : Cochain I K0 q)
        simp only [repPost, LinearMap.coe_mk, AddHom.coe_mk,
          ModuleCat.hom_add, ModuleCat.hom_comp, Units.smul_def, ModuleCat.hom_zsmul]
        change δ (q + p) r (α.comp γ rfl) +
            ((p + 1).negOnePow : ℤ) • (δ q (q + 1) α).comp γ (by omega) =
          α.comp (δ p (p + 1) γ) hqr
        rw [δ_comp α γ rfl (q + 1) (p + 1) r (by omega) rfl rfl, Units.smul_def]
        have hs : ((p + 1).negOnePow : ℤ) = -(p.negOnePow : ℤ) := by simp [Int.negOnePow_add]
        rw [hs, neg_zsmul, add_assoc, anC, add_zero] }
  map_id K := Cochain.ext _ _ fun q r hqr => by
    have hqr' : q = r := by omega
    subst hqr'; apply mEx; apply lEx; intro (α : Cochain I K.1 q)
    change α.comp (Cochain.ofHom (𝟙 K.1)) (add_zero q) = α
    simp
  map_comp {X Y Z} p q pq h g f := Cochain.ext _ _ fun a b hab => by
    let X0 : cCh C ℤ := X.1
    let Y0 : cCh C ℤ := Y.1
    let Z0 : cCh C ℤ := Z.1
    let g0 : Cochain Y0 Z0 p := g
    let f0 : Cochain X0 Y0 q := f
    apply mEx; apply lEx; intro (α : Cochain I X0 a)
    change α.comp (f0.comp g0 ((add_comm q p).trans h)) hab =
      (((repPost k I X0 Y0 q f0).comp (repPost k I Y0 Z0 p g0)
        ((add_comm q p).trans h)).v a b hab).hom α
    rw [Cochain.comp_v _ _ ((add_comm q p).trans h) a (a + q) b rfl (by omega)]
    exact (Cochain.comp_assoc α f0 g0 rfl ((add_comm q p).trans h)
      (by rw [add_assoc, add_comm q p, h, hab])).symm
section InducedExactFunctor
variable {k : Type u} [Field k]
  {T : Type (u + 1)} [Category.{u + 1} T] [Preadditive T] [Linear k T] [HasZeroObject T]
  [HasShift T ℤ] [∀ n : ℤ, (shF T n).Additive] [Pretriangulated T]
  {T' : Type (u + 1)} [Category.{u + 1} T'] [Preadditive T'] [Linear k T'] [HasZeroObject T']
  [HasShift T' ℤ] [∀ n : ℤ, (shF T' n).Additive] [Pretriangulated T']
lemma dg_coc {A : DGCategory.{u} k} {X Y Z : A.Obj} (g : cocycle0 A Y Z) (f : cocycle0 A X Y) :
    A.comp (zero_add 0) g.1 f.1 ∈ cocycle0 A X Z := by
  change ((A.hom X Z).d 0 1).hom (A.comp (zero_add 0) g.1 f.1) = 0
  rw [A.d_comp (zero_add 0) (zero_add 1) (zero_add 1) (zero_add 1) (add_zero 1) (zero_add 1)
    g.1 f.1]
  have hg : ((A.hom Y Z).d 0 1).hom g.1 = 0 := g.2
  have hf : ((A.hom X Y).d 0 1).hom f.1 = 0 := f.2
  rw [hg, hf, map_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero]
lemma dgF_d {A B : DGCategory.{u} k} (Phi : DGFunctor A B) {X Y : A.Obj}
    (p q : ℤ) (z : (A.hom X Y).X p) :
    ((B.hom (Phi.obj X) (Phi.obj Y)).d p q).hom (((Phi.map X Y).f p).hom z) =
      ((Phi.map X Y).f q).hom (((A.hom X Y).d p q).hom z) :=
  congrArg (fun r => (ModuleCat.Hom.hom r) z) ((Phi.map X Y).comm p q)
lemma dgF_coc {A B : DGCategory.{u} k} (Phi : DGFunctor A B) {X Y : A.Obj} (f : cocycle0 A X Y) :
    ((Phi.map X Y).f 0).hom f.1 ∈ cocycle0 B (Phi.obj X) (Phi.obj Y) := by
  change ((B.hom _ _).d 0 1).hom (((Phi.map X Y).f 0).hom f.1) = 0
  rw [dgF_d, show ((A.hom X Y).d 0 1).hom f.1 = 0 from f.2, map_zero]
def h0Map (E : DGEnhancement k T) (E' : DGEnhancement k T')
    (Phi : DGFunctor E.dg E'.dg) {X Y : E.dg.Obj} (u : E.toT X ⟶ E.toT Y) :
    E'.toT (Phi.obj X) ⟶ E'.toT (Phi.obj Y) :=
  let f := (E.mapT_surjective u).choose
  E'.mapT ⟨((Phi.map X Y).f 0).hom f.1, dgF_coc Phi f⟩
lemma h0mT (E : DGEnhancement k T) (E' : DGEnhancement k T')
    (Phi : DGFunctor E.dg E'.dg) {X Y : E.dg.Obj} (f : cocycle0 E.dg X Y) :
    h0Map E E' Phi (E.mapT f) = E'.mapT ⟨((Phi.map X Y).f 0).hom f.1, dgF_coc Phi f⟩ := by
  let f' := (E.mapT_surjective (E.mapT f)).choose
  have hsub : E.mapT (f' - f) = 0 := by
    rw [map_sub, (E.mapT_surjective (E.mapT f)).choose_spec, sub_self]
  obtain ⟨z, hz⟩ := (E.mapT_eq_zero_iff (f' - f)).mp hsub
  apply sub_eq_zero.mp; change E'.mapT ⟨((Phi.map X Y).f 0).hom f'.1, _⟩ -
    E'.mapT ⟨((Phi.map X Y).f 0).hom f.1, _⟩ = 0
  rw [← map_sub, E'.mapT_eq_zero_iff]; refine ⟨((Phi.map X Y).f (-1)).hom z, ?_⟩
  change ((E'.dg.hom _ _).d (-1) 0).hom (((Phi.map X Y).f (-1)).hom z) =
    ((Phi.map X Y).f 0).hom f'.1 - ((Phi.map X Y).f 0).hom f.1
  rw [dgF_d, ← map_sub]; exact congrArg ((Phi.map X Y).f 0).hom hz
lemma h0Map_id (E : DGEnhancement k T) (E' : DGEnhancement k T')
    (Phi : DGFunctor E.dg E'.dg) (X : E.dg.Obj) :
    h0Map E E' Phi (𝟙 (E.toT X)) = 𝟙 (E'.toT (Phi.obj X)) := by
  rw [← E.mapT_id X, h0mT]
  have hid : (⟨((Phi.map X X).f 0).hom (E.dg.id X), dgF_coc Phi ⟨E.dg.id X, E.dg.d_id X⟩⟩ :
      cocycle0 E'.dg (Phi.obj X) (Phi.obj X)) = ⟨E'.dg.id _, E'.dg.d_id _⟩ :=
    sEt (Phi.map_id X)
  rw [hid, E'.mapT_id]
lemma h0Map_comp (E : DGEnhancement k T) (E' : DGEnhancement k T')
    (Phi : DGFunctor E.dg E'.dg) {X Y Z : E.dg.Obj}
    (u : E.toT X ⟶ E.toT Y) (v : E.toT Y ⟶ E.toT Z) :
    h0Map E E' Phi (u ≫ v) = h0Map E E' Phi u ≫ h0Map E E' Phi v := by
  obtain ⟨f, rfl⟩ := E.mapT_surjective u
  obtain ⟨g, rfl⟩ := E.mapT_surjective v
  rw [← E.mapT_comp g f (dg_coc g f), h0mT, h0mT, h0mT, ← E'.mapT_comp _ _ (dg_coc _ _)]
  exact congrArg E'.mapT (sEt (Phi.map_comp (zero_add 0) g.1 f.1))
lemma h0Map_add (E : DGEnhancement k T) (E' : DGEnhancement k T')
    (Phi : DGFunctor E.dg E'.dg) {X Y : E.dg.Obj} (u₁ u₂ : E.toT X ⟶ E.toT Y) :
    h0Map E E' Phi (u₁ + u₂) = h0Map E E' Phi u₁ + h0Map E E' Phi u₂ := by
  obtain ⟨f₁, rfl⟩ := E.mapT_surjective u₁
  obtain ⟨f₂, rfl⟩ := E.mapT_surjective u₂
  rw [← map_add, h0mT, h0mT, h0mT, ← map_add]
  exact congrArg E'.mapT (sEt (map_add ((Phi.map X Y).f 0).hom f₁.1 f₂.1))
lemma h0Map_smul (E : DGEnhancement k T) (E' : DGEnhancement k T')
    (Phi : DGFunctor E.dg E'.dg) {X Y : E.dg.Obj} (c : k) (u : E.toT X ⟶ E.toT Y) :
    h0Map E E' Phi (c • u) = c • h0Map E E' Phi u := by
  obtain ⟨f, rfl⟩ := E.mapT_surjective u
  rw [← map_smul, h0mT, h0mT, ← map_smul]
  exact congrArg E'.mapT (sEt (map_smul ((Phi.map X Y).f 0).hom c f.1))
def h0MapIso (E : DGEnhancement k T) (E' : DGEnhancement k T')
    (Phi : DGFunctor E.dg E'.dg) {X Y : E.dg.Obj} (e : E.toT X ≅ E.toT Y) :
    E'.toT (Phi.obj X) ≅ E'.toT (Phi.obj Y) where
  hom := h0Map E E' Phi e.hom
  inv := h0Map E E' Phi e.inv
  hom_inv_id := by rw [← h0Map_comp, e.hom_inv_id, h0Map_id]
  inv_hom_id := by rw [← h0Map_comp, e.inv_hom_id, h0Map_id]
def indF (E : DGEnhancement k T) (E' : DGEnhancement k T')
    (Phi : DGFunctor E.dg E'.dg) : T ⥤ T' where
  obj Z := E'.toT (Phi.obj (E.toT_essSurj Z).choose)
  map {Z₁ Z₂} u :=
    let e₁ := (E.toT_essSurj Z₁).choose_spec.some
    let e₂ := (E.toT_essSurj Z₂).choose_spec.some
    h0Map E E' Phi (e₁.hom ≫ u ≫ e₂.inv)
  map_id Z := by simp [h0Map_id]
  map_comp u v := by simp [← h0Map_comp]
def indA (E : DGEnhancement k T) (E' : DGEnhancement k T')
    (Phi : DGFunctor E.dg E'.dg) (X : E.dg.Obj) :
    E'.toT (Phi.obj X) ≅ (indF E E' Phi).obj (E.toT X) :=
  h0MapIso E E' Phi (E.toT_essSurj (E.toT X)).choose_spec.some.symm
lemma indA_nat (E : DGEnhancement k T) (E' : DGEnhancement k T')
    (Phi : DGFunctor E.dg E'.dg) {X Y : E.dg.Obj} (u : E.toT X ⟶ E.toT Y) :
    h0Map E E' Phi u ≫ (indA E E' Phi Y).hom = (indA E E' Phi X).hom ≫ (indF E E' Phi).map u := by
  dsimp [indA, h0MapIso, indF]; rw [← h0Map_comp, ← h0Map_comp]; simp
private instance indF_add (E : DGEnhancement k T) (E' : DGEnhancement k T')
    (Phi : DGFunctor E.dg E'.dg) : (indF E E' Phi).Additive where
  map_add := by
    intro Z₁ Z₂ u₁ u₂; change h0Map E E' Phi (_ ≫ (u₁ + u₂) ≫ _) = _
    rw [Preadditive.add_comp, Preadditive.comp_add, h0Map_add]; rfl
private instance indF_lin (E : DGEnhancement k T) (E' : DGEnhancement k T')
    (Phi : DGFunctor E.dg E'.dg) : (indF E E' Phi).Linear k where
  map_smul := by
    intro Z₁ Z₂ u c; change h0Map E E' Phi (_ ≫ (c • u) ≫ _) = _
    rw [Linear.smul_comp, Linear.comp_smul, h0Map_smul]; rfl
lemma pSh_coc (E : DGEnhancement k T) (E' : DGEnhancement k T')
    (Phi : DGFunctor E.dg E'.dg) (X : E.dg.Obj) (n : ℤ) :
    E'.dg.comp (naC n) (E'.shiftTo (Phi.obj X) n)
      (((Phi.map (E.shiftObj X n) X).f n).hom (E.shiftFrom X n)) ∈
      cocycle0 E'.dg (Phi.obj (E.shiftObj X n)) (E'.shiftObj (Phi.obj X) n) := by
  change ((E'.dg.hom _ _).d 0 1).hom _ = 0
  rw [E'.dg.d_comp (naC n) rfl rfl (zero_add 1) (by omega) (by omega),
    E'.d_shiftTo, LinearMap.map_zero, LinearMap.zero_apply, zero_add,
    dgF_d, E.d_shiftFrom, map_zero, map_zero, smul_zero]
lemma pShI_coc (E : DGEnhancement k T) (E' : DGEnhancement k T')
    (Phi : DGFunctor E.dg E'.dg) (X : E.dg.Obj) (n : ℤ) :
    E'.dg.comp (naC n) (((Phi.map X (E.shiftObj X n)).f (-n)).hom (E.shiftTo X n))
      (E'.shiftFrom (Phi.obj X) n) ∈
      cocycle0 E'.dg (E'.shiftObj (Phi.obj X) n) (Phi.obj (E.shiftObj X n)) := by
  change ((E'.dg.hom _ _).d 0 1).hom _ = 0
  rw [E'.dg.d_comp (naC n) rfl rfl (zero_add 1) (by omega) (by omega),
    E'.d_shiftFrom, map_zero, smul_zero, add_zero,
    dgF_d, E.d_shiftTo, map_zero, LinearMap.map_zero, LinearMap.zero_apply]
def pSI (E : DGEnhancement k T) (E' : DGEnhancement k T')
    (Phi : DGFunctor E.dg E'.dg) (X : E.dg.Obj) (n : ℤ) :
    E'.toT (Phi.obj (E.shiftObj X n)) ≅ (E'.toT (Phi.obj X))⟦n⟧ :=
  { hom := E'.mapT ⟨_, pSh_coc E E' Phi X n⟩
    inv := E'.mapT ⟨_, pShI_coc E E' Phi X n⟩
    hom_inv_id := by
      rw [← E'.mapT_comp _ _ (dg_coc _ _), ← E'.mapT_id]; refine congrArg E'.mapT (sEt ?_)
      dsimp; rw [← E'.dg.comp_assoc (naC n) (add_zero n) (naC n) (zero_add 0),
        E'.dg.comp_assoc (anC n) (naC n) (add_zero n) (zero_add n),
        E'.shiftFrom_shiftTo, E'.dg.id_comp, ← Phi.map_comp, E.shiftTo_shiftFrom, Phi.map_id]
    inv_hom_id := by
      rw [← E'.mapT_comp _ _ (dg_coc _ _), ← E'.mapT_id]; refine congrArg E'.mapT (sEt ?_)
      dsimp; rw [← E'.dg.comp_assoc (naC n) (add_zero n) (naC n) (zero_add 0),
        E'.dg.comp_assoc (anC n) (naC n) (add_zero n) (zero_add n),
        ← Phi.map_comp, E.shiftFrom_shiftTo, Phi.map_id, E'.dg.id_comp, E'.shiftTo_shiftFrom] } ≪≫
    E'.shiftIso (Phi.obj X) n
lemma pSh_nat (E : DGEnhancement k T) (E' : DGEnhancement k T')
    (Phi : DGFunctor E.dg E'.dg) {X Y : E.dg.Obj} (n : ℤ) (u : E.toT X ⟶ E.toT Y) :
    h0Map E E' Phi ((E.shiftIso X n).hom ≫ u⟦n⟧' ≫ (E.shiftIso Y n).inv) ≫ (pSI E E' Phi Y n).hom =
      (pSI E E' Phi X n).hom ≫ (h0Map E E' Phi u)⟦n⟧' := by
  obtain ⟨f, rfl⟩ := E.mapT_surjective u
  have hfn : E.dg.comp (naC n) (E.shiftTo Y n) (E.dg.comp (zero_add n) f.1 (E.shiftFrom X n)) ∈
      cocycle0 E.dg (E.shiftObj X n) (E.shiftObj Y n) := by
    change ((E.dg.hom _ _).d 0 1).hom _ = 0
    have hd1 : ((E.dg.hom _ _).d n (n + 1)).hom (E.dg.comp (zero_add n) f.1 (E.shiftFrom X n)) =
        0 := by
      rw [E.dg.d_comp (zero_add n) (zero_add 1) rfl rfl (by omega) (by omega),
        show ((E.dg.hom X Y).d 0 1).hom f.1 = 0 from f.2, E.d_shiftFrom,
        LinearMap.map_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero]
    rw [E.dg.d_comp (naC n) rfl rfl (zero_add 1) (by omega) (by omega),
      E.d_shiftTo, hd1, LinearMap.map_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero]
  have hsn : (E.shiftIso X n).hom ≫ (E.mapT f)⟦n⟧' ≫ (E.shiftIso Y n).inv = E.mapT ⟨_, hfn⟩ := by
    rw [← cAs, ← E.shiftIso_natural n f hfn, cAs, Iso.hom_inv_id, cId]
  rw [hsn, h0mT, h0mT]
  let Pf : cocycle0 E'.dg (Phi.obj X) (Phi.obj Y) := ⟨((Phi.map X Y).f 0).hom f.1, dgF_coc Phi f⟩
  have hPfn : E'.dg.comp (naC n) (E'.shiftTo (Phi.obj Y) n)
      (E'.dg.comp (zero_add n) Pf.1 (E'.shiftFrom (Phi.obj X) n)) ∈
      cocycle0 E'.dg (E'.shiftObj (Phi.obj X) n) (E'.shiftObj (Phi.obj Y) n) := by
    change ((E'.dg.hom _ _).d 0 1).hom _ = 0
    have hd1 : ((E'.dg.hom _ _).d n (n + 1)).hom
        (E'.dg.comp (zero_add n) Pf.1 (E'.shiftFrom (Phi.obj X) n)) = 0 := by
      rw [E'.dg.d_comp (zero_add n) (zero_add 1) rfl rfl (by omega) (by omega),
        show ((E'.dg.hom _ _).d 0 1).hom Pf.1 = 0 from Pf.2, E'.d_shiftFrom,
        LinearMap.map_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero]
    rw [E'.dg.d_comp (naC n) rfl rfl (zero_add 1) (by omega) (by omega),
      E'.d_shiftTo, hd1, LinearMap.map_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero]
  dsimp [pSI]; rw [← cAs, ← E'.mapT_comp _ _ (dg_coc _ _), cAs (E'.mapT ⟨_, pSh_coc E E' Phi X n⟩),
    ← E'.shiftIso_natural n Pf hPfn, ← cAs, ← E'.mapT_comp _ _ (dg_coc _ _)]
  refine congrArg (· ≫ (E'.shiftIso (Phi.obj Y) n).hom) (congrArg E'.mapT (sEt ?_))
  dsimp [Pf]
  have lhs_eq : E'.dg.comp (zero_add 0) (E'.dg.comp (naC n) (E'.shiftTo (Phi.obj Y) n)
        (((Phi.map (E.shiftObj Y n) Y).f n).hom (E.shiftFrom Y n)))
      (((Phi.map (E.shiftObj X n) (E.shiftObj Y n)).f 0).hom (E.dg.comp (naC n) (E.shiftTo Y n)
          (E.dg.comp (zero_add n) f.1 (E.shiftFrom X n)))) =
      E'.dg.comp (naC n) (E'.shiftTo (Phi.obj Y) n)
        (E'.dg.comp (zero_add n) (((Phi.map X Y).f 0).hom f.1)
          (((Phi.map (E.shiftObj X n) X).f n).hom (E.shiftFrom X n))) := by
    rw [Phi.map_comp, Phi.map_comp, ← E'.dg.comp_assoc (naC n) (add_zero n) (naC n) (zero_add 0),
      E'.dg.comp_assoc (anC n) (naC n) (add_zero n) (zero_add n),
      ← Phi.map_comp, E.shiftFrom_shiftTo, Phi.map_id, E'.dg.id_comp]
  have rhs_eq : E'.dg.comp (zero_add 0) (E'.dg.comp (naC n) (E'.shiftTo (Phi.obj Y) n)
        (E'.dg.comp (zero_add n) (((Phi.map X Y).f 0).hom f.1) (E'.shiftFrom (Phi.obj X) n)))
      (E'.dg.comp (naC n) (E'.shiftTo (Phi.obj X) n)
        (((Phi.map (E.shiftObj X n) X).f n).hom (E.shiftFrom X n))) =
      E'.dg.comp (naC n) (E'.shiftTo (Phi.obj Y) n)
        (E'.dg.comp (zero_add n) (((Phi.map X Y).f 0).hom f.1)
          (((Phi.map (E.shiftObj X n) X).f n).hom (E.shiftFrom X n))) := by
    rw [← E'.dg.comp_assoc (naC n) (add_zero n) (naC n) (zero_add 0),
      ← E'.dg.comp_assoc (zero_add n) (add_zero n) (zero_add n) (add_zero n),
      E'.dg.comp_assoc (anC n) (naC n) (add_zero n) (zero_add n),
      E'.shiftFrom_shiftTo, E'.dg.id_comp]
  exact lhs_eq.trans rhs_eq.symm
def iCsI (E : DGEnhancement k T) (E' : DGEnhancement k T') (Phi : DGFunctor E.dg E'.dg) (n : ℤ) :
    shF T n ⋙ indF E E' Phi ≅ indF E E' Phi ⋙ shF T' n :=
  NatIso.ofComponents (fun Z =>
      let X := (E.toT_essSurj Z).choose
      let eX : E.toT X ≅ Z := (E.toT_essSurj Z).choose_spec.some
      ((indF E E' Phi).mapIso (E.shiftIso X n ≪≫ (shF T n).mapIso eX)).symm ≪≫
        (indA E E' Phi (E.shiftObj X n)).symm ≪≫
        pSI E E' Phi X n)
    (fun {Z₁ Z₂} u => by
      let X₁ := (E.toT_essSurj Z₁).choose
      let e₁ : E.toT X₁ ≅ Z₁ := (E.toT_essSurj Z₁).choose_spec.some
      let X₂ := (E.toT_essSurj Z₂).choose
      let e₂ : E.toT X₂ ≅ Z₂ := (E.toT_essSurj Z₂).choose_spec.some
      let v : E.toT X₁ ⟶ E.toT X₂ := e₁.hom ≫ u ≫ e₂.inv
      let F := indF E E' Phi
      change F.map (u⟦n⟧') ≫
          (F.map ((shF T n).map e₂.inv ≫ (E.shiftIso X₂ n).inv) ≫
            (indA E E' Phi (E.shiftObj X₂ n)).inv ≫ (pSI E E' Phi X₂ n).hom) =
        (F.map ((shF T n).map e₁.inv ≫ (E.shiftIso X₁ n).inv) ≫
            (indA E E' Phi (E.shiftObj X₁ n)).inv ≫ (pSI E E' Phi X₁ n).hom) ≫
          (h0Map E E' Phi v)⟦n⟧'
      rw [← cAs, ← F.map_comp]
      have hmid : u⟦n⟧' ≫ (shF T n).map e₂.inv ≫ (E.shiftIso X₂ n).inv =
          ((shF T n).map e₁.inv ≫ (E.shiftIso X₁ n).inv) ≫
            ((E.shiftIso X₁ n).hom ≫ v⟦n⟧' ≫ (E.shiftIso X₂ n).inv) := by
        simp [v, ← CategoryTheory.Functor.map_comp]
      rw [hmid, F.map_comp]; simp only [cAs]
      congr 1
      have ha : F.map ((E.shiftIso X₁ n).hom ≫ v⟦n⟧' ≫ (E.shiftIso X₂ n).inv) ≫
          (indA E E' Phi (E.shiftObj X₂ n)).inv =
          (indA E E' Phi (E.shiftObj X₁ n)).inv ≫
            h0Map E E' Phi ((E.shiftIso X₁ n).hom ≫ v⟦n⟧' ≫ (E.shiftIso X₂ n).inv) := by
        have h := indA_nat E E' Phi ((E.shiftIso X₁ n).hom ≫ v⟦n⟧' ≫ (E.shiftIso X₂ n).inv)
        rw [← cancel_mono (indA E E' Phi (E.shiftObj X₂ n)).hom, cAs,
          cAs, Iso.inv_hom_id, cId, h, Iso.inv_hom_id_assoc]
      rw [← cAs (F.map _), ha, cAs, pSh_nat])
lemma indCsApp (E : DGEnhancement k T) (E' : DGEnhancement k T')
    (Phi : DGFunctor E.dg E'.dg) (X : E.dg.Obj) (n : ℤ) :
    (pSI E E' Phi X n).hom ≫ ((indA E E' Phi X).hom)⟦n⟧' = (indA E E' Phi (E.shiftObj X n)).hom ≫
        (indF E E' Phi).map (E.shiftIso X n).hom ≫
        (iCsI E E' Phi n).hom.app (E.toT X) := by
  let F := indF E E' Phi
  let Y := (E.toT_essSurj (E.toT X)).choose
  let eY : E.toT Y ≅ E.toT X := (E.toT_essSurj (E.toT X)).choose_spec.some
  change (pSI E E' Phi X n).hom ≫ (h0Map E E' Phi eY.inv)⟦n⟧' =
    (indA E E' Phi (E.shiftObj X n)).hom ≫ F.map (E.shiftIso X n).hom ≫
      F.map (eY.inv⟦n⟧' ≫ (E.shiftIso Y n).inv) ≫
      (indA E E' Phi (E.shiftObj Y n)).inv ≫ (pSI E E' Phi Y n).hom
  have h2 := indA_nat E E' Phi ((E.shiftIso X n).hom ≫ eY.inv⟦n⟧' ≫ (E.shiftIso Y n).inv)
  have h3 : h0Map E E' Phi ((E.shiftIso X n).hom ≫ eY.inv⟦n⟧' ≫ (E.shiftIso Y n).inv) =
      (indA E E' Phi (E.shiftObj X n)).hom ≫
        F.map ((E.shiftIso X n).hom ≫ eY.inv⟦n⟧' ≫ (E.shiftIso Y n).inv) ≫
        (indA E E' Phi (E.shiftObj Y n)).inv := by
    rw [← cancel_mono (indA E E' Phi (E.shiftObj Y n)).hom]; simp only [cAs, Iso.inv_hom_id, cId]
    exact h2
  rw [← pSh_nat, h3, F.map_comp]; simp only [cAs]
lemma repCs0 (k : Type u) [Field k] {C : Type (u + 1)} [Category.{u} C] [Abelian C] [Linear k C]
    [HasDerivedCategory.{u + 1} C] [HasDerivedCategory.{u + 1} (ModuleCat.{u} k)]
    (P : ObjectProperty (dCt C)) [P.IsTriangulated]
    (S : cCh C ℤ → Prop) (h0 : S (zCpx C)) (hshift : ∀ K, S K → ∀ n : ℤ, S (K⟦n⟧))
    (hcone : ∀ {X Y} (φ : X ⟶ Y), S X → S Y → S (mCn φ))
    (hKInj : ∀ K, S K → K.IsKInjective) (hP : ∀ K, S K → P (DerivedCategory.Q.obj K))
    (hess : ∀ Z, P Z → ∃ K, S K ∧ Nonempty (DerivedCategory.Q.obj K ≅ Z))
    (I : cCh C ℤ) (X : (fullDG k S).Obj) :
    let E := subDGE k P S h0 hshift hcone hKInj hP hess
    let E' := modDGE k
    let Phi := repDGF k S I
    (pSI E E' Phi X 0).hom = h0Map E E' Phi ((E.shiftIso X 0).hom ≫ (shZ _ ℤ).hom.app (E.toT X)) ≫
        (shZ _ ℤ).inv.app (E'.toT (Phi.obj X)) := by
  intro E E' Phi
  let K0 : cCh C ℤ := X.1
  have hQ0 : (DerivedCategory.Q.commShiftIso (0 : ℤ)).hom.app K0 ≫
      (shZ (dCt C) ℤ).hom.app (DerivedCategory.Q.obj K0) =
      DerivedCategory.Q.map ((shZ (cCh C ℤ) ℤ).hom.app K0) := by
    have ha := congrArg (fun η => η.hom.app K0) ((dQ (C := C)).commShiftIso_zero ℤ)
    dsimp [Functor.CommShift.isoZero] at ha; rw [ha]; simp [cAs]
  let W0 : cCh (ModuleCat.{u} k) ℤ := (Phi.obj X).1
  have hQ0' : (DerivedCategory.Q.commShiftIso (0 : ℤ)).hom.app W0 = DerivedCategory.Q.map
          ((shZ (cCh (ModuleCat.{u} k) ℤ) ℤ).hom.app W0) ≫
        (shZ (dCt (ModuleCat.{u} k)) ℤ).inv.app (DerivedCategory.Q.obj W0) := by
    have ha := congrArg (fun η => η.hom.app W0) ((dQ (C := ModuleCat.{u} k)).commShiftIso_zero ℤ)
    simpa [Functor.CommShift.isoZero] using ha
  let fZero : cocycle0 E.dg (E.shiftObj X 0) X :=
    ⟨Cochain.ofHom ((shZ (cCh C ℤ) ℤ).hom.app K0), δ_ofHom _⟩
  have hE0 : (E.shiftIso X 0).hom ≫ (shZ P.FullSubcategory ℤ).hom.app (E.toT X) =
      E.mapT fZero := by
    apply ObjectProperty.hom_ext; refine Eq.trans ?_
      (hQ0.trans (congrArg DerivedCategory.Q.map (Cocycle.homOf_ofHom_eq_self _).symm))
    have hι0 : (P.ι.commShiftIso (0 : ℤ)).hom.app (E.toT X) =
        P.ι.map ((shZ P.FullSubcategory ℤ).hom.app (E.toT X)) ≫
          (shZ (dCt C) ℤ).inv.app (P.ι.obj (E.toT X)) := by
      simpa [Functor.CommShift.isoZero] using
        congrArg (fun η => η.hom.app (E.toT X)) (P.ι.commShiftIso_zero ℤ)
    have hι0' : (P.ι.commShiftIso (0 : ℤ)).inv.app (E.toT X) ≫
        P.ι.map ((shZ P.FullSubcategory ℤ).hom.app (E.toT X)) =
        (shZ (dCt C) ℤ).hom.app (DerivedCategory.Q.obj K0) := by
      have hid1 : (P.ι.commShiftIso (0 : ℤ)).hom.app (E.toT X) ≫
          (P.ι.commShiftIso (0 : ℤ)).inv.app (E.toT X) = 𝟙 _ :=
        (P.ι.commShiftIso (0 : ℤ)).hom_inv_id_app (E.toT X)
      have hid2 : (shZ (dCt C) ℤ).inv.app (P.ι.obj (E.toT X)) ≫
          (shZ (dCt C) ℤ).hom.app (P.ι.obj (E.toT X)) = 𝟙 _ :=
        (shZ (dCt C) ℤ).inv_hom_id_app (P.ι.obj (E.toT X))
      apply (cancel_epi ((P.ι.commShiftIso (0 : ℤ)).hom.app (E.toT X))).mp
      exact ((cAs _ _ _).symm.trans ((congrArg (· ≫ _) hid1).trans (idC _))).trans
        ((cId _).symm.trans ((congrArg (_ ≫ ·) hid2.symm).trans
            ((cAs _ _ _).symm.trans (congrArg (· ≫ _) hι0.symm))))
    exact (cAs ((DerivedCategory.Q.commShiftIso (0 : ℤ)).hom.app K0)
      ((P.ι.commShiftIso (0 : ℤ)).inv.app (E.toT X))
      (P.ι.map ((shZ P.FullSubcategory ℤ).hom.app (E.toT X)))).trans
      (congrArg ((DerivedCategory.Q.commShiftIso (0 : ℤ)).hom.app K0 ≫ ·) hι0')
  have hrw0 : h0Map E E' Phi ((E.shiftIso X 0).hom ≫ (shZ P.FullSubcategory ℤ).hom.app (E.toT X)) =
      E'.mapT ⟨((Phi.map _ _).f 0).hom fZero.1, dgF_coc Phi fZero⟩ :=
    (congrArg (h0Map E E' Phi) hE0).trans (h0mT E E' Phi fZero)
  rw [hrw0]
  let u0 : (Phi.obj (E.shiftObj X 0)).1 ⟶ W0⟦(0 : ℤ)⟧ := Cocycle.homOf ⟨_, pSh_coc E E' Phi X 0⟩
  let v0 : (Phi.obj (E.shiftObj X 0)).1 ⟶ W0 :=
    Cocycle.homOf ⟨((Phi.map (E.shiftObj X 0) X).f 0).hom fZero.1, dgF_coc Phi fZero⟩
  change DerivedCategory.Q.map u0 ≫ (DerivedCategory.Q.commShiftIso (0 : ℤ)).hom.app W0 =
    DerivedCategory.Q.map v0 ≫ (shZ (dCt (ModuleCat.{u} k)) ℤ).inv.app (DerivedCategory.Q.obj W0)
  rw [hQ0', ← cAs (DerivedCategory.Q.map u0)]
  congr 1
  rw [← DerivedCategory.Q.map_comp]
  congr 1
  ext p (α : Cochain I (X.1⟦(0 : ℤ)⟧) p)
  have hu0 : (u0 ≫ (shZ (cCh (ModuleCat.{u} k) ℤ) ℤ).hom.app W0).f p =
      u0.f p ≫ (W0.XIsoOfEq (add_zero p)).hom := rfl
  have hv := Cochain.comp_v (((Phi.map ⟨X.1⟦(0 : ℤ)⟧, hshift X.1 X.2 0⟩ X).f 0).hom (shFrC X.1 0))
    (shToC W0 0) (add_zero 0) p p p (add_zero p) (add_zero p)
  have hu0' : ((u0 ≫ (shZ (cCh (ModuleCat.{u} k) ℤ) ℤ).hom.app W0).f p).hom
      α = α.comp (shFrC X.1 0) (add_zero p) := by
    have hu1 : (u0.f p).hom α =
        (W0.XIsoOfEq (add_zero p)).inv.hom (α.comp (shFrC X.1 0) (add_zero p)) := by
      change (((((Phi.map ⟨X.1⟦(0 : ℤ)⟧, hshift X.1 X.2 0⟩ X).f 0).hom
        (shFrC X.1 0)).comp (shToC W0 0)
        (add_zero 0)).v p p (add_zero p)).hom α = _
      rw [hv]; rfl
    change (W0.XIsoOfEq (add_zero p)).hom.hom ((u0.f p).hom α) = _
    rw [hu1]
    exact congrArg (fun φ => (ModuleCat.Hom.hom φ) _) (W0.XIsoOfEq (add_zero p)).inv_hom_id
  clear hv
  rw [hu0']; refine Cochain.ext _ _ fun a b hab => ?_
  change (α.comp (shFrC X.1 0) (add_zero p)).v a b hab =
    (α.comp (Cochain.ofHom ((shZ (cCh C ℤ) ℤ).hom.app X.1)) (add_zero p)).v a b hab
  rw [Cochain.comp_v _ _ (add_zero p) a b b hab (add_zero b),
    Cochain.comp_v _ _ (add_zero p) a b b hab (add_zero b), Cochain.ofHom_v]
  rfl
lemma repCsAdd (k : Type u) [Field k] {C : Type (u + 1)} [Category.{u} C] [Abelian C] [Linear k C]
    [HasDerivedCategory.{u + 1} C] [HasDerivedCategory.{u + 1} (ModuleCat.{u} k)]
    (P : ObjectProperty (dCt C)) [P.IsTriangulated]
    (S : cCh C ℤ → Prop) (h0 : S (zCpx C)) (hshift : ∀ K, S K → ∀ n : ℤ, S (K⟦n⟧))
    (hcone : ∀ {X Y} (φ : X ⟶ Y), S X → S Y → S (mCn φ))
    (hKInj : ∀ K, S K → K.IsKInjective) (hP : ∀ K, S K → P (DerivedCategory.Q.obj K))
    (hess : ∀ Z, P Z → ∃ K, S K ∧ Nonempty (DerivedCategory.Q.obj K ≅ Z))
    (I : cCh C ℤ) (X : (fullDG k S).Obj) (a b : ℤ) :
    let E := subDGE k P S h0 hshift hcone hKInj hP hess
    let E' := modDGE k
    let Phi := repDGF k S I
    (pSI E E' Phi X (a + b)).hom ≫ (shd (dCt (ModuleCat.{u} k)) a b).hom.app (E'.toT (Phi.obj X)) =
      h0Map E E' Phi ((E.shiftIso X (a + b)).hom ≫ (shd P.FullSubcategory a b).hom.app (E.toT X) ≫
            ((E.shiftIso X a).inv)⟦b⟧' ≫ (E.shiftIso (E.shiftObj X a) b).inv) ≫
        (pSI E E' Phi (E.shiftObj X a) b).hom ≫
        ((pSI E E' Phi X a).hom)⟦b⟧' := by
  intro E E' Phi
  let K0 : cCh C ℤ := X.1
  let W0 : cCh (ModuleCat.{u} k) ℤ := (Phi.obj X).1
  have hQa' : (DerivedCategory.Q.commShiftIso (a + b)).hom.app W0 ≫
      (shd (dCt (ModuleCat.{u} k)) a b).hom.app (DerivedCategory.Q.obj W0) =
      DerivedCategory.Q.map ((shd _ a b).hom.app W0) ≫
        (DerivedCategory.Q.commShiftIso b).hom.app (W0⟦a⟧) ≫
        ((DerivedCategory.Q.commShiftIso a).hom.app W0)⟦b⟧' := by
    have ha := congrArg (fun η => η.hom.app W0) ((dQ (C := ModuleCat.{u} k)).commShiftIso_add a b)
    dsimp [Functor.CommShift.isoAdd, Functor.CommShift.isoAdd'] at ha
    rw [ha]; simp [shiftFunctorAdd'_eq_shiftFunctorAdd, cAs]
  have hQa : (DerivedCategory.Q.commShiftIso (a + b)).hom.app K0 ≫
      (shd (dCt C) a b).hom.app (DerivedCategory.Q.obj K0) ≫
      ((DerivedCategory.Q.commShiftIso a).inv.app K0)⟦b⟧' ≫
      (DerivedCategory.Q.commShiftIso b).inv.app (K0⟦a⟧) =
      DerivedCategory.Q.map ((shd (cCh C ℤ) a b).hom.app K0) := by
    have ha : (DerivedCategory.Q.commShiftIso (a + b)).hom.app K0 ≫
        (shd (dCt C) a b).hom.app (DerivedCategory.Q.obj K0) =
        DerivedCategory.Q.map ((shd (cCh C ℤ) a b).hom.app K0) ≫
          (DerivedCategory.Q.commShiftIso b).hom.app (K0⟦a⟧) ≫
          ((DerivedCategory.Q.commShiftIso a).hom.app K0)⟦b⟧' := by
      have h0 := congrArg (fun η => η.hom.app K0) ((dQ (C := C)).commShiftIso_add a b)
      dsimp [Functor.CommShift.isoAdd, Functor.CommShift.isoAdd'] at h0
      rw [h0]; simp [shiftFunctorAdd'_eq_shiftFunctorAdd, cAs]
    have hcancel : (DerivedCategory.Q.commShiftIso b).hom.app (K0⟦a⟧) ≫
        ((DerivedCategory.Q.commShiftIso a).hom.app K0)⟦b⟧' ≫
        ((DerivedCategory.Q.commShiftIso a).inv.app K0)⟦b⟧' ≫
        (DerivedCategory.Q.commShiftIso b).inv.app (K0⟦a⟧) = 𝟙 _ := by
      rw [← cAs (((DerivedCategory.Q.commShiftIso a).hom.app K0)⟦b⟧'),
        ← (shF (dCt C) b).map_comp, Iso.hom_inv_id_app,
        (shF (dCt C) b).map_id, idC, Iso.hom_inv_id_app]
    calc (DerivedCategory.Q.commShiftIso (a + b)).hom.app K0 ≫
          (shd (dCt C) a b).hom.app (DerivedCategory.Q.obj K0) ≫
          ((DerivedCategory.Q.commShiftIso a).inv.app K0)⟦b⟧' ≫
          (DerivedCategory.Q.commShiftIso b).inv.app (K0⟦a⟧)
        = ((DerivedCategory.Q.commShiftIso (a + b)).hom.app K0 ≫
            (shd (dCt C) a b).hom.app (DerivedCategory.Q.obj K0)) ≫
            ((DerivedCategory.Q.commShiftIso a).inv.app K0)⟦b⟧' ≫
            (DerivedCategory.Q.commShiftIso b).inv.app (K0⟦a⟧) := by simp only [cAs]
      _ = DerivedCategory.Q.map ((shd (cCh C ℤ) a b).hom.app K0) ≫
            ((DerivedCategory.Q.commShiftIso b).hom.app (K0⟦a⟧) ≫
              ((DerivedCategory.Q.commShiftIso a).hom.app K0)⟦b⟧' ≫
              ((DerivedCategory.Q.commShiftIso a).inv.app K0)⟦b⟧' ≫
              (DerivedCategory.Q.commShiftIso b).inv.app (K0⟦a⟧)) := by
            rw [ha]; simp only [cAs]
      _ = DerivedCategory.Q.map ((shd (cCh C ℤ) a b).hom.app K0) := by
            rw [hcancel]; exact cId _
  let fAdd : cocycle0 E.dg (E.shiftObj X (a + b)) (E.shiftObj (E.shiftObj X a) b) :=
    ⟨Cochain.ofHom ((shd (cCh C ℤ) a b).hom.app K0), δ_ofHom _⟩
  have hEa : (E.shiftIso X (a + b)).hom ≫ (shd P.FullSubcategory a b).hom.app (E.toT X) ≫
      ((E.shiftIso X a).inv)⟦b⟧' ≫ (E.shiftIso (E.shiftObj X a) b).inv =
      E.mapT fAdd := by
    apply ObjectProperty.hom_ext; refine Eq.trans ?_
      (hQa.trans (congrArg DerivedCategory.Q.map (Cocycle.homOf_ofHom_eq_self _).symm))
    let zX : P.FullSubcategory := E.toT X
    let zXa : P.FullSubcategory := E.toT (E.shiftObj X a)
    have hιa : (P.ι.commShiftIso (a + b)).inv.app zX ≫
        P.ι.map ((shd P.FullSubcategory a b).hom.app zX) =
        (shd (dCt C) a b).hom.app (P.ι.obj zX) ≫ ((P.ι.commShiftIso a).inv.app zX)⟦b⟧' ≫
          (P.ι.commShiftIso b).inv.app (zX⟦a⟧) := by
      have h0 := congrArg (fun η => η.hom.app zX) (P.ι.commShiftIso_add a b)
      dsimp [Functor.CommShift.isoAdd, Functor.CommShift.isoAdd'] at h0
      have h0' : (P.ι.commShiftIso (a + b)).hom.app zX ≫ (shd (dCt C) a b).hom.app (P.ι.obj zX) =
          P.ι.map ((shd P.FullSubcategory a b).hom.app zX) ≫ (P.ι.commShiftIso b).hom.app (zX⟦a⟧) ≫
            ((P.ι.commShiftIso a).hom.app zX)⟦b⟧' := by
        rw [h0]; simp [shiftFunctorAdd'_eq_shiftFunctorAdd, cAs]
      have hcan : (P.ι.commShiftIso b).hom.app (zX⟦a⟧) ≫ ((P.ι.commShiftIso a).hom.app zX)⟦b⟧' ≫
          ((P.ι.commShiftIso a).inv.app zX)⟦b⟧' ≫
          (P.ι.commShiftIso b).inv.app (zX⟦a⟧) = 𝟙 _ := by
        rw [← cAs (((P.ι.commShiftIso a).hom.app zX)⟦b⟧'),
          ← (shF (dCt C) b).map_comp, Iso.hom_inv_id_app,
          (shF (dCt C) b).map_id, idC, Iso.hom_inv_id_app]
      apply (cancel_epi ((P.ι.commShiftIso (a + b)).hom.app zX)).mp
      refine (Iso.hom_inv_id_app_assoc (P.ι.commShiftIso (a + b)) zX _).trans ?_
      symm
      calc (P.ι.commShiftIso (a + b)).hom.app zX ≫ (shd (dCt C) a b).hom.app (P.ι.obj zX) ≫
            ((P.ι.commShiftIso a).inv.app zX)⟦b⟧' ≫
            (P.ι.commShiftIso b).inv.app (zX⟦a⟧)
          = ((P.ι.commShiftIso (a + b)).hom.app zX ≫ (shd (dCt C) a b).hom.app (P.ι.obj zX)) ≫
              ((P.ι.commShiftIso a).inv.app zX)⟦b⟧' ≫
              (P.ι.commShiftIso b).inv.app (zX⟦a⟧) := by simp only [cAs]
        _ = P.ι.map ((shd P.FullSubcategory a b).hom.app zX) ≫
              ((P.ι.commShiftIso b).hom.app (zX⟦a⟧) ≫ ((P.ι.commShiftIso a).hom.app zX)⟦b⟧' ≫
                ((P.ι.commShiftIso a).inv.app zX)⟦b⟧' ≫
                (P.ι.commShiftIso b).inv.app (zX⟦a⟧)) := by
              rw [h0']; simp only [cAs]
        _ = P.ι.map ((shd P.FullSubcategory a b).hom.app zX) := by
              rw [hcan]; exact cId _
    let gA : zX⟦a⟧ ⟶ zXa := (E.shiftIso X a).inv
    have hιnat : (P.ι.commShiftIso b).inv.app (zX⟦a⟧) ≫ P.ι.map (gA⟦b⟧') =
        (P.ι.map gA)⟦b⟧' ≫ (P.ι.commShiftIso b).inv.app zXa :=
      ((P.ι.commShiftIso b).inv.naturality gA).symm
    have hstep : (P.ι.commShiftIso (a + b)).inv.app zX ≫
        P.ι.map ((shd P.FullSubcategory a b).hom.app zX) ≫
        P.ι.map (gA⟦b⟧') ≫
        ((P.ι.commShiftIso b).hom.app zXa ≫ (DerivedCategory.Q.commShiftIso b).inv.app (K0⟦a⟧)) =
        (shd (dCt C) a b).hom.app (DerivedCategory.Q.obj K0) ≫
          ((DerivedCategory.Q.commShiftIso a).inv.app K0)⟦b⟧' ≫
          (DerivedCategory.Q.commShiftIso b).inv.app (K0⟦a⟧) := by
      have hgA : (P.ι.commShiftIso a).inv.app zX ≫ P.ι.map gA =
          (DerivedCategory.Q.commShiftIso a).inv.app K0 :=
        Iso.inv_hom_id_app_assoc (P.ι.commShiftIso a) zX _
      have hinvb : (P.ι.commShiftIso b).inv.app zXa ≫ ((P.ι.commShiftIso b).hom.app zXa ≫
            (DerivedCategory.Q.commShiftIso b).inv.app (K0⟦a⟧)) =
          (DerivedCategory.Q.commShiftIso b).inv.app (K0⟦a⟧) :=
        Iso.inv_hom_id_app_assoc (P.ι.commShiftIso b) zXa _
      have hsc : ((P.ι.commShiftIso a).inv.app zX)⟦b⟧' ≫ (P.ι.map gA)⟦b⟧' =
          ((DerivedCategory.Q.commShiftIso a).inv.app K0)⟦b⟧' :=
        ((shF (dCt C) b).map_comp _ _).symm.trans (congrArg ((shF (dCt C) b).map) hgA)
      rw [← cAs ((P.ι.commShiftIso (a + b)).inv.app zX), hιa]; simp only [cAs]
      refine congrArg ((shd (dCt C) a b).hom.app _ ≫ ·) ?_
      rw [← cAs ((P.ι.commShiftIso b).inv.app (zX⟦a⟧)), hιnat, cAs ((P.ι.map gA)⟦b⟧'), hinvb]
      exact (cAs _ _ _).symm.trans (congrArg (· ≫ _) hsc)
    exact (cAs ((DerivedCategory.Q.commShiftIso (a + b)).hom.app K0)
      ((P.ι.commShiftIso (a + b)).inv.app zX) _).trans
      (congrArg ((DerivedCategory.Q.commShiftIso (a + b)).hom.app K0 ≫ ·) hstep)
  have hrwa : h0Map E E' Phi ((E.shiftIso X (a + b)).hom ≫
      (shd P.FullSubcategory a b).hom.app (E.toT X) ≫
      ((E.shiftIso X a).inv)⟦b⟧' ≫ (E.shiftIso (E.shiftObj X a) b).inv) =
      E'.mapT ⟨((Phi.map _ _).f 0).hom fAdd.1, dgF_coc Phi fAdd⟩ :=
    (congrArg (h0Map E E' Phi) hEa).trans (h0mT E E' Phi fAdd)
  rw [hrwa]
  let uAB : (Phi.obj (E.shiftObj X (a + b))).1 ⟶ W0⟦a + b⟧ :=
    Cocycle.homOf ⟨_, pSh_coc E E' Phi X (a + b)⟩
  let uA : (Phi.obj (E.shiftObj X a)).1 ⟶ W0⟦a⟧ := Cocycle.homOf ⟨_, pSh_coc E E' Phi X a⟩
  let uB : (Phi.obj (E.shiftObj (E.shiftObj X a) b)).1 ⟶ (Phi.obj (E.shiftObj X a)).1⟦b⟧ :=
    Cocycle.homOf ⟨_, pSh_coc E E' Phi (E.shiftObj X a) b⟩
  let vAdd : (Phi.obj (E.shiftObj X (a + b))).1 ⟶ (Phi.obj (E.shiftObj (E.shiftObj X a) b)).1 :=
    Cocycle.homOf ⟨((Phi.map _ _).f 0).hom fAdd.1, dgF_coc Phi fAdd⟩
  change (DerivedCategory.Q.map uAB ≫
      (DerivedCategory.Q.commShiftIso (a + b)).hom.app W0) ≫
      (shd (dCt (ModuleCat.{u} k)) a b).hom.app (DerivedCategory.Q.obj W0) =
    DerivedCategory.Q.map vAdd ≫ (DerivedCategory.Q.map uB ≫
        (DerivedCategory.Q.commShiftIso b).hom.app (Phi.obj (E.shiftObj X a)).1) ≫
      (DerivedCategory.Q.map uA ≫ (DerivedCategory.Q.commShiftIso a).hom.app W0)⟦b⟧'
  rw [cAs, hQa', CategoryTheory.Functor.map_comp]
  have hnat := (DerivedCategory.Q.commShiftIso b).hom.naturality uA
  dsimp at hnat; simp only [cAs]
  rw [← cAs ((DerivedCategory.Q.commShiftIso b).hom.app (Phi.obj (E.shiftObj X a)).1), ← hnat]
  simp only [← cAs]
  congr 1
  have hql : DerivedCategory.Q.map uAB ≫ DerivedCategory.Q.map ((shd _ a b).hom.app W0) =
      DerivedCategory.Q.map (uAB ≫ (shd _ a b).hom.app W0) :=
    (DerivedCategory.Q.map_comp _ _).symm
  have hqr : ((DerivedCategory.Q.map vAdd ≫ DerivedCategory.Q.map uB) ≫
      DerivedCategory.Q.map (uA⟦b⟧')) =
      DerivedCategory.Q.map ((vAdd ≫ uB) ≫ uA⟦b⟧') := by
    rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp]
  congr 1
  refine hql.trans ((congrArg DerivedCategory.Q.map ?_).trans hqr.symm)
  ext p (α : Cochain I (X.1⟦a + b⟧) p)
  have huAB : (uAB.f p).hom α = (W0.XIsoOfEq (rfl : p + (a + b) = p + (a + b))).inv.hom
        (α.comp (shFrC X.1 (a + b)) rfl) := by
    have hv := Cochain.comp_v
      (((Phi.map (E.shiftObj X (a + b)) X).f (a + b)).hom (shFrC X.1 (a + b)))
      (shToC W0 (a + b)) (anC (a + b)) p (p + (a + b)) p rfl (by omega)
    exact congrArg (fun φ => (ModuleCat.Hom.hom φ) α) hv
  have hpab : p + (a + b) = p + b + a := by omega
  have hlhs : ((uAB ≫ (shd _ a b).hom.app W0).f p).hom α =
      (W0.XIsoOfEq hpab).hom.hom (α.comp (shFrC X.1 (a + b)) rfl) := by
    change (W0.XIsoOfEq hpab).hom.hom ((uAB.f p).hom α) = _
    rw [huAB]; rfl
  have hcast : ∀ {r s : ℤ} (hrs : r = s) (c : Cochain I X.1 r) (i j : ℤ) (hij : i + s = j),
      (((W0.XIsoOfEq hrs).hom.hom c) : Cochain I X.1 s).v i j hij = c.v i j (by omega) := by
    intro r s hrs c i j hij; subst hrs; rfl
  have hrhs1 : (vAdd.f p).hom α = α.comp fAdd.1 (add_zero p) := rfl
  have hrhs2 : ∀ β : Cochain I ((X.1⟦a⟧)⟦b⟧) p,
      (uB.f p).hom β = β.comp (shFrC (X.1⟦a⟧) b) rfl := fun β =>
    congrArg (fun φ => (ModuleCat.Hom.hom φ) β) (Cochain.comp_v
      (((Phi.map (E.shiftObj (E.shiftObj X a) b) (E.shiftObj X a)).f b).hom (shFrC (X.1⟦a⟧) b))
      (shToC (Phi.obj (E.shiftObj X a)).1 b)
      (anC b) p (p + b) p rfl (by omega))
  have hrhs3 : ∀ γ : Cochain I (X.1⟦a⟧) (p + b),
      ((uA⟦b⟧').f p).hom γ = γ.comp (shFrC X.1 a) rfl := fun γ =>
    congrArg (fun φ => (ModuleCat.Hom.hom φ) γ) (Cochain.comp_v
      (((Phi.map (E.shiftObj X a) X).f a).hom (shFrC X.1 a))
      (shToC W0 a)
      (anC a) (p + b) (p + b + a) (p + b) rfl (by omega))
  have hrhs : ((uA⟦b⟧').f p).hom ((uB.f p).hom ((vAdd.f p).hom α)) =
      (((α.comp fAdd.1 (add_zero p)).comp (shFrC (X.1⟦a⟧) b) rfl).comp (shFrC X.1 a) rfl) :=
    (congrArg ((uA⟦b⟧').f p).hom ((congrArg (uB.f p).hom hrhs1).trans (hrhs2 _))).trans (hrhs3 _)
  refine Cochain.ext _ _ fun i j hij => ?_
  have hij' : i + (p + b + a) = j := hij
  change (((uAB ≫ (shd _ a b).hom.app W0).f p).hom α).v i j hij =
    (((uA⟦b⟧').f p).hom ((uB.f p).hom ((vAdd.f p).hom α))).v i j hij
  rw [hlhs, hcast hpab _ i j hij', hrhs, Cochain.comp_v _ _ rfl i (i + p) j rfl (by omega),
    Cochain.comp_v _ _ rfl i (i + (p + b)) j rfl (by omega),
    Cochain.comp_v (α.comp fAdd.1 (add_zero p)) (shFrC (X.1⟦a⟧) b) rfl
      i (i + p) (i + (p + b)) rfl (by omega),
    Cochain.comp_v α fAdd.1 (add_zero p) i (i + p) (i + p) rfl (add_zero _)]
  have hof : fAdd.1.v (i + p) (i + p) (add_zero (i + p)) =
      (K0.XIsoOfEq (show i + p + (a + b) = i + p + b + a by omega)).hom :=
    Cochain.ofHom_v ((shd (cCh C ℤ) a b).hom.app K0) (i + p)
  have hsb : (shFrC (X.1⟦a⟧) b).v (i + p) (i + (p + b)) (by omega) =
      (K0.XIsoOfEq (show i + p + b + a = i + (p + b) + a by omega)).hom := rfl
  have hsa : (shFrC X.1 a).v (i + (p + b)) j (by omega) =
      (K0.XIsoOfEq (show i + (p + b) + a = j by omega)).hom := rfl
  have hsab : (shFrC X.1 (a + b)).v (i + p) j (by omega) =
      (K0.XIsoOfEq (show i + p + (a + b) = j by omega)).hom := rfl
  have htail : ((fAdd.1.v (i + p) (i + p) (add_zero (i + p)) ≫
      (shFrC (X.1⟦a⟧) b).v (i + p) (i + (p + b)) (by omega)) ≫
      (shFrC X.1 a).v (i + (p + b)) j (by omega)) =
      (shFrC X.1 (a + b)).v (i + p) j (by omega) := by
    rw [hof, hsb, hsa, hsab]
    have e1 : i + p + (a + b) = i + p + b + a := by omega
    have e2 : i + p + b + a = i + (p + b) + a := by omega
    have e3 : i + (p + b) + a = j := by omega
    exact (congrArg (· ≫ eqToHom (congrArg K0.X e3))
      (eqToHom_trans (congrArg K0.X e1) (congrArg K0.X e2))).trans
      (eqToHom_trans (congrArg K0.X (e1.trans e2)) (congrArg K0.X e3))
  exact ((congrArg (α.v i (i + p) rfl ≫ ·) htail.symm).trans
    ((cAs _ _ _).symm.trans (congrArg (· ≫ _) (cAs _ _ _).symm)))
private instance indF_csRep (k : Type u) [Field k]
    {C : Type (u + 1)} [Category.{u} C] [Abelian C] [Linear k C]
    [HasDerivedCategory.{u + 1} C] [HasDerivedCategory.{u + 1} (ModuleCat.{u} k)]
    (P : ObjectProperty (dCt C)) [P.IsTriangulated]
    (S : cCh C ℤ → Prop) (h0 : S (zCpx C)) (hshift : ∀ K, S K → ∀ n : ℤ, S (K⟦n⟧))
    (hcone : ∀ {X Y} (φ : X ⟶ Y), S X → S Y → S (mCn φ))
    (hKInj : ∀ K, S K → K.IsKInjective) (hP : ∀ K, S K → P (DerivedCategory.Q.obj K))
    (hess : ∀ Z, P Z → ∃ K, S K ∧ Nonempty (DerivedCategory.Q.obj K ≅ Z))
    (I : cCh C ℤ) :
    let E := subDGE k P S h0 hshift hcone hKInj hP hess
    (indF E (modDGE k) (repDGF k S I)).CommShift ℤ := by
  intro E
  let E' := modDGE k
  let Phi := repDGF k S I
  let F := indF E E' Phi
  refine
    { commShiftIso := fun n => iCsI E E' Phi n
      commShiftIso_zero := ?_
      commShiftIso_add := fun a b => ?_ }
  · ext Z
    let X := (E.toT_essSurj Z).choose
    let eX : E.toT X ≅ Z := (E.toT_essSurj Z).choose_spec.some
    have hrw := repCs0 k P S h0 hshift hcone hKInj hP hess I X
    rw [← cancel_mono ((shZ (dCt (ModuleCat.{u} k)) ℤ).hom.app (F.obj Z))]
    have hrhs : (Functor.CommShift.isoZero F ℤ).hom.app Z ≫
        (shZ (dCt (ModuleCat.{u} k)) ℤ).hom.app (F.obj Z) =
        F.map ((shZ P.FullSubcategory ℤ).hom.app Z) := by
      simp [Functor.CommShift.isoZero]
    refine Eq.trans ?_ hrhs.symm
    change (F.map ((shF P.FullSubcategory 0).map eX.inv ≫ (E.shiftIso X 0).inv) ≫
        (indA E E' Phi (E.shiftObj X 0)).inv ≫ (pSI E E' Phi X 0).hom) ≫
        (shZ (dCt (ModuleCat.{u} k)) ℤ).hom.app (F.obj Z) =
      F.map ((shZ P.FullSubcategory ℤ).hom.app Z)
    rw [hrw]
    have ha := indA_nat E E' Phi
      ((E.shiftIso X 0).hom ≫ (shZ P.FullSubcategory ℤ).hom.app (E.toT X))
    have ha' : (indA E E' Phi (E.shiftObj X 0)).inv ≫
        h0Map E E' Phi ((E.shiftIso X 0).hom ≫ (shZ _ ℤ).hom.app (E.toT X)) =
        F.map ((E.shiftIso X 0).hom ≫ (shZ _ ℤ).hom.app (E.toT X)) ≫ (indA E E' Phi X).inv := by
      rw [← cancel_mono (indA E E' Phi X).hom, cAs, cAs,
        Iso.inv_hom_id, cId, ha, Iso.inv_hom_id_assoc]
    have hex : (indA E E' Phi X).inv = F.map eX.hom := by
      have h0' : F.map eX.inv = (indA E E' Phi X).hom := by
        dsimp [F, indF, indA, h0MapIso]; congr 1; simp
      have hmul : F.map eX.hom ≫ (indA E E' Phi X).hom = 𝟙 (F.obj (E.toT X)) := by
        rw [← h0', ← F.map_comp, eX.hom_inv_id, F.map_id]
      exact (cancel_mono (indA E E' Phi X).hom).mp ((indA E E' Phi X).inv_hom_id.trans hmul.symm)
    have hstep1 : F.map ((shF P.FullSubcategory 0).map eX.inv ≫ (E.shiftIso X 0).inv) ≫
        (indA E E' Phi (E.shiftObj X 0)).inv ≫
        h0Map E E' Phi ((E.shiftIso X 0).hom ≫ (shZ P.FullSubcategory ℤ).hom.app (E.toT X)) =
        F.map ((shZ P.FullSubcategory ℤ).hom.app Z) := by
      rw [ha', hex]; refine (congrArg (F.map _ ≫ ·) (F.map_comp _ _).symm).trans
        ((F.map_comp _ _).symm.trans (congrArg F.map ?_))
      have hnz := (shZ P.FullSubcategory ℤ).hom.naturality eX.hom
      dsimp at hnz; simp only [cAs, Iso.inv_hom_id_assoc]
      rw [← hnz, ← cAs, ← CategoryTheory.Functor.map_comp, eX.inv_hom_id,
        CategoryTheory.Functor.map_id, idC]
    let u0 := h0Map E E' Phi ((E.shiftIso X 0).hom ≫ (shZ P.FullSubcategory ℤ).hom.app (E.toT X))
    have hstep2 : u0 ≫ ((shZ (dCt (ModuleCat.{u} k)) ℤ).inv.app (E'.toT (Phi.obj X)) ≫
          (shZ (dCt (ModuleCat.{u} k)) ℤ).hom.app (F.obj Z)) = u0 := by
      have hid : (shZ (dCt (ModuleCat.{u} k)) ℤ).inv.app (E'.toT (Phi.obj X)) ≫
          (shZ (dCt (ModuleCat.{u} k)) ℤ).hom.app (F.obj Z) = 𝟙 _ :=
        (shZ (dCt (ModuleCat.{u} k)) ℤ).inv_hom_id_app (F.obj Z)
      exact (congrArg (u0 ≫ ·) hid).trans (cId u0)
    exact (cAs _ _ _).trans ((congrArg (F.map _ ≫ ·) ((cAs _ _ _).trans
          (congrArg ((indA E E' Phi (E.shiftObj X 0)).inv ≫ ·)
            ((cAs _ _ _).trans hstep2)))).trans hstep1)
  · ext Z
    let X := (E.toT_essSurj Z).choose
    let eX : E.toT X ≅ Z := (E.toT_essSurj Z).choose_spec.some
    let sAdd := (shd (dCt (ModuleCat.{u} k)) a b)
    rw [← cancel_mono (sAdd.hom.app (F.obj Z))]
    have hrhs : (Functor.CommShift.isoAdd (iCsI E E' Phi a) (iCsI E E' Phi b)).hom.app Z ≫
          sAdd.hom.app (F.obj Z) =
        F.map ((shd P.FullSubcategory a b).hom.app Z) ≫ (iCsI E E' Phi b).hom.app (Z⟦a⟧) ≫
          ((iCsI E E' Phi a).hom.app Z)⟦b⟧' := by
      dsimp [F, Functor.CommShift.isoAdd, Functor.CommShift.isoAdd', sAdd]
      simp [shiftFunctorAdd'_eq_shiftFunctorAdd, cAs]
    refine Eq.trans ?_ hrhs.symm
    let w := (E.shiftIso X (a + b)).hom ≫ (shd P.FullSubcategory a b).hom.app (E.toT X) ≫
      ((E.shiftIso X a).inv)⟦b⟧' ≫ (E.shiftIso (E.shiftObj X a) b).inv
    have hcomp : (pSI E E' Phi X (a + b)).hom ≫ sAdd.hom.app (E'.toT (Phi.obj X)) =
        h0Map E E' Phi w ≫ (pSI E E' Phi (E.shiftObj X a) b).hom ≫ ((pSI E E' Phi X a).hom)⟦b⟧' :=
      repCsAdd k P S h0 hshift hcone hKInj hP hess I X a b
    have h1 := indCsApp E E' Phi (E.shiftObj X a) b
    change (F.map (eX.inv⟦a + b⟧' ≫ (E.shiftIso X (a + b)).inv) ≫
        (indA E E' Phi (E.shiftObj X (a + b))).inv ≫
        (pSI E E' Phi X (a + b)).hom) ≫ sAdd.hom.app (F.obj Z) =
      F.map ((shd P.FullSubcategory a b).hom.app Z) ≫ (iCsI E E' Phi b).hom.app (Z⟦a⟧) ≫
        (F.map (eX.inv⟦a⟧' ≫ (E.shiftIso X a).inv) ≫ (indA E E' Phi (E.shiftObj X a)).inv ≫
          (pSI E E' Phi X a).hom)⟦b⟧'
    have hns : ((F.map (eX.inv⟦a + b⟧' ≫ (E.shiftIso X (a + b)).inv) ≫
        (indA E E' Phi (E.shiftObj X (a + b))).inv ≫
        (pSI E E' Phi X (a + b)).hom) ≫ sAdd.hom.app (F.obj Z)) =
        F.map (eX.inv⟦a + b⟧' ≫ (E.shiftIso X (a + b)).inv) ≫
        (indA E E' Phi (E.shiftObj X (a + b))).inv ≫
        ((pSI E E' Phi X (a + b)).hom ≫ sAdd.hom.app (E'.toT (Phi.obj X))) := by
      dsimp [F, indF]; simp only [cAs]; rfl
    rw [hns, hcomp]
    have h1' : (pSI E E' Phi (E.shiftObj X a) b).hom =
        (indA E E' Phi (E.shiftObj (E.shiftObj X a) b)).hom ≫
          F.map (E.shiftIso (E.shiftObj X a) b).hom ≫
          (iCsI E E' Phi b).hom.app (E.toT (E.shiftObj X a)) ≫
          ((indA E E' Phi (E.shiftObj X a)).inv)⟦b⟧' := by
      rw [← cancel_mono (((indA E E' Phi (E.shiftObj X a)).hom)⟦b⟧')]
      simpa [cAs, ← CategoryTheory.Functor.map_comp] using h1
    have haw : (indA E E' Phi (E.shiftObj X (a + b))).inv ≫ h0Map E E' Phi w ≫
        (indA E E' Phi (E.shiftObj (E.shiftObj X a) b)).hom = F.map w :=
      (congrArg ((indA E E' Phi (E.shiftObj X (a + b))).inv ≫ ·)
        (indA_nat E E' Phi w)).trans (Iso.inv_hom_id_assoc _ _)
    rw [h1']
    have hassoc1 : F.map (eX.inv⟦a + b⟧' ≫ (E.shiftIso X (a + b)).inv) ≫
        (indA E E' Phi (E.shiftObj X (a + b))).inv ≫
        h0Map E E' Phi w ≫
        ((indA E E' Phi (E.shiftObj (E.shiftObj X a) b)).hom ≫
          F.map (E.shiftIso (E.shiftObj X a) b).hom ≫
          (iCsI E E' Phi b).hom.app (E.toT (E.shiftObj X a)) ≫
          ((indA E E' Phi (E.shiftObj X a)).inv)⟦b⟧') ≫
        ((pSI E E' Phi X a).hom)⟦b⟧' =
        (F.map (eX.inv⟦a + b⟧' ≫ (E.shiftIso X (a + b)).inv) ≫ F.map w ≫
          F.map (E.shiftIso (E.shiftObj X a) b).hom) ≫
        (iCsI E E' Phi b).hom.app (E.toT (E.shiftObj X a)) ≫
        ((indA E E' Phi (E.shiftObj X a)).inv)⟦b⟧' ≫
        ((pSI E E' Phi X a).hom)⟦b⟧' := by
      rw [← haw]; simp only [cAs]
    rw [hassoc1]
    have heq1 : F.map (eX.inv⟦a + b⟧' ≫ (E.shiftIso X (a + b)).inv) ≫ F.map w ≫
        F.map (E.shiftIso (E.shiftObj X a) b).hom =
        F.map ((shd P.FullSubcategory a b).hom.app Z) ≫
          F.map (((eX.inv⟦a⟧') ≫ (E.shiftIso X a).inv)⟦b⟧') := by
      have hna := (shd P.FullSubcategory a b).hom.naturality eX.inv
      dsimp at hna
      have hmor : (eX.inv⟦a + b⟧' ≫ (E.shiftIso X (a + b)).inv) ≫ w ≫
          (E.shiftIso (E.shiftObj X a) b).hom =
          (shd P.FullSubcategory a b).hom.app Z ≫ ((eX.inv⟦a⟧' ≫ (E.shiftIso X a).inv)⟦b⟧') := by
        simp only [w, cAs, Iso.inv_hom_id_assoc, Iso.inv_hom_id, cId]
        rw [← cAs (eX.inv⟦a + b⟧'), hna, cAs, CategoryTheory.Functor.map_comp]
      rw [← F.map_comp, ← F.map_comp, hmor, F.map_comp]
    rw [heq1, cAs]
    congr 1
    have hnatb' : F.map (((eX.inv⟦a⟧') ≫ (E.shiftIso X a).inv)⟦b⟧') ≫
        (iCsI E E' Phi b).hom.app (E.toT (E.shiftObj X a)) =
        (iCsI E E' Phi b).hom.app (Z⟦a⟧) ≫ (F.map (eX.inv⟦a⟧' ≫ (E.shiftIso X a).inv))⟦b⟧' :=
      (iCsI E E' Phi b).hom.naturality (eX.inv⟦a⟧' ≫ (E.shiftIso X a).inv)
    rw [← cAs (F.map _), hnatb', cAs]
    congr 1
    simp only [CategoryTheory.Functor.map_comp, cAs]
lemma indF_tri [IsTriangulated T]
    (E : DGEnhancement k T) (E' : DGEnhancement k T') (Phi : DGFunctor E.dg E'.dg)
    [(indF E E' Phi).CommShift ℤ]
    (hcs : ∀ (X : E.dg.Obj) (n : ℤ), (pSI E E' Phi X n).hom ≫ ((indA E E' Phi X).hom)⟦n⟧' =
        (indA E E' Phi (E.shiftObj X n)).hom ≫ (indF E E' Phi).map (E.shiftIso X n).hom ≫
          ((indF E E' Phi).commShiftIso n).hom.app (E.toT X)) :
    (indF E E' Phi).IsTriangulated where
  map_distinguished Tr hTr := by
    let F := indF E E' Phi
    obtain ⟨X, ⟨eX⟩⟩ := E.toT_essSurj Tr.obj₁
    obtain ⟨Y, ⟨eY⟩⟩ := E.toT_essSurj Tr.obj₂
    obtain ⟨f, hf⟩ := E.mapT_surjective (eX.hom ≫ Tr.mor₁ ≫ eY.inv)
    obtain ⟨K, iY, pY, iX, pX, hiY, hw, hpX, hdiX, hdpY, hpYiY, hpXiX, hpYiX, hpXiY, hidK, hTK⟩ :=
      E.has_cone f
    obtain ⟨eTr, heTr1, heTr2⟩ := Pretriangulated.exists_iso_of_arrow_iso _ _ hTK hTr
      (Arrow.isoMk eX eY (by
        change eX.hom ≫ Tr.mor₁ = E.mapT f ≫ eY.hom
        rw [hf, cAs, cAs, Iso.inv_hom_id, cId]))
    let eZ : E.toT K ≅ Tr.obj₃ := Triangle.π₃.mapIso eTr
    have hcomm2 : E.mapT ⟨iY, hiY⟩ ≫ eZ.hom = eY.hom ≫ Tr.mor₂ := by
      have h2 : eTr.hom.hom₂ = eY.hom := heTr2
      have hc : E.mapT ⟨iY, hiY⟩ ≫ eZ.hom = eTr.hom.hom₂ ≫ Tr.mor₂ := eTr.hom.comm₂
      rwa [h2] at hc
    have hcomm3 : (E.mapT ⟨_, hw⟩ ≫ (E.shiftIso X 1).hom) ≫ eX.hom⟦(1 : ℤ)⟧' =
        eZ.hom ≫ Tr.mor₃ := by
      have h1 : eTr.hom.hom₁ = eX.hom := heTr1
      have hc : eZ.hom ≫ Tr.mor₃ =
        (E.mapT ⟨_, hw⟩ ≫ (E.shiftIso X 1).hom) ≫ eTr.hom.hom₁⟦(1 : ℤ)⟧' := eTr.hom.comm₃.symm
      rw [h1] at hc; exact hc.symm
    let Pf : cocycle0 E'.dg (Phi.obj X) (Phi.obj Y) := ⟨((Phi.map X Y).f 0).hom f.1, dgF_coc Phi f⟩
    obtain ⟨K', iY', pY', iX', pX', hiY', hw',
      hpX', hdiX', hdpY', hpYiY', hpXiX', hpYiX', hpXiY', hidK', hTK'⟩ := E'.has_cone Pf
    let PiY := ((Phi.map Y K).f 0).hom iY
    let PpY := ((Phi.map K Y).f 0).hom pY
    let PiX := ((Phi.map X K).f (-1)).hom iX
    let PpX := ((Phi.map K X).f 1).hom pX
    have hd_map : ∀ {A B : E.dg.Obj} (p q : ℤ) (z : (E.dg.hom A B).X p),
        ((E'.dg.hom (Phi.obj A) (Phi.obj B)).d p q).hom (((Phi.map A B).f p).hom z) =
          ((Phi.map A B).f q).hom (((E.dg.hom A B).d p q).hom z) :=
      fun p q z => dgF_d Phi p q z
    let u : (E'.dg.hom (Phi.obj K) K').X 0 :=
      E'.dg.comp (zero_add 0) iY' PpY + E'.dg.comp (naC 1) iX' PpX
    let v : (E'.dg.hom K' (Phi.obj K)).X 0 :=
      E'.dg.comp (zero_add 0) PiY pY' + E'.dg.comp (naC 1) PiX pX'
    have hu : u ∈ cocycle0 E'.dg (Phi.obj K) K' := by
      change ((E'.dg.hom _ _).d 0 1).hom u = 0
      simp only [u, map_add]
      have hu1 : ((E'.dg.hom _ _).d 0 1).hom (E'.dg.comp (zero_add 0) iY' PpY) =
          E'.dg.comp (zero_add 1) iY' (E'.dg.comp (zero_add 1) Pf.1 PpX) := by
        rw [E'.dg.d_comp (zero_add 0) (zero_add 1) (zero_add 1) (zero_add 1) (add_zero 1)
              (zero_add 1),
            show ((E'.dg.hom _ _).d 0 1).hom iY' = 0 from hiY',
            LinearMap.map_zero, LinearMap.zero_apply, zero_add,
            Int.negOnePow_zero, Units.smul_def, Units.val_one, one_smul,
            hd_map 0 1 pY, hdpY, Phi.map_comp]
      have hu2 : ((E'.dg.hom _ _).d 0 1).hom (E'.dg.comp (naC 1) iX' PpX) =
          -E'.dg.comp (zero_add 1) iY' (E'.dg.comp (zero_add 1) Pf.1 PpX) := by
        rw [E'.dg.d_comp (naC 1) (naC 1) one_add_one_eq_two (zero_add 1) (zero_add 1) (by omega),
            hdiX', hd_map 1 2 pX, hpX, map_zero, map_zero, smul_zero, add_zero,
            LinearMap.map_neg, LinearMap.neg_apply,
            ← E'.dg.comp_assoc (zero_add 0) (zero_add 1) (zero_add 1) (zero_add 1)]
      rw [hu1, hu2, anC]
    have hv : v ∈ cocycle0 E'.dg K' (Phi.obj K) := by
      change ((E'.dg.hom _ _).d 0 1).hom v = 0
      simp only [v, map_add]
      have hv1 : ((E'.dg.hom _ _).d 0 1).hom (E'.dg.comp (zero_add 0) PiY pY') =
          E'.dg.comp (zero_add 1) PiY (E'.dg.comp (zero_add 1) Pf.1 pX') := by
        rw [E'.dg.d_comp (zero_add 0) (zero_add 1) (zero_add 1) (zero_add 1) (add_zero 1)
              (zero_add 1),
            hd_map 0 1 iY, show ((E.dg.hom Y K).d 0 1).hom iY = 0 from hiY, map_zero,
            LinearMap.map_zero, LinearMap.zero_apply, zero_add,
            Int.negOnePow_zero, Units.smul_def, Units.val_one, one_smul, hdpY']
      have hv2 : ((E'.dg.hom _ _).d 0 1).hom (E'.dg.comp (naC 1) PiX pX') =
          -E'.dg.comp (zero_add 1) PiY (E'.dg.comp (zero_add 1) Pf.1 pX') := by
        rw [E'.dg.d_comp (naC 1) (naC 1) one_add_one_eq_two (zero_add 1) (zero_add 1) (by omega),
            hd_map (-1) 0 iX, hdiX, map_neg, Phi.map_comp, hpX', map_zero, smul_zero, add_zero,
            LinearMap.map_neg, LinearMap.neg_apply,
            ← E'.dg.comp_assoc (zero_add 0) (zero_add 1) (zero_add 1) (zero_add 1)]
      rw [hv1, hv2, anC]
    have hvu : E'.dg.comp (zero_add 0) v u = E'.dg.id (Phi.obj K) := by
      simp only [u, v, map_add, LinearMap.add_apply]
      have c1 : E'.dg.comp (zero_add 0) (E'.dg.comp (zero_add 0) PiY pY')
          (E'.dg.comp (zero_add 0) iY' PpY) = E'.dg.comp (zero_add 0) PiY PpY := by
        rw [← E'.dg.comp_assoc (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0),
          E'.dg.comp_assoc (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0) pY' iY' PpY,
          hpYiY', E'.dg.id_comp]
      have c2 : E'.dg.comp (zero_add 0) (E'.dg.comp (zero_add 0) PiY pY')
          (E'.dg.comp (naC 1) iX' PpX) = 0 := by
        rw [← E'.dg.comp_assoc (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0),
          E'.dg.comp_assoc (zero_add (-1)) (naC 1) (zero_add 0) (naC 1),
          hpYiX', LinearMap.map_zero, LinearMap.zero_apply, map_zero]
      have c3 : E'.dg.comp (zero_add 0) (E'.dg.comp (naC 1) PiX pX')
          (E'.dg.comp (zero_add 0) iY' PpY) = 0 := by
        rw [← E'.dg.comp_assoc (naC 1) (add_zero 1) (naC 1) (zero_add 0),
          E'.dg.comp_assoc (add_zero 1) (zero_add 0) (add_zero 1) (add_zero 1),
          hpXiY', LinearMap.map_zero, LinearMap.zero_apply, map_zero]
      have c4 : E'.dg.comp (zero_add 0) (E'.dg.comp (naC 1) PiX pX')
          (E'.dg.comp (naC 1) iX' PpX) = E'.dg.comp (naC 1) PiX PpX := by
        rw [← E'.dg.comp_assoc (naC 1) (add_zero 1) (naC 1) (zero_add 0),
          E'.dg.comp_assoc (anC 1) (naC 1) (add_zero 1) (zero_add 1),
          hpXiX', E'.dg.id_comp]
      rw [c1, c2, c3, c4, add_zero, zero_add, ← Phi.map_comp, ← Phi.map_comp, ← map_add,
        hidK, Phi.map_id]
    have huv : E'.dg.comp (zero_add 0) u v = E'.dg.id K' := by
      simp only [u, v, map_add, LinearMap.add_apply]
      have c1 : E'.dg.comp (zero_add 0) (E'.dg.comp (zero_add 0) iY' PpY)
          (E'.dg.comp (zero_add 0) PiY pY') = E'.dg.comp (zero_add 0) iY' pY' := by
        rw [← E'.dg.comp_assoc (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0),
          E'.dg.comp_assoc (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0) PpY PiY pY',
          ← Phi.map_comp, hpYiY, Phi.map_id, E'.dg.id_comp]
      have c2 : E'.dg.comp (zero_add 0) (E'.dg.comp (zero_add 0) iY' PpY)
          (E'.dg.comp (naC 1) PiX pX') = 0 := by
        rw [← E'.dg.comp_assoc (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0),
          E'.dg.comp_assoc (zero_add (-1)) (naC 1) (zero_add 0) (naC 1),
          ← Phi.map_comp, hpYiX, map_zero, LinearMap.map_zero, LinearMap.zero_apply, map_zero]
      have c3 : E'.dg.comp (zero_add 0) (E'.dg.comp (naC 1) iX' PpX)
          (E'.dg.comp (zero_add 0) PiY pY') = 0 := by
        rw [← E'.dg.comp_assoc (naC 1) (add_zero 1) (naC 1) (zero_add 0),
          E'.dg.comp_assoc (add_zero 1) (zero_add 0) (add_zero 1) (add_zero 1),
          ← Phi.map_comp, hpXiY, map_zero, LinearMap.map_zero, LinearMap.zero_apply, map_zero]
      have c4 : E'.dg.comp (zero_add 0) (E'.dg.comp (naC 1) iX' PpX)
          (E'.dg.comp (naC 1) PiX pX') = E'.dg.comp (naC 1) iX' pX' := by
        rw [← E'.dg.comp_assoc (naC 1) (add_zero 1) (naC 1) (zero_add 0),
          E'.dg.comp_assoc (anC 1) (naC 1) (add_zero 1) (zero_add 1),
          ← Phi.map_comp, hpXiX, Phi.map_id, E'.dg.id_comp]
      rw [c1, c2, c3, c4, add_zero, zero_add, hidK']
    let eK' : E'.toT (Phi.obj K) ≅ E'.toT K' :=
      { hom := E'.mapT ⟨u, hu⟩
        inv := E'.mapT ⟨v, hv⟩
        hom_inv_id := by
          rw [← E'.mapT_comp _ _ (dg_coc _ _), ← E'.mapT_id]; exact congrArg E'.mapT (sEt hvu)
        inv_hom_id := by
          rw [← E'.mapT_comp _ _ (dg_coc _ _), ← E'.mapT_id]; exact congrArg E'.mapT (sEt huv) }
    have huiY : E'.dg.comp (zero_add 0) u PiY = iY' := by
      simp only [u, map_add, LinearMap.add_apply]
      rw [← E'.dg.comp_assoc (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0),
        ← Phi.map_comp, hpYiY, Phi.map_id, E'.dg.comp_id,
        ← E'.dg.comp_assoc (naC 1) (add_zero 1) (naC 1) (zero_add 0),
        ← Phi.map_comp, hpXiY, map_zero, map_zero, add_zero]
    have hpXu : E'.dg.comp (add_zero 1) pX' u = PpX := by
      simp only [u, map_add]
      rw [E'.dg.comp_assoc (add_zero 1) (zero_add 0) (add_zero 1) (add_zero 1),
        hpXiY', LinearMap.map_zero, LinearMap.zero_apply, zero_add,
        E'.dg.comp_assoc (anC 1) (naC 1) (add_zero 1) (zero_add 1),
        hpXiX', E'.dg.id_comp]
    have hPhiTK : tMk (h0Map E E' Phi (E.mapT f)) (h0Map E E' Phi (E.mapT ⟨iY, hiY⟩))
        (h0Map E E' Phi (E.mapT ⟨_, hw⟩) ≫ (pSI E E' Phi X 1).hom) ∈ distTriang T' := by
      refine isomorphic_distinguished _ hTK' _ ?_
      refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) eK' ?_ ?_ ?_
      · change h0Map E E' Phi (E.mapT f) ≫ 𝟙 _ = 𝟙 _ ≫ E'.mapT Pf
        rw [h0mT, idC, cId]
      · change h0Map E E' Phi (E.mapT ⟨iY, hiY⟩) ≫ E'.mapT ⟨u, hu⟩ = 𝟙 _ ≫ E'.mapT ⟨iY', hiY'⟩
        rw [h0mT, idC, ← E'.mapT_comp _ _ (dg_coc _ _)]; exact congrArg E'.mapT (sEt huiY)
      · change (h0Map E E' Phi (E.mapT ⟨_, hw⟩) ≫
            (E'.mapT ⟨_, pSh_coc E E' Phi X 1⟩ ≫ (E'.shiftIso (Phi.obj X) 1).hom)) ≫
            (𝟙 (E'.toT (Phi.obj X)))⟦(1 : ℤ)⟧' =
          E'.mapT ⟨u, hu⟩ ≫ E'.mapT ⟨_, hw'⟩ ≫ (E'.shiftIso (Phi.obj X) 1).hom
        rw [(shF T' (1 : ℤ)).map_id _, cId, h0mT, ← cAs, ← E'.mapT_comp _ _ (dg_coc _ _),
          ← cAs (E'.mapT ⟨u, hu⟩), ← E'.mapT_comp _ _ (dg_coc _ _)]
        refine congrArg (· ≫ (E'.shiftIso (Phi.obj X) 1).hom) (congrArg E'.mapT (sEt ?_))
        dsimp; rw [Phi.map_comp, ← E'.dg.comp_assoc (naC 1) (add_zero 1) (naC 1) (zero_add 0)
            (E'.shiftTo (Phi.obj X) 1) pX' u, hpXu,
          ← E'.dg.comp_assoc (naC 1) (add_zero 1) (naC 1) (zero_add 0),
          E'.dg.comp_assoc (anC 1) (naC 1) (add_zero 1) (zero_add 1),
          ← Phi.map_comp, E.shiftFrom_shiftTo, Phi.map_id, E'.dg.id_comp]
    refine isomorphic_distinguished _ hPhiTK _ ?_
    let aX := indA E E' Phi X ≪≫ F.mapIso eX
    let aY := indA E E' Phi Y ≪≫ F.mapIso eY
    let aK := indA E E' Phi K ≪≫ F.mapIso eZ
    refine (Triangle.isoMk _ _ aX aY aK ?_ ?_ ?_).symm
    · change h0Map E E' Phi (E.mapT f) ≫ (indA E E' Phi Y).hom ≫ F.map eY.hom =
        ((indA E E' Phi X).hom ≫ F.map eX.hom) ≫ F.map Tr.mor₁
      rw [← cAs, indA_nat, cAs, cAs, ← F.map_comp, hf, cAs, cAs, eY.inv_hom_id, cId, F.map_comp]
    · change h0Map E E' Phi (E.mapT ⟨iY, hiY⟩) ≫ (indA E E' Phi K).hom ≫ F.map eZ.hom =
        ((indA E E' Phi Y).hom ≫ F.map eY.hom) ≫ F.map Tr.mor₂
      rw [← cAs, indA_nat, cAs, cAs, ← F.map_comp, ← F.map_comp, hcomm2]
    · change (h0Map E E' Phi (E.mapT ⟨_, hw⟩) ≫ (pSI E E' Phi X 1).hom) ≫
          ((indA E E' Phi X).hom ≫ F.map eX.hom)⟦(1 : ℤ)⟧' =
        ((indA E E' Phi K).hom ≫ F.map eZ.hom) ≫
          F.map Tr.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app Tr.obj₁
      rw [CategoryTheory.Functor.map_comp, cAs, ← cAs (pSI E E' Phi X 1).hom, hcs X 1]
      simp only [cAs]; rw [← cAs (h0Map E E' Phi _), indA_nat]; simp only [cAs]
      congr 1
      have hnc := (F.commShiftIso (1 : ℤ)).hom.naturality eX.hom
      dsimp at hnc; rw [← hnc]
      have hmap3 : F.map (E.mapT ⟨_, hw⟩) ≫ F.map (E.shiftIso X 1).hom ≫ F.map (eX.hom⟦(1 : ℤ)⟧') =
          F.map eZ.hom ≫ F.map Tr.mor₃ := by
        simp only [← F.map_comp]; exact congrArg F.map (by simpa only [cAs] using hcomm3)
      simp only [← cAs]; exact congrArg (· ≫ (F.commShiftIso (1 : ℤ)).hom.app Tr.obj₁)
        (by simpa only [cAs] using hmap3)
lemma indF_dg (E : DGEnhancement k T) (E' : DGEnhancement k T') (Phi : DGFunctor E.dg E'.dg)
    [(indF E E' Phi).CommShift ℤ] [(indF E E' Phi).IsTriangulated]
    (hcs : ∀ (X : E.dg.Obj) (n : ℤ), (pSI E E' Phi X n).hom ≫ ((indA E E' Phi X).hom)⟦n⟧' =
        (indA E E' Phi (E.shiftObj X n)).hom ≫ (indF E E' Phi).map (E.shiftIso X n).hom ≫
          ((indF E E' Phi).commShiftIso n).hom.app (E.toT X)) :
    ComesFromDGFunctor E E' (indF E E' Phi) :=
  ⟨Phi, indA E E' Phi, fun f _ => by rw [← h0mT E E' Phi f]; exact indA_nat E E' Phi (E.mapT f),
    fun X n _ => by simpa [pSI, cAs] using hcs X n⟩
end InducedExactFunctor
section DetectionLemmas
variable (k : Type u) [Field k]
lemma exAtCoc (V : cCh (ModuleCat.{u} k) ℤ) (m : ℤ) (h : ∀ z : V.X m, (V.d m (m + 1)).hom z = 0 →
      ∃ w : V.X (m - 1), (V.d (m - 1) m).hom w = z) :
    V.ExactAt m := by
  rw [V.exactAt_iff' (m - 1) m (m + 1)
    (ComplexShape.prev_eq' _ (show (cUp ℤ).Rel (m - 1) m from sub_add_cancel m 1))
    (ComplexShape.next_eq' _ (show (cUp ℤ).Rel m (m + 1) from rfl)),
    ShortComplex.moduleCat_exact_iff]
  exact h
lemma homCpxEx {C : Type (u + 1)} [Category.{u} C] [Abelian C] [Linear k C]
    [HasDerivedCategory.{u + 1} C] (I K : cCh C ℤ) [K.IsKInjective] (m : ℤ)
    (hzero : ∀ g : DerivedCategory.Q.obj I ⟶ (DerivedCategory.Q.obj K)⟦m⟧, g = 0)
    (z : Cochain I K m) (hz : δ m (m + 1) z = 0) :
    ∃ w : Cochain I K (m - 1), δ (m - 1) m w = z := by
  have _ : (K⟦m⟧).IsKInjective := inferInstance
  let z' : Cochain I (K⟦m⟧) 0 := z.comp (shToC K m) (anC m)
  have hz' : δ 0 1 z' = 0 := by
    rw [δ_comp z (shToC K m) (anC m) (m + 1) (-m + 1) 1 (zero_add 1) rfl rfl,
      hz, d_shTo, Cochain.comp_zero, Cochain.zero_comp, smul_zero, add_zero]
  have hQ0 : cocToD k I (K⟦m⟧) ⟨z', hz'⟩ = 0 := by
    rw [← cancel_mono ((DerivedCategory.Q.commShiftIso m).hom.app K), zero_comp]; exact hzero _
  obtain ⟨w', hw'⟩ := ((c2Ds k I (K⟦m⟧)).2 ⟨z', hz'⟩).mp hQ0
  let w0 : Cochain I (K⟦m⟧) (-1) := w'
  have hw0 : δ (-1) 0 w0 = z' := hw'
  refine ⟨m.negOnePow • w0.comp (shFrC K m) (by omega), ?_⟩
  rw [δ_units_smul, δ_comp w0 (shFrC K m) (by omega) 0 (m + 1) m (sub_add_cancel m 1) (naC 1) rfl,
    hw0, d_shFr, Cochain.comp_zero, zero_add, smul_smul,
    Int.units_mul_self, one_smul]
  dsimp [z']; rw [Cochain.comp_assoc z (shToC K m) (shFrC K m) (anC m) (naC m) (by omega), shToFr]
  simp
open scoped ZeroObject in
lemma isZHomCpx [HasDerivedCategory.{u + 1} (ModuleCat.{u} k)]
    {C : Type (u + 1)} [Category.{u} C] [Abelian C] [Linear k C]
    [HasDerivedCategory.{u + 1} C] (I K : cCh C ℤ) [K.IsKInjective]
    (hzero : ∀ (m : ℤ) (g : DerivedCategory.Q.obj I ⟶ (DerivedCategory.Q.obj K)⟦m⟧), g = 0) :
    IsZero (DerivedCategory.Q.obj (hCx k I K)) := by
  have hac : ∀ m : ℤ, (hCx k I K).ExactAt m := fun m => exAtCoc k _ m (homCpxEx k I K m (hzero m))
  let Z0 : cCh (ModuleCat.{u} k) ℤ := zCpx (ModuleCat.{u} k)
  let zMap : Z0 ⟶ hCx k I K := 0
  have hqi : QuasiIso zMap :=
    ⟨fun m => (quasiIsoAt_iff_isIso_homologyMap zMap m).mpr <| by
      have hz1 : IsZero (Z0.homology m) := (Z0.exactAt_iff_isZero_homology m).mp
          (HomologicalComplex.ExactAt.of_isZero (isZzCpx _ m))
      have hz2 : IsZero ((hCx k I K).homology m) :=
        ((hCx k I K).exactAt_iff_isZero_homology m).mp (hac m)
      exact ⟨⟨0, hz1.eq_of_src _ _, hz2.eq_of_src _ _⟩⟩⟩
  have : IsIso (DerivedCategory.Q.map zMap) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := ModuleCat.{u} k) zMap).mpr hqi
  have hZ0 : IsZero (DerivedCategory.Q.obj Z0) :=
    IsZero.of_iso ((dSg (ModuleCat.{u} k) 0).map_isZero (isZero_zero _))
      (((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} k) 0).app 0).symm)
  exact IsZero.of_iso hZ0 (asIso (DerivedCategory.Q.map zMap)).symm
lemma iso1HomCpx [HasDerivedCategory.{u + 1} (ModuleCat.{u} k)]
    {C : Type (u + 1)} [Category.{u} C] [Abelian C] [Linear k C]
    [HasDerivedCategory.{u + 1} C] (I K : cCh C ℤ) [K.IsKInjective]
    (hother : ∀ (m : ℤ), m ≠ 0 →
      ∀ g : DerivedCategory.Q.obj I ⟶ (DerivedCategory.Q.obj K)⟦m⟧, g = 0)
    (g₀ : DerivedCategory.Q.obj I ⟶ DerivedCategory.Q.obj K) (hg₀ : g₀ ≠ 0)
    (hspan : ∀ g : DerivedCategory.Q.obj I ⟶ DerivedCategory.Q.obj K, ∃ c : k, g = c • g₀) :
    Nonempty ((dSg (ModuleCat.{u} k) 0).obj (mOf k k) ≅ DerivedCategory.Q.obj (hCx k I K)) := by
  let V := hCx k I K
  let S0 := (CochainComplex.singleFunctor (ModuleCat.{u} k) (0 : ℤ)).obj (mOf k k)
  let e0 : S0.X 0 ≅ mOf k k := HomologicalComplex.singleObjXSelf (cUp ℤ) (0 : ℤ) (mOf k k)
  obtain ⟨z₀, hz₀⟩ := (c2Ds k I K).1 g₀
  let α0 : mOf k k ⟶ V.X 0 := mHm (LinearMap.toSpanSingleton k (Cochain I K 0) z₀.1)
  let ι : S0 ⟶ V :=
    { f := fun n => if hn : n = 0 then
        eqToHom (congrArg S0.X hn) ≫ e0.hom ≫ α0 ≫ eqToHom (congrArg V.X hn.symm) else 0
      comm' := fun i j hij => by
        by_cases hi : i = 0
        · subst hi
          have hj : j = 1 := by change 0 + 1 = j at hij; omega
          subst hj
          have hαd : α0 ≫ V.d 0 1 = 0 := by
            apply mEx; apply lEx; intro (c : k); change (V.d 0 1).hom (c • z₀.1) = 0
            rw [map_smul, show (V.d 0 1).hom z₀.1 = 0 from z₀.2, smul_zero]
          rw [dif_pos rfl, dif_neg one_ne_zero, comp_zero, eqToHom_refl, eqToHom_refl,
            idC, cId, cAs, hαd, comp_zero]
        · rw [dif_neg hi, zero_comp]
          exact (HomologicalComplex.isZero_single_obj_X (cUp ℤ) 0 (mOf k k) i hi).eq_of_src _ _ }
  have hqi : QuasiIso ι := ⟨fun m => by
    by_cases hm : m = 0
    · subst hm
      refine (quasiIsoAt_iff_isIso_homologyMap ι 0).mpr ?_
      have hbij : fBj (HomologicalComplex.homologyMap ι 0).hom := by
        refine ⟨fun u₁ u₂ hu => ?_, fun v => ?_⟩
        · have h0 : (HomologicalComplex.homologyMap ι 0).hom (u₁ - u₂) = 0 := by
            rw [map_sub, hu, sub_self]
          obtain ⟨x, hx⟩ :=
            (ModuleCat.epi_iff_surjective (S0.homologyπ 0)).mp inferInstance (u₁ - u₂)
          rw [← hx] at h0
          let c : k := (S0.iCycles 0 ≫ e0.hom).hom x
          have hcy : (S0.iCycles 0 ≫ ι.f 0).hom x = c • z₀.1 := by
            have hι0 : ι.f 0 = e0.hom ≫ α0 := by simp [ι]
            rw [hι0, ← cAs]; rfl
          have hpi : (V.homologyπ 0).hom ((HomologicalComplex.cyclesMap ι 0).hom x) = 0 := by
            rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyπ_naturality]; exact h0
          have hmem : c • z₀.1 ∈ LinearMap.range (V.d (-1) 0).hom := by
            let scH := sMk (V.toCycles (-1) 0) (V.homologyπ 0) (V.toCycles_comp_homologyπ (-1) 0)
            have hex : scH.Exact := ShortComplex.exact_of_g_is_cokernel scH
              (V.homologyIsCokernel (-1) 0 (ComplexShape.prev_eq' _ (naC 1)))
            obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff scH).mp hex _ hpi
            refine ⟨w, ?_⟩
            have hwi := congrArg (V.iCycles 0).hom hw
            rw [← ModuleCat.comp_apply, V.toCycles_i, ← ModuleCat.comp_apply,
              HomologicalComplex.cyclesMap_i, hcy] at hwi
            exact hwi
          have hcg : c • g₀ = 0 := by
            rw [← hz₀, ← map_smul]; exact ((c2Ds k I K).2 (c • z₀)).mpr hmem
          have hc0 : c = 0 := (smul_eq_zero.mp hcg).resolve_right hg₀
          have hx0 : x = 0 := by
            have hm1 : fIn (S0.iCycles 0).hom :=
              (ModuleCat.mono_iff_injective (S0.iCycles 0)).mp inferInstance
            have hm2 : fIn e0.hom.hom := (ModuleCat.mono_iff_injective e0.hom).mp inferInstance
            exact hm1 (hm2 (by
              have : (S0.iCycles 0 ≫ e0.hom).hom x = 0 := hc0
              simpa using this))
          exact sub_eq_zero.mp (by rw [← hx, hx0, map_zero])
        · obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective (V.homologyπ 0)).mp inferInstance v
          let z : V.X 0 := (V.iCycles 0).hom y
          have hz : z ∈ LinearMap.ker (V.d 0 1).hom := by
            change (V.iCycles 0 ≫ V.d 0 1).hom y = 0; rw [V.iCycles_d]; rfl
          obtain ⟨c, hc⟩ := hspan (cocToD k I K ⟨z, hz⟩)
          have hsub : cocToD k I K (⟨z, hz⟩ - c • z₀) = 0 := by
            rw [map_sub, map_smul, hz₀, hc, sub_self]
          obtain ⟨w, hw⟩ := ((c2Ds k I K).2 _).mp hsub
          let xc : S0.cycles 0 :=
            (S0.liftCycles (e0.inv) 1 (ComplexShape.next_eq' _ rfl) (by
              exact (HomologicalComplex.isZero_single_obj_X (cUp ℤ) 0
                (mOf k k) 1 one_ne_zero).eq_of_tgt _ _)).hom c
          refine ⟨(S0.homologyπ 0).hom xc, ?_⟩
          rw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality,
            ModuleCat.comp_apply]
          apply sub_eq_zero.mp; rw [← map_sub]
          have hdiff : (V.iCycles 0).hom ((HomologicalComplex.cyclesMap ι 0).hom xc - y) =
              (V.d (-1) 0).hom (-w) := by
            rw [map_sub, ← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i]
            have hxc : (S0.iCycles 0 ≫ ι.f 0).hom xc = c • z₀.1 := by
              have hι0 : ι.f 0 = e0.hom ≫ α0 := by simp [ι]
              have hli : (S0.iCycles 0).hom xc = e0.inv.hom c :=
                congrArg (fun q => (ModuleCat.Hom.hom q) c)
                  (S0.liftCycles_i e0.inv 1 (ComplexShape.next_eq' _ rfl) _)
              rw [hι0, ModuleCat.comp_apply, hli, ← ModuleCat.comp_apply, ← cAs,
                e0.inv_hom_id, idC]; rfl
            rw [hxc, map_neg]; change c • z₀.1 - z = -(V.d (-1) 0).hom w
            rw [show (V.d (-1) 0).hom w = z - c • z₀.1 from hw, neg_sub]
          have htc : (HomologicalComplex.cyclesMap ι 0).hom xc - y =
              (V.toCycles (-1) 0).hom (-w) :=
            ((ModuleCat.mono_iff_injective (V.iCycles 0)).mp inferInstance)
              (by rw [hdiff, ← ModuleCat.comp_apply, V.toCycles_i])
          rw [htc, ← ModuleCat.comp_apply, V.toCycles_comp_homologyπ]; rfl
      exact (ConcreteCategory.isIso_iff_bijective _).mpr hbij
    · refine (quasiIsoAt_iff_isIso_homologyMap ι m).mpr ?_
      have hz1 : IsZero (S0.homology m) := (S0.exactAt_iff_isZero_homology m).mp
          (HomologicalComplex.ExactAt.of_isZero
            (HomologicalComplex.isZero_single_obj_X (cUp ℤ) 0 _ m hm))
      have hz2 : IsZero (V.homology m) := (V.exactAt_iff_isZero_homology m).mp (exAtCoc k V m
            (homCpxEx k I K m (hother m hm)))
      exact ⟨⟨0, hz1.eq_of_src _ _, hz2.eq_of_src _ _⟩⟩⟩
  have : IsIso (DerivedCategory.Q.map ι) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := ModuleCat.{u} k) ι).mpr hqi
  exact ⟨((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} k) 0).app _) ≪≫
    asIso (DerivedCategory.Q.map ι)⟩
lemma homTo1Zero [HasDerivedCategory.{u + 1} (ModuleCat.{u} k)]
    {C : Type (u + 1)} [Category.{u} C] [Abelian C] [Linear k C]
    [HasDerivedCategory.{u + 1} C] (I K : cCh C ℤ) [K.IsKInjective]
    (hzero : ∀ g : DerivedCategory.Q.obj I ⟶ DerivedCategory.Q.obj K, g = 0)
    (α : DerivedCategory.Q.obj (hCx k I K) ⟶ (dSg (ModuleCat.{u} k) 0).obj (mOf k k)) :
    α = 0 := by
  let V := hCx k I K
  let S0 := (CochainComplex.singleFunctor (ModuleCat.{u} k) (0 : ℤ)).obj (mOf k k)
  have _ : S0.IsKInjective := kInjFld k S0
  let e0 := (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} k) 0).app (mOf k k)
  obtain ⟨f, hf⟩ := (c2Ds k V S0).1 (α ≫ e0.hom)
  let φ : V ⟶ S0 := Cocycle.homOf ⟨f.1, f.2⟩
  have hker : ∀ x : V.X 0, (V.d 0 1).hom x = 0 → (φ.f 0).hom x = 0 := fun x hx => by
    obtain ⟨w, rfl⟩ := homCpxEx k I K 0
      (fun g => by
        rw [← cancel_mono ((shZ (dCt C) ℤ).hom.app _), zero_comp]; exact hzero _) x hx
    change (V.d (-1) 0 ≫ φ.f 0).hom w = 0
    have hφm : φ.f (-1) = 0 := (HomologicalComplex.isZero_single_obj_X (cUp ℤ) 0
        (mOf k k) (-1) (by omega)).eq_of_tgt _ _
    rw [← φ.comm (-1) 0, hφm, zero_comp]; rfl
  let R1 : Submodule k (V.X 1) := LinearMap.range (V.d 0 1).hom
  obtain ⟨C1, hC1⟩ := Submodule.exists_isCompl R1
  let d01Surj : V.X 0 →ₗ[k] R1 := LinearMap.rangeRestrict (V.d 0 1).hom
  have hfact : ∀ y : R1, ∃ s : S0.X 0, ∀ x : V.X 0, d01Surj x = y → (φ.f 0).hom x = s := by
    rintro ⟨_, x₀, rfl⟩; refine ⟨(φ.f 0).hom x₀, fun x hx => ?_⟩
    apply sub_eq_zero.mp; rw [← map_sub]
    exact hker (x - x₀) (by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hx)
  let gR : R1 →ₗ[k] S0.X 0 :=
    { toFun := fun y => (hfact y).choose
      map_add' := fun y₁ y₂ => by
        obtain ⟨x₁, rfl⟩ := LinearMap.surjective_rangeRestrict (V.d 0 1).hom y₁
        obtain ⟨x₂, rfl⟩ := LinearMap.surjective_rangeRestrict (V.d 0 1).hom y₂
        rw [← (hfact _).choose_spec (x₁ + x₂) (map_add _ x₁ x₂), map_add,
          (hfact _).choose_spec x₁ rfl, (hfact _).choose_spec x₂ rfl]
      map_smul' := fun c y => by
        obtain ⟨x, rfl⟩ := LinearMap.surjective_rangeRestrict (V.d 0 1).hom y
        rw [← (hfact _).choose_spec (c • x) (map_smul _ c x), map_smul,
          (hfact _).choose_spec x rfl]; rfl }
  let h10 : V.X 1 ⟶ S0.X 0 := mHm (gR.comp (R1.projectionOnto C1 hC1))
  have hh10 : V.d 0 1 ≫ h10 = φ.f 0 := by
    apply mEx; ext x : 1; change gR (R1.projectionOnto C1 hC1 (d01Surj x).1) = (φ.f 0).hom x
    rw [Submodule.projectionOnto_apply_left hC1 (d01Surj x)]
    exact ((hfact (d01Surj x)).choose_spec x rfl).symm
  have hhom : Homotopy φ 0 :=
    { hom := fun j i =>
        if hj : j = 1 then if hi : i = 0 then
          eqToHom (congrArg V.X hj) ≫ h10 ≫ eqToHom (congrArg S0.X hi.symm)
        else 0 else 0
      zero := fun j i hji => by
        by_cases hj : j = 1
        · subst hj
          have hi0 : i ≠ 0 := fun hi0 => hji (by change i + 1 = 1; omega)
          rw [dif_pos rfl, dif_neg hi0]
        · rw [dif_neg hj]
      comm := fun n => by
        by_cases hn : n = 0
        · subst hn
          rw [dNext_eq _ (show (cUp ℤ).Rel 0 1 from rfl),
            prevD_eq _ (show (cUp ℤ).Rel (-1) 0 from naC 1)]
          simp [hh10]
        · exact (HomologicalComplex.isZero_single_obj_X (cUp ℤ) 0 (mOf k k) n hn).eq_of_tgt _ _ }
  have hQ0 : cocToD k V S0 f = 0 :=
    ((c2Ds k V S0).2 f).mpr ⟨Cochain.ofHomotopy hhom, by
      change δ (-1) 0 (Cochain.ofHomotopy hhom) = f.1
      rw [δ_ofHomotopy, Cochain.ofHom_zero, sub_zero,
        Cocycle.cochain_ofHom_homOf_eq_coe ⟨f.1, f.2⟩]⟩
  exact (cancel_mono e0.hom).mp (by rw [zero_comp, ← hf, hQ0])
lemma repMapNe0 [HasDerivedCategory.{u + 1} (ModuleCat.{u} k)]
    {C : Type (u + 1)} [Category.{u} C] [Abelian C] [Linear k C]
    [HasDerivedCategory.{u + 1} C]
    (P : ObjectProperty (dCt C)) [P.IsTriangulated]
    (S : cCh C ℤ → Prop) (h0 : S (zCpx C)) (hshift : ∀ K, S K → ∀ n : ℤ, S (K⟦n⟧))
    (hcone : ∀ {X Y} (φ : X ⟶ Y), S X → S Y → S (mCn φ))
    (hKInj : ∀ K, S K → K.IsKInjective) (hP : ∀ K, S K → P (DerivedCategory.Q.obj K))
    (hess : ∀ Z, P Z → ∃ K, S K ∧ Nonempty (DerivedCategory.Q.obj K ≅ Z))
    (I : cCh C ℤ) {Z₁ Z₂ : P.FullSubcategory} (u : Z₁ ⟶ Z₂)
    (g : DerivedCategory.Q.obj I ⟶ Z₁.1) (hgu : g ≫ u.hom ≠ 0) :
    let E := subDGE k P S h0 hshift hcone hKInj hP hess
    (indF E (modDGE k) (repDGF k S I)).map u ≠ 0 := by
  intro E h0map
  let E' := modDGE k
  let Phi : DGFunctor E.dg E'.dg := repDGF k S I
  let K₁ := (E.toT_essSurj Z₁).choose
  let e₁ : E.toT K₁ ≅ Z₁ := (E.toT_essSurj Z₁).choose_spec.some
  let K₂ := (E.toT_essSurj Z₂).choose
  let e₂ : E.toT K₂ ≅ Z₂ := (E.toT_essSurj Z₂).choose_spec.some
  have _ : K₁.1.IsKInjective := hKInj K₁.1 K₁.2
  have _ : K₂.1.IsKInjective := hKInj K₂.1 K₂.2
  obtain ⟨f, hf⟩ := E.mapT_surjective (e₁.hom ≫ u ≫ e₂.inv)
  have hPf0 : E'.mapT ⟨((Phi.map K₁ K₂).f 0).hom f.1, dgF_coc Phi f⟩ = 0 :=
    (h0mT E E' Phi f).symm.trans (hf.symm ▸ h0map)
  obtain ⟨h, hh⟩ := (E'.mapT_eq_zero_iff _).mp hPf0
  obtain ⟨α, hα⟩ := (c2Ds k I K₁.1).1 (g ≫ e₁.inv.hom)
  let h' : Cochain (hCx k I K₁.1) (hCx k I K₂.1) (-1) := h
  have hh' : δ (-1) 0 h' = ((Phi.map K₁ K₂).f 0).hom f.1 := hh
  have hev := congrArg (fun (z : Cochain (hCx k I K₁.1) (hCx k I K₂.1) 0) =>
    (z.v 0 0 (add_zero 0)).hom α.1) hh'
  rw [δ_v (-1) 0 (naC 1) h' 0 0 (add_zero 0) (-1) 1 (by omega) (zero_add 1)] at hev
  simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply,
    Int.negOnePow_zero, one_smul] at hev
  have hα0 : ((hCx k I K₁.1).d 0 1).hom α.1 = 0 := α.2
  rw [hα0, map_zero, add_zero] at hev
  have hcob : α.1.comp f.1 (add_zero 0) ∈ LinearMap.range ((hCx k I K₂.1).d (-1) 0).hom :=
    ⟨(h'.v 0 (-1) (zero_add (-1))).hom α.1, hev⟩
  let L₁ : cCh C ℤ := K₁.1
  let L₂ : cCh C ℤ := K₂.1
  let α0 : Cochain I L₁ 0 := α.1
  let f0 : Cochain L₁ L₂ 0 := f.1
  have hcf : δ 0 1 (α0.comp f0 (add_zero 0)) = 0 := by
    have hdf : δ 0 1 f0 = 0 := f.2
    have hdα : δ 0 1 α0 = 0 := α.2
    rw [δ_comp α0 f0 (add_zero 0) 1 1 1 (zero_add 1) (zero_add 1) (zero_add 1),
      hdf, hdα, Cochain.comp_zero, Cochain.zero_comp, smul_zero, add_zero]
  have hcomp0 : cocToD k I L₂ ⟨α0.comp f0 (add_zero 0), hcf⟩ = 0 := ((c2Ds k I L₂).2 _).mpr hcob
  have hsplit : cocToD k I L₂ ⟨α0.comp f0 (add_zero 0), hcf⟩ =
      cocToD k I L₁ α ≫ cocToD k L₁ L₂ f := by
    have hc : Cocycle.homOf (⟨α0.comp f0 (add_zero 0), hcf⟩ : Cocycle I L₂ 0) =
        Cocycle.homOf ⟨α0, α.2⟩ ≫ Cocycle.homOf ⟨f0, f.2⟩ :=
      HomologicalComplex.Hom.ext (funext fun p =>
        Cochain.comp_v α0 f0 (add_zero 0) p p p (add_zero p) (add_zero p))
    exact (congrArg DerivedCategory.Q.map hc).trans (DerivedCategory.Q.map_comp _ _)
  have hf' : cocToD k L₁ L₂ f = e₁.hom.hom ≫ u.hom ≫ e₂.inv.hom :=
    congrArg (fun φ : E.toT K₁ ⟶ E.toT K₂ => φ.hom) hf
  rw [hsplit, hα, hf'] at hcomp0
  have he1 : e₁.inv.hom ≫ e₁.hom.hom = 𝟙 Z₁.1 :=
    congrArg InducedCategory.Hom.hom e₁.inv_hom_id
  have he2 : e₂.inv.hom ≫ e₂.hom.hom = 𝟙 Z₂.1 :=
    congrArg InducedCategory.Hom.hom e₂.inv_hom_id
  have : g ≫ u.hom = 0 := by
    have h1 : ((g ≫ e₁.inv.hom) ≫ e₁.hom.hom ≫ u.hom ≫ e₂.inv.hom) ≫ e₂.hom.hom =
        0 ≫ e₂.hom.hom := congrArg (· ≫ e₂.hom.hom) hcomp0
    simp only [cAs, zero_comp] at h1; rw [← cAs e₁.inv.hom, he1, idC, he2, cId] at h1; exact h1
  exact hgu this
end DetectionLemmas
lemma kInjOfInj {C : Type (u + 1)} [Category.{u} C] [Abelian C]
    (K : cCh C ℤ) (ha : ∃ a : ℤ, K.IsStrictlyGE a)
    (_ : ∀ n : ℤ, Injective (K.X n)) : K.IsKInjective := by
  obtain ⟨a, _⟩ := ha
  exact CochainComplex.isKInjective_of_injective K a
lemma exInjRes {C : Type (u + 1)} [Category.{u} C] [Abelian C] [EnoughInjectives C]
    [HasDerivedCategory.{u + 1} C] (Z : dCt C) (a : ℤ) [Z.IsGE a] :
    ∃ K : cCh C ℤ, (∃ b : ℤ, K.IsStrictlyGE b) ∧ (∀ n : ℤ, Injective (K.X n)) ∧
      Nonempty (DerivedCategory.Q.obj K ≅ Z) := by
  obtain ⟨L, _, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE Z a
  obtain ⟨M, hMa, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective ⟨L, ⟨a, inferInstance⟩⟩ a
  have _ : QuasiIso i.hom := hi
  let K : cCh C ℤ := ((InjectiveObject.ι C).mapCochainComplexPlus.obj M).obj
  have hKa : K.IsStrictlyGE a := (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff M.obj
      (InjectiveObject.ι C) a).mpr hMa
  exact ⟨K, ⟨a, hKa⟩, fun n => (M.obj.X n).2,
    ⟨(asIso (DerivedCategory.Q.map i.hom)).symm ≪≫ e.symm⟩⟩
end S3
open AlgebraicGeometry CategoryTheory Limits Pretriangulated
open TopologicalSpace Opposite
namespace S4h
universe u
lemma kInj0 {C : Type (u + 1)} [Category.{u} C] [Abelian C]
    (Z : cCh C ℤ) (hZ : IsZero Z) : Z.IsKInjective := by
  rw [CochainComplex.isKInjective_iff_rightOrthogonal]; intro K _ f
  exact ((HomotopyCategory.quotient C (cUp ℤ)).map_isZero hZ).eq_of_tgt _ _
lemma kInjCone {C : Type (u + 1)} [Category.{u} C] [Abelian C] {K₁ K₂ : cCh C ℤ} (φ : K₁ ⟶ K₂)
    [K₁.IsKInjective] [K₂.IsKInjective] :
    (mCn φ).IsKInjective := by
  rw [CochainComplex.isKInjective_iff_rightOrthogonal]; intro A u hA
  have hT := HomotopyCategory.mappingCone_triangleh_distinguished φ
  have huδ : u ≫ (CochainComplex.mappingCone.triangleh φ).mor₃ = 0 := by
    have : (K₁⟦(1 : ℤ)⟧).IsKInjective := inferInstance
    let e := ((HomotopyCategory.quotient C (cUp ℤ)).commShiftIso (1 : ℤ)).app K₁
    have h0 : (u ≫ (CochainComplex.mappingCone.triangleh φ).mor₃) ≫ e.inv = 0 :=
      CochainComplex.IsKInjective.rightOrthogonal (K₁⟦(1 : ℤ)⟧) _ hA
    exact (cancel_mono e.inv).mp (h0.trans (zero_comp (f := e.inv)).symm)
  obtain ⟨v, hv⟩ := Pretriangulated.Triangle.coyoneda_exact₃ _ hT u huδ
  have hv0 : v = 0 := CochainComplex.IsKInjective.rightOrthogonal K₂ v hA
  exact hv.trans ((congrArg (· ≫ (CochainComplex.mappingCone.triangleh φ).mor₂) hv0).trans
    zero_comp)
lemma epiLoc {X : Scheme.{u}} {B C : X.Modules} (g : B ⟶ C)
    (hloc : ∀ (U : X.Opens) (x : X), x ∈ U → ∀ c : C.val.obj (op U),
      ∃ (W : X.Opens) (hW : W ≤ U), x ∈ W ∧
        ∃ b : B.val.obj (op W), (g.val.app (op W)).hom b = (C.val.map (hLE hW).op).hom c) :
    Epi g :=
  ⟨fun {D} h₁ h₂ heq => by
    let δ : C ⟶ D := h₁ - h₂
    have hgδ : g ≫ δ = 0 := by simp [δ, Preadditive.comp_sub, heq]
    suffices h0 : δ = 0 from sub_eq_zero.mp h0
    apply sEx; apply pEx; funext U; apply mEx; apply lEx; intro c
    have hcov : ∀ x : U.unop, ∃ (W : X.Opens) (hW : W ≤ U.unop), x.1 ∈ W ∧
        (D.val.map (hLE hW).op).hom ((δ.val.app U).hom c) = 0 := fun x => by
      obtain ⟨W, hW, hxW, b, hb⟩ := hloc U.unop x.1 x.2 c
      refine ⟨W, hW, hxW, ?_⟩
      have hn : (D.val.map (hLE hW).op).hom ((δ.val.app U).hom c) =
          (δ.val.app (op W)).hom ((C.val.map (hLE hW).op).hom c) :=
        (congrArg (fun ψ => (ModuleCat.Hom.hom ψ) c) (δ.val.naturality (hLE hW).op)).symm
      rw [hn, ← hb]; exact congrArg (fun φ => ((SheafOfModules.Hom.val φ).app (op W)).hom b) hgδ
    choose W hW hxW hzero using hcov
    have hsup : (⨆ x : U.unop, W x) = U.unop :=
      le_antisymm (iSup_le hW) (fun y hy => Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxW ⟨y, hy⟩⟩)
    obtain ⟨_, _, huniq⟩ :=
      (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing D.presheaf).mp D.isSheaf W
        (fun _ => 0) (fun _ _ => by simp)
    let eSup := D.presheaf.mapIso (eqToIso hsup).op
    have hres : ∀ (s : D.val.obj U) (x : U.unop),
        (D.presheaf.map (hLE (le_iSup W x)).op).hom (eSup.hom.hom s) =
          (D.val.map (hLE (hW x)).op).hom s := fun s x =>
      congrArg (fun ψ => (AddCommGrpCat.Hom.hom ψ) s) (D.presheaf.map_comp _ _).symm
    have h1 := huniq (eSup.hom.hom ((δ.val.app U).hom c)) (fun x => (hres _ x).trans (hzero x))
    have h2 := huniq (eSup.hom.hom 0) (fun x => (hres 0 x).trans (map_zero _))
    exact (ConcreteCategory.bijective_of_isIso eSup.hom).1 (h1.trans h2.symm)⟩
lemma monoApp
    (hker_app : ∀ {X : Scheme.{u}} {A B C : X.Modules} {f : A ⟶ B} {g : B ⟶ C} (hfg : f ≫ g = 0),
      (sMk f g hfg).Exact → [Mono f] →
      ∀ (U : X.Opens) (b : B.val.obj (op U)), (g.val.app (op U)).hom b = 0 →
        ∃ a : A.val.obj (op U), (f.val.app (op U)).hom a = b)
    {X : Scheme.{u}} {A B : X.Modules} (f : A ⟶ B) [Mono f]
    (U : X.Opens) : fIn (f.val.app (op U)).hom := by
  intro a₁ a₂ heq
  have hf0 : (f.val.app (op U)).hom (a₁ - a₂) = 0 := by rw [map_sub, heq, sub_self]
  let Z : X.Modules := ⊥_ X.Modules
  have hZ : IsZero Z := Limits.initialIsInitial.isZero
  have hmono0 : Mono (0 : Z ⟶ A) := ⟨fun _ _ _ => hZ.eq_of_tgt _ _⟩
  have hex : (sMk (0 : Z ⟶ A) f zero_comp).Exact :=
    (sMk (0 : Z ⟶ A) f zero_comp).exact_of_f_is_kernel
      (KernelFork.IsLimit.ofι (0 : Z ⟶ A) zero_comp (fun {_} _ _ => 0)
        (fun {_} k hk => (cancel_mono f).mp (zero_comp.trans hk.symm))
        (fun {_} _ _ _ _ => hZ.eq_of_tgt _ _))
  obtain ⟨z, hz⟩ := hker_app (zero_comp : (0 : Z ⟶ A) ≫ f = 0) hex U (a₁ - a₂) hf0
  have hz0 : z = 0 := by
    have h0id : (𝟙 Z : Z ⟶ Z) = 0 := hZ.eq_of_src _ _
    exact congrArg (fun ψ : Z ⟶ Z => (ψ.val.app (op U)).hom z) h0id
  rw [hz0, map_zero] at hz; exact sub_eq_zero.mp hz.symm
lemma sesOfLoc {X : Scheme.{u}} {A B C : X.Modules} (f : A ⟶ B) (g : B ⟶ C)
    (hinj : ∀ U : X.Opens, fIn (f.val.app (op U)).hom)
    (hfg : f ≫ g = 0)
    (hker : ∀ (U : X.Opens) (b : B.val.obj (op U)), (g.val.app (op U)).hom b = 0 →
      ∃ a : A.val.obj (op U), (f.val.app (op U)).hom a = b)
    (hloc : ∀ (U : X.Opens) (x : X), x ∈ U → ∀ c : C.val.obj (op U),
      ∃ (W : X.Opens) (hW : W ≤ U), x ∈ W ∧
        ∃ b : B.val.obj (op W), (g.val.app (op W)).hom b = (C.val.map (hLE hW).op).hom c) :
    (sMk f g hfg).ShortExact := by
  have hmono : Mono f := ⟨fun {D} h₁ h₂ heq => by
    apply sEx; apply pEx; funext U; apply mEx; apply lEx; intro d
    exact hinj U.unop (congrArg (fun φ => ((SheafOfModules.Hom.val φ).app U).hom d) heq)⟩
  have hepi : Epi g := epiLoc g hloc
  have hK : IsLimit (KernelFork.ofι f hfg) := KernelFork.IsLimit.ofι f hfg (fun {W} k hk =>
        let g0 (U : X.Opensᵒᵖ) (w : W.val.obj U) : (g.val.app U).hom ((k.val.app U).hom w) = 0 :=
          congrArg (fun φ => ((SheafOfModules.Hom.val φ).app U).hom w) hk
        { val :=
            { app := fun U => mHm
                { toFun := fun w => (hker U.unop ((k.val.app U).hom w) (g0 U w)).choose
                  map_add' := fun w₁ w₂ => hinj U.unop (by
                    have h12 := (hker U.unop _ (g0 U (w₁ + w₂))).choose_spec
                    have h1 := (hker U.unop _ (g0 U w₁)).choose_spec
                    have h2 := (hker U.unop _ (g0 U w₂)).choose_spec
                    exact h12.trans ((map_add (k.val.app U).hom w₁ w₂).trans
                      ((congrArg₂ (· + ·) h1.symm h2.symm).trans
                        (map_add (f.val.app U).hom _ _).symm)))
                  map_smul' := fun r w => hinj U.unop (by
                    have hrw := (hker U.unop _ (g0 U (r • w))).choose_spec
                    have hw := (hker U.unop _ (g0 U w)).choose_spec
                    exact hrw.trans (((k.val.app U).hom.map_smul r w).trans
                      ((congrArg (r • ·) hw.symm).trans ((f.val.app U).hom.map_smul r _).symm))) }
              naturality := fun {U₁ U₂} i => by
                apply mEx; apply lEx; intro w; apply hinj U₂.unop
                have hn1 := congrArg (fun ψ => (ModuleCat.Hom.hom ψ)
                  ((hker U₁.unop _ (g0 U₁ w)).choose)) (f.val.naturality i)
                have hn2 := congrArg (fun ψ => (ModuleCat.Hom.hom ψ) w) (k.val.naturality i)
                exact ((hker U₂.unop _ (g0 U₂ _)).choose_spec.trans hn2).trans
                  ((congrArg _ (hker U₁.unop _ (g0 U₁ w)).choose_spec).symm.trans hn1.symm) } })
      (fun {W} k hk => by
        apply sEx; apply pEx; funext U; apply mEx; apply lEx; intro w
        exact (hker U.unop ((k.val.app U).hom w)
          (congrArg (fun φ => ((SheafOfModules.Hom.val φ).app U).hom w) hk)).choose_spec)
      (fun {W} k hk m hm => (cancel_mono f).mp (hm.trans (by
        apply sEx; apply pEx; funext U; apply mEx; apply lEx; intro w
        exact ((hker U.unop ((k.val.app U).hom w)
          (congrArg (fun φ => ((SheafOfModules.Hom.val φ).app U).hom w) hk)).choose_spec).symm)))
  exact { exact := (sMk f g hfg).exact_of_f_is_kernel hK, mono_f := hmono, epi_g := hepi }
lemma resEx
    (hker_app : ∀ {X : Scheme.{u}} {A B C : X.Modules} {f : A ⟶ B} {g : B ⟶ C} (hfg : f ≫ g = 0),
      (sMk f g hfg).Exact → [Mono f] →
      ∀ (U : X.Opens) (b : B.val.obj (op U)), (g.val.app (op U)).hom b = 0 →
        ∃ a : A.val.obj (op U), (f.val.app (op U)).hom a = b)
    (hepi_loc : ∀ {X : Scheme.{u}} {B C : X.Modules} (g : B ⟶ C) [Epi g]
      (U : X.Opens) (c : C.val.obj (op U)) (x : X), x ∈ U →
      ∃ (W : X.Opens) (hW : W ≤ U), x ∈ W ∧
        ∃ b : B.val.obj (op W), (g.val.app (op W)).hom b = (C.val.map (hLE hW).op).hom c)
    {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    {A B C : X.Modules} {f : A ⟶ B} {g : B ⟶ C} (hfg : f ≫ g = 0)
    (hex : (sMk f g hfg).Exact) :
    let rF := sRf j
    (sMk (rF.map f) (rF.map g) (by rw [← rF.map_comp, hfg, rF.map_zero])).Exact := by
  intro rF
  let p : A ⟶ Limits.image f := Limits.factorThruImage f
  let ι : Limits.image f ⟶ B := Limits.image.ι f
  have hpι : p ≫ ι = f := Limits.image.fac f
  have hιg : ι ≫ g = 0 := (cancel_epi p).mp (by rw [← cAs, hpι, hfg, comp_zero])
  have hex_ι : (sMk ι g hιg).Exact := by
    rw [ShortComplex.exact_iff_epi_kernel_lift] at hex ⊢
    have heq : p ≫ kernel.lift g ι hιg = kernel.lift g f hfg :=
      (cancel_mono (kernel.ι g)).mp (by simp [hpι])
    have : Epi (p ≫ kernel.lift g ι hιg) := heq.symm ▸ hex
    exact epi_of_epi p _
  have hepi_rp : Epi (rF.map p) := epiLoc (rF.map p) fun U y hy c => by
    obtain ⟨W, hW, hxW, a, ha⟩ := hepi_loc p (j ''ᵁ U) c (j.base y) ⟨y, hy, rfl⟩
    have hpre : j ''ᵁ (j ⁻¹ᵁ W) ≤ W := fun _ ⟨z, hz, he⟩ => he ▸ hz
    have hsub : j ⁻¹ᵁ W ≤ U := fun z hz =>
      let ⟨z', hz', hzz'⟩ := hW hz; (j.isOpenEmbedding.injective hzz') ▸ hz'
    refine ⟨j ⁻¹ᵁ W, hsub, hxW, (A.val.map (hLE hpre).op).hom a, ?_⟩
    have hle_c : j ''ᵁ (j ⁻¹ᵁ W) ≤ j ''ᵁ U := hpre.trans hW
    exact (congrArg (fun ψ => (ModuleCat.Hom.hom ψ) a) (p.val.naturality (hLE hpre).op)).trans
      ((congrArg ((Limits.image f).val.map (hLE hpre).op).hom ha).trans
        (congrArg (fun ψ => (AddCommGrpCat.Hom.hom ψ) c)
          ((Limits.image f).presheaf.map_comp (hLE hW).op (hLE hpre).op)).symm)
  let pg : B ⟶ Limits.image g := Limits.factorThruImage g
  let ιg : Limits.image g ⟶ C := Limits.image.ι g
  have hιpg : ι ≫ pg = 0 := (cancel_mono ιg).mp (by rw [cAs, Limits.image.fac g, hιg, zero_comp])
  have hS_r : (sMk (rF.map ι) (rF.map pg) (by rw [← rF.map_comp, hιpg, rF.map_zero])).ShortExact :=
    sesOfLoc (rF.map ι) (rF.map pg) (fun U => monoApp hker_app ι (j ''ᵁ U)) _
      (fun U b hb => hker_app hιg hex_ι (j ''ᵁ U) b (by
        have h1 : ((pg ≫ ιg).val.app (op (j ''ᵁ U))).hom b = 0 :=
          (congrArg (ιg.val.app (op (j ''ᵁ U))).hom hb).trans (map_zero _)
        rwa [Limits.image.fac g] at h1))
      (fun U y hy c => by
        obtain ⟨W, hW, hxW, b, hb⟩ := hepi_loc pg (j ''ᵁ U) c (j.base y) ⟨y, hy, rfl⟩
        have hpre : j ''ᵁ (j ⁻¹ᵁ W) ≤ W := fun _ ⟨z, hz, he⟩ => he ▸ hz
        have hsub : j ⁻¹ᵁ W ≤ U := fun z hz =>
          let ⟨z', hz', hzz'⟩ := hW hz; (j.isOpenEmbedding.injective hzz') ▸ hz'
        have hle_c : j ''ᵁ (j ⁻¹ᵁ W) ≤ j ''ᵁ U := hpre.trans hW
        exact ⟨j ⁻¹ᵁ W, hsub, hxW, (B.val.map (hLE hpre).op).hom b,
          (congrArg (fun ψ => (ModuleCat.Hom.hom ψ) b) (pg.val.naturality (hLE hpre).op)).trans
            ((congrArg ((Limits.image g).val.map (hLE hpre).op).hom hb).trans
              (congrArg (fun ψ => (AddCommGrpCat.Hom.hom ψ) c)
                ((Limits.image g).presheaf.map_comp (hLE hW).op (hLE hpre).op)).symm)⟩)
  have hmono_rιg : Mono (rF.map ιg) := ⟨fun h₁ h₂ heq => by
    apply sEx; apply pEx; funext U; apply mEx; apply lEx; intro w
    exact monoApp hker_app ιg (j ''ᵁ U.unop)
      (congrArg (fun φ => ((SheafOfModules.Hom.val φ).app U).hom w) heq)⟩
  have := hS_r.mono_f
  let hK1 := hS_r.exact.fIsKernel
  have hkpg : ∀ {W : Y.Modules} (k : W ⟶ rF.obj B), k ≫ rF.map g = 0 → k ≫ rF.map pg = 0 :=
    fun k hk => (cancel_mono (rF.map ιg)).mp (by
      rw [cAs, ← rF.map_comp, Limits.image.fac g, hk, zero_comp])
  have hK2 : IsLimit (KernelFork.ofι (rF.map ι) (by rw [← rF.map_comp, hιg, rF.map_zero])) :=
    KernelFork.IsLimit.ofι (rF.map ι) _ (fun {W} k hk => hK1.lift (KernelFork.ofι k (hkpg k hk)))
      (fun {W} k hk => hK1.fac (KernelFork.ofι k (hkpg k hk)) WalkingParallelPair.zero)
      (fun {W} k hk m hm => (cancel_mono (rF.map ι)).mp
        (hm.trans (hK1.fac (KernelFork.ofι k (hkpg k hk)) WalkingParallelPair.zero).symm))
  have hex_rι : (sMk (rF.map ι) (rF.map g) (by rw [← rF.map_comp, hιg, rF.map_zero])).Exact :=
    (sMk _ _ _).exact_of_f_is_kernel hK2
  rw [ShortComplex.exact_iff_epi_kernel_lift] at hex_rι ⊢
  have hkl : rF.map p ≫ kernel.lift (rF.map g) (rF.map ι)
        (by rw [← rF.map_comp, hιg, rF.map_zero]) =
      kernel.lift (rF.map g) (rF.map f) (by rw [← rF.map_comp, hfg, rF.map_zero]) :=
    (cancel_mono (kernel.ι (rF.map g))).mp
      (by rw [cAs, kernel.lift_ι, kernel.lift_ι, ← rF.map_comp, hpι])
  have : Epi (rF.map p ≫ kernel.lift (rF.map g) (rF.map ι) _) := epi_comp (rF.map p) _
  rwa [hkl] at this
private lemma tLocI {S : Type u} [CommRing S] (Q : ModuleCat.{u} (cOf S)) (a : S) :
    IsLocalizedModule (sPw (a : cOf S)) (tOp Q (bOp a)).hom :=
  IsLocalizedModule.of_linearEquiv (sPw (a : cOf S)) (StructureSheaf.toOpenₗ (cOf S) Q (bOp a))
    ((tilde.modulesSpecToSheafIso Q).app _).toLinearEquiv.symm
private lemma tMk_eq {S : Type u} [CommRing S] {P Q : ModuleCat.{u} (cOf S)} (a : S)
    [IsLocalizedModule (sPw (a : cOf S)) (tOp P (bOp a)).hom]
    [IsLocalizedModule (sPw (a : cOf S)) (tOp Q (bOp a)).hom]
    (φ : P ⟶ Q) (p : P) (s : sPw (a : cOf S)) :
    ((mSS.map (tilde.map φ)).1.app (op (bOp a))).hom (lMk (tOp P (bOp a)).hom p s) =
      lMk (tOp Q (bOp a)).hom (φ.hom p) s := by
  symm; rw [lEI]
  have h1 := congrArg ((mSS.map (tilde.map φ)).1.app (op (bOp a))).hom
    (lCn (tOp P (bOp a)).hom p s)
  have hsm := ((mSS.map (tilde.map φ)).1.app (op (bOp a))).hom.map_smul (s : cOf S)
    (lMk (tOp P (bOp a)).hom p s)
  have h2 := (congrArg (fun ψ => (ModuleCat.Hom.hom ψ) p) (tilde.toOpen_map_app φ (bOp a))).symm
  exact h2.trans (h1.symm.trans hsm)
private lemma tAddBOp {S : Type u} [CommRing S]
    (hpid : ∀ U : (Spec (cOf S)).Opens, ∃ a : S, U = bOp a) :
    (tilde.functor (R := cOf S)).Additive :=
  { map_add := fun {P Q} φ₁ φ₂ => by
      apply sEx; apply pEx; funext U; apply mEx; apply lEx; intro v; obtain ⟨a, ha⟩ := hpid U.unop
      suffices h : ∀ w : (mSS.obj (tilde P)).presheaf.obj (op (bOp a)),
          ((tilde.map (φ₁ + φ₂)).val.app (op (bOp a))).hom w =
          ((tilde.map φ₁ + tilde.map φ₂).val.app (op (bOp a))).hom w by
        have hU : U = op (bOp a) := congrArg op ha; subst hU; exact h v
      have := tLocI P a; have := tLocI Q a
      intro w; obtain ⟨⟨p, s⟩, rfl⟩ := lSj (sPw (a : cOf S)) (tOp P (bOp a)).hom w
      exact (tMk_eq a (φ₁ + φ₂) p s).trans ((IsLocalizedModule.mk'_add (tOp Q (bOp a)).hom
          (φ₁.hom p) (φ₂.hom p) s).trans
          (congrArg₂ (· + ·) (tMk_eq a φ₁ p s).symm (tMk_eq a φ₂ p s).symm)) }
private lemma tFreeExt0 {S : Type u} [CommRing S]
    [HasDerivedCategory.{u + 1} (Spec (cOf S)).Modules]
    [(tilde.functor (R := cOf S)).Additive]
    (hunit : ∀ (q : ℤ), q ≠ 0 → ∀ α : (dSg (Spec (cOf S)).Modules 0).obj
          (sUn (Spec (cOf S)).ringCatSheaf) ⟶
        ((dSg (Spec (cOf S)).Modules 0).obj (sUn (Spec (cOf S)).ringCatSheaf))⟦q⟧, α = 0)
    (n : ℕ) (q : ℤ) (hq : q ≠ 0)
    (α : (dSg (Spec (cOf S)).Modules 0).obj (sUn (Spec (cOf S)).ringCatSheaf) ⟶
      ((dSg (Spec (cOf S)).Modules 0).obj
        (tilde (mOf (cOf S) (ULift.{u} (Fin n) → S))))⟦q⟧) : α = 0 := by
  let SC := cOf S
  let s0 := dSg (Spec SC).Modules 0
  let uS : (Spec SC).Modules := sUn (Spec SC).ringCatSheaf
  induction n with
  | zero =>
    have hZ0 : IsZero (mOf SC (ULift.{u} (Fin 0) → S)) := by
      rw [IsZero.iff_id_eq_zero]; apply mEx; apply lEx; intro v; funext ⟨i⟩; exact i.elim0
    exact ((shF _ q).map_isZero
      (s0.map_isZero ((tilde.functor (R := SC)).map_isZero hZ0))).eq_of_tgt _ _
  | succ n ih =>
    let M1 := mOf SC S
    let Mn := mOf SC (ULift.{u} (Fin n) → S)
    let Ms := mOf SC (ULift.{u} (Fin (n + 1)) → S)
    let p1 : Ms ⟶ M1 := mHm ⟨⟨fun v => v ⟨0⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    let pn : Ms ⟶ Mn := mHm ⟨⟨fun v j => v ⟨j.down.succ⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    let i1 : M1 ⟶ Ms := mHm ⟨⟨fun r j => Fin.cases r (fun _ => 0) j.down,
        fun _ _ => by funext ⟨j⟩; exact Fin.cases rfl (fun _ => (add_zero 0).symm) j⟩,
        fun r _ => by funext ⟨j⟩; exact Fin.cases rfl (fun _ => (smul_zero r).symm) j⟩
    let iN : Mn ⟶ Ms := mHm ⟨⟨fun w j => Fin.cases 0 (fun t => w ⟨t⟩) j.down,
        fun _ _ => by funext ⟨j⟩; exact Fin.cases (add_zero 0).symm (fun _ => rfl) j⟩,
        fun r _ => by funext ⟨j⟩; exact Fin.cases (smul_zero r).symm (fun _ => rfl) j⟩
    have hsplit : p1 ≫ i1 + pn ≫ iN = 𝟙 Ms := by
      apply mEx; apply lEx; intro v; funext ⟨j⟩
      exact Fin.cases (add_zero (v ⟨0⟩)) (fun t => zero_add (v ⟨t.succ⟩)) j
    let G := tilde.functor (R := SC) ⋙ s0 ⋙ shF _ q
    have hGid : G.map p1 ≫ G.map i1 + G.map pn ≫ G.map iN = 𝟙 (G.obj Ms) := by
      rw [← G.map_comp, ← G.map_comp, ← Functor.map_add, hsplit, G.map_id]
    have hα1 : α ≫ G.map p1 = 0 := by
      let e1q : G.obj M1 ≅ (s0.obj uS)⟦q⟧ := (shF _ q).mapIso (s0.mapIso tildeSelf)
      exact (cancel_mono e1q.hom).mp ((hunit q hq _).trans (zero_comp (f := e1q.hom)).symm)
    have hαn : α ≫ G.map pn = 0 := ih (α ≫ G.map pn)
    exact ((cId α).symm.trans ((congrArg (α ≫ ·) hGid.symm).trans
      ((Preadditive.comp_add _ _ _ α _ _).trans
        (congrArg₂ (· + ·) (cAs α _ _).symm (cAs α _ _).symm)))).trans
      (by rw [hα1, hαn, zero_comp, zero_comp, add_zero]; rfl)
private lemma tMapSes {S : Type u} [CommRing S] [IsPrincipalIdealRing S]
    (hpid : ∀ U : (Spec (cOf S)).Opens, ∃ a : S, U = bOp a)
    {M₁ M₂ M₃ : ModuleCat.{u} (cOf S)} (αL : M₁ ⟶ M₂) (βL : M₂ ⟶ M₃)
    (hα_inj : fIn αL.hom) (hαβ : αL ≫ βL = 0)
    (hex_mod : Function.Exact αL.hom βL.hom) (hβ_surj : fSj βL.hom) :
    have : (tilde.functor (R := cOf S)).Additive := tAddBOp hpid
    (sMk ((tilde.functor (R := cOf S)).map αL) ((tilde.functor (R := cOf S)).map βL)
      (by rw [← Functor.map_comp, hαβ, Functor.map_zero])).ShortExact := by
  let SC := cOf S
  let TF := tilde.functor (R := SC)
  have : TF.Additive := tAddBOp hpid
  have hTαβ : TF.map αL ≫ TF.map βL = 0 := by rw [← TF.map_comp, hαβ, TF.map_zero]
  have hb : ∀ a : S,
      let U : (Spec SC).Opens := bOp a
      fIn (((TF.map αL).val.app (op U)).hom) ∧
      (∀ b, ((TF.map βL).val.app (op U)).hom b = 0 → ∃ x, ((TF.map αL).val.app (op U)).hom x = b) ∧
      fSj (((TF.map βL).val.app (op U)).hom) := fun a => by
    have := tLocI M₁ a; have := tLocI M₂ a; have := tLocI M₃ a
    let Ma : Submonoid SC := sPw (a : SC)
    refine ⟨?_, ?_, ?_⟩
    · intro x₁ x₂ hxy
      obtain ⟨⟨p₁, s₁⟩, rfl⟩ := lSj Ma (tOp M₁ (bOp a)).hom x₁
      obtain ⟨⟨p₂, s₂⟩, rfl⟩ := lSj Ma (tOp M₁ (bOp a)).hom x₂
      obtain ⟨t, ht⟩ := (lEM _ _ _ _ _).mp
        ((tMk_eq a αL p₁ s₁).symm.trans (hxy.trans (tMk_eq a αL p₂ s₂)))
      exact (lEM (tOp M₁ (bOp a)).hom p₁ p₂ s₁ s₂).mpr
        ⟨t, hα_inj (by simpa only [Submonoid.smul_def, map_smul] using ht)⟩
    · intro y hy
      obtain ⟨⟨p, s⟩, rfl⟩ := lSj Ma (tOp M₂ (bOp a)).hom y
      obtain ⟨t, ht⟩ := (lE0 (tOp M₃ (bOp a)).hom s).mp ((tMk_eq a βL p s).symm.trans hy)
      obtain ⟨q, hq⟩ := (hex_mod ((t : SC) • p)).mp ((map_smul βL.hom (t : SC) p).trans ht)
      let x1 : (mSS.obj (tilde M₁)).presheaf.obj (op (bOp a)) := lMk (tOp M₁ (bOp a)).hom q (t * s)
      exact ⟨x1, (tMk_eq a αL q (t * s)).trans ((lEM
        (tOp M₂ (bOp a)).hom (αL.hom q) p (t * s) s).mpr
        ⟨1, by rw [hq]; simp only [one_smul, Submonoid.smul_def, mul_smul]
               exact smul_comm (t : SC) (s : SC) p⟩)⟩
    · intro y
      obtain ⟨⟨p, s⟩, rfl⟩ := lSj Ma (tOp M₃ (bOp a)).hom y
      obtain ⟨q, hq⟩ := hβ_surj p
      let x0 : (mSS.obj (tilde M₂)).presheaf.obj (op (bOp a)) := lMk (tOp M₂ (bOp a)).hom q s
      exact ⟨x0, (tMk_eq a βL q s).trans (congrArg (fun w => lMk (tOp M₃ (bOp a)).hom w s) hq)⟩
  exact sesOfLoc (TF.map αL) (TF.map βL)
    (fun U => by obtain ⟨a, rfl⟩ := hpid U; exact (hb a).1) hTαβ
    (fun U b h0 => by obtain ⟨a, rfl⟩ := hpid U; exact (hb a).2.1 b h0)
    (fun U x hx c => by
      obtain ⟨a, rfl⟩ := hpid U; obtain ⟨b, hbc⟩ := (hb a).2.2 c
      exact ⟨bOp a, le_rfl, hx, b, hbc.trans (congrArg (fun ψ => (ModuleCat.Hom.hom ψ) c)
          ((TF.obj M₃).val.map_id _)).symm⟩)
private def uHmTp {X : Scheme.{u}} (C : X.Modules) (c : C.val.obj (op ⊤)) :
    sUn X.ringCatSheaf ⟶ C :=
  { val :=
      { app := fun U => mHm
          ⟨⟨fun (r : X.ringCatSheaf.obj.obj U) =>
              let cU : C.val.obj U := (C.val.map (hLE (le_top : U.unop ≤ ⊤)).op).hom c
              r • cU,
            fun (r₁ : X.ringCatSheaf.obj.obj U) r₂ => add_smul r₁ r₂ _⟩,
            fun (r₁ : X.ringCatSheaf.obj.obj U) (r₂ : X.ringCatSheaf.obj.obj U) =>
              mul_smul r₁ r₂ _⟩
        naturality := fun {U₁ U₂} i => by
          apply mEx; apply lEx; intro (r : X.ringCatSheaf.obj.obj U₁)
          exact ((C.val.map_smul i r _).trans (congrArg _
            (congrArg (fun ψ => (AddCommGrpCat.Hom.hom ψ) c)
              (C.presheaf.map_comp (hLE le_top).op i)).symm)).symm } }
private lemma sjExt0 {X : Scheme.{u}} {D : Type (u + 1)} [Category.{u + 1} D]
    (s0 : X.Modules ⥤ D) [s0.Full] [s0.Faithful]
    {B C : X.Modules} (g : B ⟶ C)
    (hlift : ∀ φ : sUn X.ringCatSheaf ⟶ C,
      ∃ ψD : s0.obj (sUn X.ringCatSheaf) ⟶ s0.obj B, ψD ≫ s0.map g = s0.map φ) :
    fSj (g.val.app (op ⊤)).hom := fun c => by
  let φ := uHmTp C c
  obtain ⟨ψD, hψD⟩ := hlift φ
  obtain ⟨ψ, rfl⟩ := s0.map_surjective ψD
  have hψg : ψ ≫ g = φ := s0.map_injective ((s0.map_comp ψ g).trans hψD)
  let oneT : X.ringCatSheaf.obj.obj (op ⊤) := 1
  refine ⟨(ψ.val.app (op ⊤)).hom oneT, ?_⟩
  let cT : C.val.obj (op ⊤) := (C.val.map (hLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op).hom c
  have h1 : (g.val.app (op ⊤)).hom ((ψ.val.app (op ⊤)).hom oneT) = oneT • cT :=
    congrArg (fun η : sUn X.ringCatSheaf ⟶ C => (η.val.app (op ⊤)).hom oneT) hψg
  have hid : cT = c := congrArg (fun ψ => (ModuleCat.Hom.hom ψ) c) (C.val.map_id (op ⊤))
  exact h1.trans ((congrArg (oneT • ·) hid).trans (one_smul (X.ringCatSheaf.obj.obj (op ⊤)) c))
private lemma ext0Fr {S : Type u} [CommRing S] [HasDerivedCategory.{u + 1} (Spec (cOf S)).Modules]
    [(tilde.functor (R := cOf S)).Additive]
    (hunit : ∀ (q : ℤ), q ≠ 0 → ∀ α : (dSg (Spec (cOf S)).Modules 0).obj
          (sUn (Spec (cOf S)).ringCatSheaf) ⟶
        ((dSg (Spec (cOf S)).Modules 0).obj (sUn (Spec (cOf S)).ringCatSheaf))⟦q⟧, α = 0)
    {m n : ℕ} {PA : ModuleCat.{u} (cOf S)} {A : (Spec (cOf S)).Modules}
    (eA : tilde PA ≅ A)
    (αL : mOf (cOf S) (ULift.{u} (Fin m) → S) ⟶ mOf (cOf S) (ULift.{u} (Fin n) → S))
    (βL : mOf (cOf S) (ULift.{u} (Fin n) → S) ⟶ PA)
    (δT : (dSg (Spec (cOf S)).Modules 0).obj (tilde PA) ⟶ ((dSg (Spec (cOf S)).Modules 0).obj
        (tilde (mOf (cOf S) (ULift.{u} (Fin m) → S))))⟦(1 : ℤ)⟧)
    (hDT : tMk ((dSg (Spec (cOf S)).Modules 0).map ((tilde.functor (R := cOf S)).map αL))
      ((dSg (Spec (cOf S)).Modules 0).map ((tilde.functor (R := cOf S)).map βL)) δT ∈ distTriang _)
    (γ : (dSg (Spec (cOf S)).Modules 0).obj (sUn (Spec (cOf S)).ringCatSheaf) ⟶
      ((dSg (Spec (cOf S)).Modules 0).obj A)⟦(1 : ℤ)⟧) :
    γ = 0 := by
  let s0 := dSg (Spec (cOf S)).Modules 0
  let γ' := γ ≫ ((s0.mapIso eA).inv)⟦(1 : ℤ)⟧'
  let tr3 := (tMk (s0.map ((tilde.functor (R := cOf S)).map αL))
    (s0.map ((tilde.functor (R := cOf S)).map βL)) δT).rotate.rotate.rotate
  have hD3 : tr3 ∈ distTriang _ := Pretriangulated.rot_of_distTriang _
    (Pretriangulated.rot_of_distTriang _ (Pretriangulated.rot_of_distTriang _ hDT))
  have h1 : γ' ≫ tr3.mor₃ = 0 := by
    let e2 := (shA (dCt (Spec (cOf S)).Modules) (1 : ℤ) (1 : ℤ) (2 : ℤ) (by omega)).symm.app
      (s0.obj (tilde (mOf (cOf S) (ULift.{u} (Fin m) → S))))
    exact (cancel_mono e2.hom).mp
      ((tFreeExt0 hunit m 2 (by omega) _).trans (zero_comp (f := e2.hom)).symm)
  obtain ⟨w, hw⟩ := Pretriangulated.Triangle.coyoneda_exact₃ _ hD3 γ' h1
  have hγ'0 : γ' = 0 := hw.trans
    ((congrArg (· ≫ tr3.mor₂) (tFreeExt0 hunit n 1 (by omega) w)).trans zero_comp)
  exact (cancel_mono (((s0.mapIso eA).inv)⟦(1 : ℤ)⟧')).mp
    (hγ'0.trans (zero_comp (f := ((s0.mapIso eA).inv)⟦(1 : ℤ)⟧')).symm)
lemma pidSurj (hpid_opens : ∀ (R : Type u) [CommRing R] [IsPrincipalIdealRing R]
      (U : (Spec (cOf R)).Opens), ∃ a : R, U = bOp a)
    (hunit_vanish : ∀ (S : Type u) [CommRing S] [IsDomain S] [IsPrincipalIdealRing S]
      [HasDerivedCategory.{u + 1} (Spec (cOf S)).Modules] (q : ℤ), q ≠ 0 →
      ∀ α : (dSg (Spec (cOf S)).Modules 0).obj (sUn (Spec (cOf S)).ringCatSheaf) ⟶
        ((dSg (Spec (cOf S)).Modules 0).obj (sUn (Spec (cOf S)).ringCatSheaf))⟦q⟧, α = 0)
    (hses_tri : ∀ {C : Type (u + 1)} [Category.{u} C] [Abelian C] [HasDerivedCategory.{u + 1} C]
      {S : ShortComplex C}, S.ShortExact →
      ∃ δ : (dSg C 0).obj S.X₃ ⟶ ((dSg C 0).obj S.X₁)⟦(1 : ℤ)⟧,
      tMk ((dSg C 0).map S.f) ((dSg C 0).map S.g) δ ∈ distTriang (dCt C))
    (S : Type u) [CommRing S] [IsDomain S] [IsPrincipalIdealRing S]
    [HasDerivedCategory.{u + 1} (Spec (cOf S)).Modules]
    {A B C : (Spec (cOf S)).Modules} {f : A ⟶ B} {g : B ⟶ C} (hfg : f ≫ g = 0)
    (hS : (sMk f g hfg).ShortExact)
    (hIA : IsIso (@fTG (cOf S) A))
    (hFA : Module.Finite S ((mSS.obj A).presheaf.obj (op ⊤))) :
    fSj (g.val.app (op ⊤)).hom := by
  let SC := cOf S
  let s0 := dSg (Spec SC).Modules 0
  let uS : (Spec SC).Modules := sUn (Spec SC).ringCatSheaf
  have : (tilde.functor (R := SC)).Additive := tAddBOp (hpid_opens S)
  have hfree_vanish (n : ℕ) (q : ℤ) (hq : q ≠ 0) := tFreeExt0 (hunit_vanish S) n q hq
  let PA : ModuleCat.{u} SC := (mSS.obj A).presheaf.obj (op ⊤)
  have : Module.Finite S PA := hFA
  obtain ⟨n, π0, hπ0⟩ := Module.Finite.exists_fin' S PA
  let F₀ : ModuleCat.{u} SC := mOf SC (ULift.{u} (Fin n) → S)
  let πL : (ULift.{u} (Fin n) → S) →ₗ[S] PA :=
    ⟨⟨fun v => π0 (fun i => v ⟨i⟩), fun _ _ => π0.map_add _ _⟩, fun r _ => π0.map_smul r _⟩
  have hπ_surj : fSj πL := fun p => let ⟨v, hv⟩ := hπ0 p; ⟨fun i => v i.down, hv⟩
  let K : Submodule S (ULift.{u} (Fin n) → S) := LinearMap.ker πL
  obtain ⟨m, ⟨bK⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun S (ULift.{u} (Fin n))) K
  let F₁ : ModuleCat.{u} SC := mOf SC (ULift.{u} (Fin m) → S)
  let eK : (ULift.{u} (Fin m) → S) ≃ₗ[S] K :=
    (LinearEquiv.funCongrLeft S S (Equiv.ulift (α := Fin m)).symm).trans
      ((Finsupp.linearEquivFunOnFinite S S (Fin m)).symm.trans bK.repr.symm)
  let αL : F₁ ⟶ F₀ := mHm (X := F₁) (Y := F₀)
    ⟨⟨fun v => (eK v).1, fun a b => congrArg Subtype.val (eK.map_add a b)⟩,
      fun (r : SC) a => congrArg Subtype.val (eK.map_smul r a)⟩
  let βL : F₀ ⟶ PA := mHm (X := F₀) (Y := PA)
    ⟨⟨fun v => πL v, fun a b => πL.map_add a b⟩, fun (r : SC) a => πL.map_smul r a⟩
  have hα_inj : fIn αL.hom := fun u v huv => eK.injective (sEt huv)
  have hαβ : αL ≫ βL = 0 := by
    apply mEx; apply lEx; intro v; exact (eK v).2
  have hex_mod : Function.Exact αL.hom βL.hom := fun v =>
    ⟨fun hv => ⟨eK.symm ⟨v, hv⟩, congrArg Subtype.val (eK.apply_symm_apply ⟨v, hv⟩)⟩,
      fun ⟨u, hu⟩ => hu ▸ (eK u).2⟩
  obtain ⟨δT, hDT⟩ := hses_tri (tMapSes (hpid_opens S) αL βL hα_inj hαβ hex_mod hπ_surj)
  obtain ⟨δS, hDS⟩ := hses_tri hS
  exact sjExt0 (dSg (Spec SC).Modules 0) g fun φ =>
    let ⟨ψD, hψD⟩ := Pretriangulated.Triangle.coyoneda_exact₃ _ hDS (s0.map φ)
      (ext0Fr (hunit_vanish S) (@asIso _ _ _ _ (@fTG SC A) hIA) αL βL δT hDT _)
    ⟨ψD, hψD.symm⟩
end S4h
namespace S4
open AlgebraicGeometry CategoryTheory Limits Pretriangulated TopologicalSpace Opposite
open OMA.S_mo_195102
universe u
private def pfIdU (X : Scheme.{u}) : (sUn X.ringCatSheaf : X.Modules) ≅
      (sPf (𝟙 X)).obj (sUn X.ringCatSheaf) :=
  (Scheme.Modules.pushforwardId X).symm.app (sUn X.ringCatSheaf)
open scoped ZeroObject in
private lemma pid0Fp (R : Type u) [CommRing R] [IsNoetherianRing R] :
    (0 : (Spec (cOf R)).Modules).IsFinitePresentation := by
  let RC := cOf R
  let Z : (Spec RC).Modules := 0
  have hZ0 : IsZero Z := Limits.isZero_zero _
  have h0id : 𝟙 Z = 0 := hZ0.eq_of_src _ _
  have hsub : ∀ U, Subsingleton (Z.val.obj U) := fun U => ⟨fun x y =>
    (congrArg (fun ψ : Z ⟶ Z => (ψ.val.app U).hom x) h0id).trans
      (congrArg (fun ψ : Z ⟶ Z => (ψ.val.app U).hom y) h0id).symm⟩
  let P : ModuleCat.{u} RC := (mSS.obj Z).presheaf.obj (op ⊤)
  have h0P : Subsingleton P := hsub (op ⊤)
  have hTZ : IsZero (tilde P) := (Limits.IsZero.iff_id_eq_zero (tilde P)).mpr
    (sEx (pEx (funext fun _ => mEx (lEx fun s => sEt (funext fun x =>
        LocalizedModule.induction_on (fun m t => by
          rw [h0P.elim m 0]; exact LocalizedModule.zero_mk t) (s.1 x))))))
  have hI : IsIso (@fTG RC Z) := ⟨⟨0, hTZ.eq_of_src _ _, hZ0.eq_of_src _ _⟩⟩
  exact S2c.pidFpOfFin Z hI (Module.Finite.of_fg_top ⟨∅, eq_top_iff.mpr fun x _ =>
      h0P.elim x 0 ▸ Submodule.zero_mem _⟩)
open scoped ZeroObject in
private lemma pidSbFp {R : Type u} [CommRing R] [IsNoetherianRing R] (N : (Spec (cOf R)).Modules)
    (hsub : ∀ U : (Spec (cOf R)).Opens, Subsingleton (N.val.obj (op U))) :
    N.IsFinitePresentation := by
  have hZ : IsZero N := (Limits.IsZero.iff_id_eq_zero N).mpr (by
    apply sEx; apply pEx; funext U; apply mEx; apply lEx; intro x; exact (hsub U.unop).elim _ _)
  exact (iFP (Spec (cOf R)).ringCatSheaf).prop_of_iso
    (hZ.isoZero : N ≅ (0 : (Spec (cOf R)).Modules)).symm (pid0Fp R)
private lemma spec_tilde_fp {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} (cOf R)) (hM : Module.Finite R M) :
    (tilde M).IsFinitePresentation :=
  have : Module.Finite R M := hM
  S2c.pidFpOfFin (tilde M) ((isQuasicoherent_iff_isIso_fromTildeΓ (tilde M)).mp inferInstance)
    (Module.Finite.equiv (tilde.isoTop M).toLinearEquiv)
private lemma pidUFp (R : Type u) [CommRing R] [IsNoetherianRing R] :
    (sUn (Spec (cOf R)).ringCatSheaf).IsFinitePresentation :=
  (iFP (Spec (cOf R)).ringCatSheaf).prop_of_iso (S2b.tildeSelfIso R).symm
    (spec_tilde_fp (mOf (cOf R) R) inferInstance)
private lemma resUFp {X : Scheme.{u}} {R : Type u} [CommRing R] [IsNoetherianRing R]
    (j : Spec (cOf R) ⟶ X) [IsOpenImmersion j] :
    ((sRf j).obj (sUn X.ringCatSheaf)).IsFinitePresentation :=
  (iFP (Spec (cOf R)).ringCatSheaf).prop_of_iso (Scheme.Modules.restrictUnitIso j).symm (pidUFp R)
private lemma resFpI {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    {U : X.Opens} (hj : j.opensRange = U) {M N : X.Modules}
    (eU : (sRf U.ι).obj M ≅ (sRf U.ι).obj N)
    [((sRf j).obj N).IsFinitePresentation] :
    ((sRf j).obj M).IsFinitePresentation := by
  have hrng : Set.range j.base = Set.range U.ι.base :=
    congrArg (fun V : X.Opens => (V : Set X)) (hj.trans U.opensRange_ι.symm)
  let eo : Y ≅ U.toScheme := iRE j U.ι hrng
  have hfac : eo.hom ≫ U.ι = j := iRH j U.ι hrng
  let rE := sRf eo.hom
  let cIso : rE.obj ((sRf U.ι).obj M) ≅ (sRf j).obj M :=
    ((Scheme.Modules.restrictFunctorComp eo.hom U.ι).symm ≪≫
      Scheme.Modules.restrictFunctorCongr hfac).app M
  let dIso : (sRf j).obj N ≅ rE.obj ((sRf U.ι).obj N) :=
    ((Scheme.Modules.restrictFunctorCongr hfac).symm ≪≫
      Scheme.Modules.restrictFunctorComp eo.hom U.ι).app N
  exact (iFP Y.ringCatSheaf).prop_of_iso (dIso ≪≫ rE.mapIso eU.symm ≪≫ cIso) inferInstance
private lemma pm_naturality {C : Type u} [Category.{u} C] {R : Cᵒᵖ ⥤ RingCat.{u}}
    (M N : PresheafOfModules.{u} R) (app : ∀ W, M.obj W ⟶ N.obj W)
    (h : ∀ {U V : Cᵒᵖ} (i : U ⟶ V) (x : M.obj U),
      (N.map i).hom ((app U).hom x) = (app V).hom ((M.map i).hom x))
    {U V : Cᵒᵖ} (i : U ⟶ V) :
    M.map i ≫ (rSc (R.map i).hom).map (app V) = app U ≫ N.map i :=
  mEx (lEx fun x => (h i x).symm)
private def sm_iso_of_app {C : Type u} [Category.{u} C]
    {J : GrothendieckTopology C} {S : Sheaf J RingCat.{u}}
    (M N : SheafOfModules.{u} S) (e : ∀ W, M.val.obj W ≅ N.val.obj W)
    (h : ∀ {U V : Cᵒᵖ} (i : U ⟶ V) (x : M.val.obj U),
      (N.val.map i).hom ((e U).hom.hom x) = (e V).hom.hom ((M.val.map i).hom x)) : M ≅ N :=
  { hom := { val := { app := fun W => (e W).hom, naturality := pm_naturality _ _ _ h } }
    inv := { val :=
      { app := fun W => (e W).inv
        naturality := fun {U V} i => by
          rw [← cancel_epi (e U).hom, ← cAs, ← cAs, (e U).hom_inv_id,
            idC, ← pm_naturality M.val N.val (fun W => (e W).hom) h i,
            cAs, ← Functor.map_comp, (e V).hom_inv_id, CategoryTheory.Functor.map_id,
            cId] } }
    hom_inv_id := sEx (pEx (funext fun W => (e W).hom_inv_id))
    inv_hom_id := sEx (pEx (funext fun W => (e W).inv_hom_id)) }
private lemma resPfSmul {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (N : Y.Modules)
    (W : Y.Opens) (r : Y.ringCatSheaf.obj.obj (op W)) (s : N.val.obj (op W)) :
    let s' : N.val.obj (op (j ⁻¹ᵁ (j ''ᵁ W))) :=
      (N.val.map (hLE (j.preimage_image_eq W).le).op).hom s
    let r' : Y.ringCatSheaf.obj.obj (op (j ⁻¹ᵁ (j ''ᵁ W))) :=
      (j.app (j ''ᵁ W)).hom ((j.appIso W).inv.hom r)
    ((N.val.map (hLE (j.preimage_image_eq W).le).op).hom (r • s) :
      N.val.obj (op (j ⁻¹ᵁ (j ''ᵁ W)))) = r' • s' := by
  have h1 : (Y.presheaf.map (hLE (j.preimage_image_eq W).ge).op).hom
      ((j.app (j ''ᵁ W)).hom ((j.appIso W).inv.hom r)) = r :=
    congrArg (fun ψ => (CommRingCat.Hom.hom ψ) r)
      ((congrArg ((j.appIso W).inv ≫ ·) (j.appIso_hom' W).symm).trans (j.appIso W).inv_hom_id)
  have h2 : (Y.presheaf.map (hLE (j.preimage_image_eq W).le).op).hom r =
      (j.app (j ''ᵁ W)).hom ((j.appIso W).inv.hom r) :=
    (congrArg (Y.presheaf.map (hLE (j.preimage_image_eq W).le).op).hom h1).symm.trans
      ((congrArg (fun ψ => (CommRingCat.Hom.hom ψ) _) (Y.presheaf.map_comp _ _)).symm.trans
        (congrArg (fun ψ => (CommRingCat.Hom.hom ψ) _) (Y.presheaf.map_id _)))
  exact (N.val.map_smul (hLE (j.preimage_image_eq W).le).op r s).trans
    (congrArg (fun z : Y.ringCatSheaf.obj.obj (op (j ⁻¹ᵁ (j ''ᵁ W))) =>
      z • ((N.val.map (hLE (j.preimage_image_eq W).le).op).hom s :
        N.val.obj (op (j ⁻¹ᵁ (j ''ᵁ W))))) h2)
private def resPfApp {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (N : Y.Modules) (W : Y.Opensᵒᵖ) :
    N.val.obj W ≃ₗ[Y.ringCatSheaf.obj.obj W] ((sRf j).obj ((sPf j).obj N)).val.obj W :=
  { toFun := fun s => (N.val.map (hLE (j.preimage_image_eq W.unop).le).op).hom s
    invFun := fun s => (N.val.map (hLE (j.preimage_image_eq W.unop).ge).op).hom s
    left_inv := fun s =>
      (congrArg (fun ψ => (ModuleCat.Hom.hom ψ) s) (N.val.map_comp _ _)).symm.trans
        (congrArg (fun ψ => (ModuleCat.Hom.hom ψ) s) (N.val.map_id W))
    right_inv := fun (s : N.val.obj (op (j ⁻¹ᵁ (j ''ᵁ W.unop)))) =>
      (congrArg (fun ψ => (ModuleCat.Hom.hom ψ) s)
        (N.val.map_comp (hLE (j.preimage_image_eq W.unop).ge).op
          (hLE (j.preimage_image_eq W.unop).le).op)).symm.trans
        (congrArg (fun ψ => (ModuleCat.Hom.hom ψ) s) (N.val.map_id _))
    map_add' := fun a b => map_add _ a b
    map_smul' := fun r s => resPfSmul j N W.unop r s }
private lemma resPfComm {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (N : Y.Modules)
    {U V : Y.Opensᵒᵖ} (i : U ⟶ V) (s : N.val.obj U) :
    (N.val.map (hLE (fun _ ⟨z, hz, h⟩ => ⟨z, leOfHom i.unop hz, h⟩ :
        j ⁻¹ᵁ (j ''ᵁ V.unop) ≤ j ⁻¹ᵁ (j ''ᵁ U.unop))).op).hom
      ((N.val.map (hLE (j.preimage_image_eq U.unop).le).op).hom s) =
    (N.val.map (hLE (j.preimage_image_eq V.unop).le).op).hom ((N.val.map i).hom s) :=
  (congrArg (fun ψ => (ModuleCat.Hom.hom ψ) s) (N.val.map_comp _ _)).symm.trans
    (congrArg (fun ψ => (ModuleCat.Hom.hom ψ) s)
      (N.val.map_comp i (hLE (j.preimage_image_eq V.unop).le).op))
private def resPfIso {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (N : Y.Modules) :
    N ≅ (sRf j).obj ((sPf j).obj N) :=
  sm_iso_of_app N _ (fun W => (resPfApp j N W).toModuleIso) (fun i s => resPfComm j N i s)
private lemma pid5 (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {A₁ A₂ M A₃ A₄ : (Spec (cOf R)).Modules}
    (f₁ : A₁ ⟶ A₂) (f₂ : A₂ ⟶ M) (f₃ : M ⟶ A₃) (f₄ : A₃ ⟶ A₄)
    (h12 : f₁ ≫ f₂ = 0) (h23 : f₂ ≫ f₃ = 0) (h34 : f₃ ≫ f₄ = 0)
    (hex1 : (sMk f₁ f₂ h12).Exact)
    (hex2 : (sMk f₂ f₃ h23).Exact)
    (hex3 : (sMk f₃ f₄ h34).Exact)
    [A₁.IsFinitePresentation] [A₂.IsFinitePresentation]
    [A₃.IsFinitePresentation] [A₄.IsFinitePresentation] :
    M.IsFinitePresentation := by
  have hunit_spec : ∀ (S : Type u) [CommRing S] [IsDomain S] [IsPrincipalIdealRing S]
      [HasDerivedCategory.{u + 1} (Spec (cOf S)).Modules] (q : ℤ), q ≠ 0 →
      ∀ α : (dSg (Spec (cOf S)).Modules 0).obj (sUn (Spec (cOf S)).ringCatSheaf) ⟶
        ((dSg (Spec (cOf S)).Modules 0).obj (sUn (Spec (cOf S)).ringCatSheaf))⟦q⟧, α = 0 :=
    fun S _ _ _ _ q hq α => by
      let X := Spec (cOf S)
      let e := ((dSg X.Modules 0).mapIso (pfIdU X)).hom⟦q⟧'
      exact (cancel_mono e).mp ((S1.dHomUnitPfPid
          (R := cOf S) (𝟙 X) hq (α ≫ e)).trans (zero_comp (f := e)).symm)
  have hsurj : ∀ (S : Type u) [CommRing S] [IsDomain S] [IsPrincipalIdealRing S]
      {A B C : (Spec (cOf S)).Modules} {f : A ⟶ B} {g : B ⟶ C} (hfg : f ≫ g = 0),
      (sMk f g hfg).ShortExact → [A.IsFinitePresentation] →
      fSj (g.val.app (op ⊤)).hom :=
    fun S _ _ _ {A B C} {f g} hfg hS _ => by
      let := HasDerivedCategory.standard (Spec (cOf S)).Modules
      obtain ⟨hIA, hFA⟩ := S2c.finOfFp A
      exact S4h.pidSurj (fun T _ _ U => S1.pidBO (R := cOf T) U)
        hunit_spec (fun hE => S1.singleSesDT hE)
        S hfg hS hIA hFA
  exact S2c.propOf5 (iFP (Spec (cOf R)).ringCatSheaf)
    (fun g hX hY => by
      have := hX; have := hY
      exact S2c.pidKer (fun φ _ U => S1.injAppM φ U) (fun U => S1.pidBO (R := cOf R) U) g)
    (fun g hX hY => by
      have := hX; have := hY; exact S2c.pidCok g)
    (fun hfg hS hA hD => by
      have := hA; have := hD
      exact S2c.pidExt (fun hfg' hE _ U b hb => S1.kerAppEx (S := sMk _ _ hfg') hE U b hb)
        (fun f' g' hi hfg' hk hl => S4h.sesOfLoc f' g' hi hfg' hk
      fun U x hx c => let ⟨W, hW, hxW, b, hb⟩ := hl U x hx c; ⟨W, hW, hxW, b, hb⟩)
        (fun g' _ U c x hx => S1.locSurjEpi g' U c x hx)
        (fun f' _ U => S1.injAppM f' U)
        hsurj (fun S _ M T _ _ _ _ => S2a.pidOfLoc M T) R
        (fun U => S1.pidBO (R := cOf R) U) hfg hS)
    f₁ f₂ f₃ f₄ h12 h23 h34 hex1 hex2 hex3
    inferInstance inferInstance inferInstance inferInstance
open scoped ZeroObject in
private lemma p1_zero_fp (k : Type u) [Field k] :
    (0 : (pLn k).Modules).IsFinitePresentation := by
  have : ((sRf (S2b.j0 k)).obj 0).IsFinitePresentation := (iFP
      (Spec (cOf (S2a.ChR k 0))).ringCatSheaf).prop_of_iso
      ((sRf (S2b.j0 k)).mapZeroObject).symm
      (pid0Fp (S2a.ChR k 0))
  have : ((sRf (S2b.j1 k)).obj 0).IsFinitePresentation := (iFP
      (Spec (cOf (S2a.ChR k 1))).ringCatSheaf).prop_of_iso
      ((sRf (S2b.j1 k)).mapZeroObject).symm
      (pid0Fp (S2a.ChR k 1))
  exact S2c.fpTwoCov (S2a.sOp_top k) (S2b.j0 k) (S2b.j0R k) (S2b.j1 k) (S2b.j1R k) 0
private lemma p1DbTri (k : Type u) [Field k] [HasDerivedCategory.{u + 1} (pLn k).Modules] :
    (isBoundedCoherent k).IsTriangulated := by
  have hcl : (iFP (pLn k).ringCatSheaf).IsClosedUnderIsomorphisms := inferInstance
  refine @S2c.triOf5 (pLn k).Modules _ _ _ (iFP (pLn k).ringCatSheaf) hcl (p1_zero_fp k)
    fun {A₁ A₂ M A₃ A₄} f₁ f₂ f₃ f₄ h12 h23 h34 hex1 hex2 hex3 hA₁ hA₂ hA₃ hA₄ => ?_
  have hchart : ∀ (i : Fin 2) (j : Spec (cOf (S2a.ChR k i)) ⟶ pLn k) [IsOpenImmersion j],
      ((sRf j).obj M).IsFinitePresentation :=
    fun i j hj => by
      have := @S2c.fpRes _ _ j hj A₁ hA₁
      have := @S2c.fpRes _ _ j hj A₂ hA₂
      have := @S2c.fpRes _ _ j hj A₃ hA₃
      have := @S2c.fpRes _ _ j hj A₄ hA₄
      have hrex := fun {A B C : (pLn k).Modules} {f : A ⟶ B} {g : B ⟶ C}
          (hfg : f ≫ g = 0) (he : (sMk f g hfg).Exact) =>
        S4h.resEx (fun hfg' hE _ U b hb => S1.kerAppEx (S := sMk _ _ hfg') hE U b hb)
          (fun g' _ U c x hx => S1.locSurjEpi g' U c x hx)
          j hfg he
      exact pid5 (S2a.ChR k i) _ _ _ _ _ _ _ (hrex h12 hex1) (hrex h23 hex2) (hrex h34 hex3)
  have := hchart 0 (S2b.j0 k)
  have := hchart 1 (S2b.j1 k)
  exact S2c.fpTwoCov (S2a.sOp_top k) (S2b.j0 k) (S2b.j0R k) (S2b.j1 k) (S2b.j1R k) M
private lemma p1OFp (k : Type u) [Field k] (d : ℤ) : (S2b.OSh k (S2a.iOp_eq k)
      (S2a.cVarMul k) d).IsFinitePresentation := by
  have h01 := S2a.iOp_eq k
  have hmul := S2a.cVarMul k
  have := resUFp (S2b.j0 k)
  have := resUFp (S2b.j1 k)
  have : ((sRf (S2b.j0 k)).obj (S2b.OSh k h01 hmul d)).IsFinitePresentation :=
    resFpI (S2b.j0 k) (S2b.j0R k) ((S2b.twRes0 (sOp k 0) (sOp k 1)
        (S2a.iOp k) h01 (S2b.u01 k h01 hmul) d).app
        (S2b.O0 k))
  have : ((sRf (S2b.j1 k)).obj (S2b.OSh k h01 hmul d)).IsFinitePresentation :=
    resFpI (S2b.j1 k) (S2b.j1R k) ((S2b.twRes1 (sOp k 0) (sOp k 1)
        (S2a.iOp k) h01 (S2b.u01 k h01 hmul) d).app
        (S2b.O0 k))
  exact S2c.fpTwoCov (S2a.sOp_top k) (S2b.j0 k) (S2b.j0R k) (S2b.j1 k) (S2b.j1R k) _
private lemma kMod_finite {k R : Type u} [CommRing k] [CommRing R] (ev : R →+* k)
    (hsurj : fSj ev) :
    @Module.Finite R k _ _ (Module.compHom k ev) := by
  let _ : Module R k := Module.compHom k ev
  exact Module.Finite.of_surjective
    ({ toFun := ev, map_add' := ev.map_add, map_smul' := ev.map_mul } : R →ₗ[R] k) hsurj
private lemma p1OpFp (k : Type u) [Field k] :
    (S2b.OpS k (S2a.pEC k 1)).IsFinitePresentation := by
  let e1 := S2a.pEC k 1
  let Op := S2b.OpS k e1
  have hpid1 : ∀ U : (Spec (cOf (S2a.ChR k 1))).Opens, ∃ a : S2a.ChR k 1, U = bOp a :=
    fun U => S1.pidBO U
  have : ((sRf (S2b.j0 k)).obj Op).IsFinitePresentation := pidSbFp _ fun W => S2b.opSub0 k e1
        (S2a.pEqX k 1) (S2a.iOp_eq k)
        (S2a.cVarMul k) hpid1
        (fun _ ⟨y, _, hy⟩ => hy ▸ (S2b.j0R k) ▸ ⟨y, rfl⟩)
  let M := S2b.kMod1 k e1
  have hMfin : Module.Finite (S2a.ChR k 1) M := kMod_finite (S2b.eval0 k e1) fun c => ⟨e1 (pC c),
      (congrArg (Polynomial.evalRingHom 0) (e1.symm_apply_apply _)).trans (Polynomial.eval_C)⟩
  have : ((sRf (S2b.j1 k)).obj Op).IsFinitePresentation := (iFP
      (Spec (cOf (S2a.ChR k 1))).ringCatSheaf).prop_of_iso
      (resPfIso (S2b.j1 k) (tilde M)) (spec_tilde_fp M hMfin)
  exact S2c.fpTwoCov (S2a.sOp_top k) (S2b.j0 k) (S2b.j0R k) (S2b.j1 k) (S2b.j1R k) Op
private lemma mkTriplePhi {k : Type u} [Field k] {T T' : Type (u + 1)}
    [Category.{u + 1} T] [Category.{u + 1} T'] [Preadditive T] [Linear k T]
    [Preadditive T'] [Linear k T'] {a b c : T} (F G : T ⥤ T')
    [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
    (ψ : F.obj c ⟶ G.obj c) (hend : ∀ g : c ⟶ c, ∃ s : k, g = s • 𝟙 c)
    (hca : ∀ g : c ⟶ a, g = 0) (hcb : ∀ g : c ⟶ b, g = 0)
    (hFa : ∀ g : a ⟶ c, F.map g ≫ ψ = 0) (hFb : ∀ g : b ⟶ c, F.map g ≫ ψ = 0) :
    let j := (tripleObjects a b c).ι
    ∃ phi : j ⋙ F ⟶ j ⋙ G, phi.app ⟨c, Or.inr (Or.inr rfl)⟩ = ψ := by
  classical
  intro j; refine ⟨{
    app := fun W => if h : W.obj = c then F.map (eqToHom h) ≫ ψ ≫ G.map (eqToHom h.symm) else 0
    naturality := fun {W₁ W₂} f => by
      dsimp only [Functor.comp_obj, Functor.comp_map, ObjectProperty.ι_obj, ObjectProperty.ι_map]
      by_cases h₁ : W₁.obj = c <;> by_cases h₂ : W₂.obj = c
      · rw [dif_pos h₁, dif_pos h₂]
        obtain ⟨s, hs⟩ := hend (eqToHom h₁.symm ≫ f.hom ≫ eqToHom h₂)
        have hf : j.map f = eqToHom h₁ ≫ (s • 𝟙 c) ≫ eqToHom h₂.symm := by
          change f.hom = _; rw [← hs]; simp
        rw [hf, F.map_comp, F.map_comp, G.map_comp, G.map_comp, Functor.map_smul,
          Functor.map_smul, F.map_id, G.map_id]
        simp only [Linear.smul_comp, Linear.comp_smul, idC, cAs]
        congr 1
        rw [← cAs (F.map (eqToHom _)) (F.map (eqToHom h₂)), ← F.map_comp, eqToHom_trans,
          eqToHom_refl, F.map_id, idC, ← G.map_comp, eqToHom_trans, ← G.map_comp,
          eqToHom_trans]
      · rw [dif_pos h₁, dif_neg h₂, comp_zero]
        have hf0 : j.map f = 0 := W₂.property.elim
          (fun h => by
            have := congrArg (fun t => eqToHom h₁ ≫ t ≫ eqToHom h.symm)
              (hca (eqToHom h₁.symm ≫ f.hom ≫ eqToHom h))
            change f.hom = 0; simpa using this)
          (fun h' => h'.elim
            (fun h => by
              have := congrArg (fun t => eqToHom h₁ ≫ t ≫ eqToHom h.symm)
                (hcb (eqToHom h₁.symm ≫ f.hom ≫ eqToHom h))
              change f.hom = 0; simpa using this)
            (fun h => absurd h h₂))
        rw [hf0, G.map_zero, comp_zero]
      · rw [dif_neg h₁, dif_pos h₂, zero_comp]
        have h1 : F.map (j.map f) ≫ F.map (eqToHom h₂) ≫ ψ = 0 := W₁.property.elim
          (fun h => by
            have h0 := congrArg (F.map (eqToHom h) ≫ ·) (hFa (eqToHom h.symm ≫ f.hom ≫ eqToHom h₂))
            rw [comp_zero, F.map_comp, F.map_comp, ← cAs (F.map (eqToHom h)),
              ← cAs (F.map (eqToHom h)), ← F.map_comp, eqToHom_trans, eqToHom_refl,
              F.map_id, idC, cAs] at h0
            exact h0)
          (fun h' => h'.elim
            (fun h => by
              have h0 := congrArg (F.map (eqToHom h) ≫ ·)
                (hFb (eqToHom h.symm ≫ f.hom ≫ eqToHom h₂))
              rw [comp_zero, F.map_comp, F.map_comp, ← cAs (F.map (eqToHom h)),
                ← cAs (F.map (eqToHom h)), ← F.map_comp, eqToHom_trans, eqToHom_refl,
                F.map_id, idC, cAs] at h0
              exact h0)
            (fun h => absurd h h₁))
        rw [← cAs (F.map (eqToHom h₂)), ← cAs (F.map (j.map f)), h1,
          zero_comp]
      · rw [dif_neg h₁, dif_neg h₂, comp_zero, zero_comp] },
    (dif_pos rfl).trans (by
      change F.map (𝟙 c) ≫ ψ ≫ G.map (𝟙 c) = ψ
      rw [F.map_id, G.map_id, idC, cId])⟩
private lemma p1_counterexample_field (k : Type u) [Field k]
    (hmain : type_of% @OMA.S_mo_195102.main.{u}) : False := by
  let _ : ∀ M N : (pLn k).Modules, Module k (M ⟶ N) := S2a.p1HM k
  let _ : Linear k (pLn k).Modules := S2a.p1Linear k
  have hlin : IsCanonicalLinear k := fun _ _ _ _ => rfl
  let _ : HasDerivedCategory.{u + 1} (pLn k).Modules := HasDerivedCategory.standard (pLn k).Modules
  let _ : HasDerivedCategory.{u + 1} (ModuleCat.{u} k) :=
    HasDerivedCategory.standard (ModuleCat.{u} k)
  have : (isBoundedCoherent k).IsTriangulated := p1DbTri k
  have hcov := S2a.sOp_top k
  have h01 := S2a.iOp_eq k
  have hmul := S2a.cVarMul k
  let e1 := S2a.pEC k 1
  have heX := S2a.pEqX k 1
  have heC := S2a.polyEquivChart_C k 1
  have hvar1 : S2a.cVar k 1 ≠ 0 := fun h =>
    Polynomial.X_ne_zero (e1.injective (heX.trans (h.trans e1.map_zero.symm)))
  have hpid1 : ∀ U : (Spec (cOf (S2a.ChR k 1))).Opens, ∃ a : S2a.ChR k 1, U = bOp a :=
    fun U => S1.pidBO U
  let s0 := dSg (pLn k).Modules 0
  let P := isBoundedCoherent k
  have hfp_cl : (iFP (pLn k).ringCatSheaf).IsClosedUnderIsomorphisms := inferInstance
  have : P.IsClosedUnderIsomorphisms := ⟨fun {X Y} e ⟨⟨a, b, ha, hb⟩, hH⟩ => ⟨⟨a, b,
      (DerivedCategory.isGE_iff Y a).mpr fun i hi =>
        IsZero.of_iso (by have := ha; exact DerivedCategory.isZero_of_isGE X a i hi)
          ((dHm (pLn k).Modules i).mapIso e.symm),
      (DerivedCategory.isLE_iff Y b).mpr fun i hi =>
        IsZero.of_iso (by have := hb; exact DerivedCategory.isZero_of_isLE X b i hi)
          ((dHm (pLn k).Modules i).mapIso e.symm)⟩,
     fun n => (iFP (pLn k).ringCatSheaf).prop_of_iso ((dHm (pLn k).Modules n).mapIso e) (hH n)⟩⟩
  have hmem0 : ∀ M : (pLn k).Modules, M.IsFinitePresentation → P (s0.obj M) :=
    fun M hM => @S2c.memBd0 (pLn k).Modules _ _ _ (iFP (pLn k).ringCatSheaf) hfp_cl
      (p1_zero_fp k) M hM
  have hO0 : P (s0.obj (S2b.O0 k)) := by
    have := resUFp (S2b.j0 k); have := resUFp (S2b.j1 k)
    exact hmem0 _ (S2c.fpTwoCov hcov (S2b.j0 k) (S2b.j0R k) (S2b.j1 k) (S2b.j1R k) _)
  let OSh := S2b.OSh k h01 hmul
  let Op := S2b.OpS k e1
  have hO1 : P (s0.obj (OSh 1)) := hmem0 _ (p1OFp k 1)
  have hO2 : P (s0.obj (OSh 2)) := hmem0 _ (p1OFp k 2)
  have hOp : P (s0.obj Op) := hmem0 _ (p1OpFp k)
  let O0d : P.FullSubcategory := ⟨s0.obj (S2b.O0 k), hO0⟩
  let O1d : P.FullSubcategory := ⟨s0.obj (OSh 1), hO1⟩
  let O2d : P.FullSubcategory := ⟨s0.obj (OSh 2), hO2⟩
  let coneX0 : P.FullSubcategory := ⟨s0.obj Op, hOp⟩
  let x0 := S2b.x0Hom k h01 hmul
  have hx0 : IsSerreTwistOneX0 k (OSh 1) x0 := S2b.x0IsTw1 k h01 hmul
  obtain ⟨hfg_x0, hS_x0⟩ := S2b.x0_ses k e1 heX heC hcov h01 hmul inferInstance hvar1 hpid1
    (fun f' g' hi hfg' hk hl => S4h.sesOfLoc f' g' hi hfg' hk
      fun U x hx c => let ⟨W, hW, hxW, b, hb⟩ := hl U x hx c; ⟨W, hW, hxW, b, hb⟩)
  obtain ⟨δ0, hDT0⟩ := S1.singleSesDT hS_x0
  let q : O1d ⟶ coneX0 := oHM (s0.map (S2b.x0Ck k e1 h01 hmul))
  let delta : coneX0 ⟶ O0d⟦(1 : ℤ)⟧ := oHM (δ0 ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app O0d)
  have hDT : tMk (oHM (s0.map x0)) q delta ∈
      distTriang P.FullSubcategory := by
    show P.ι.mapTriangle.obj _ ∈ distTriang _
    have hm3 : (δ0 ≫ (P.ι.commShiftIso (1 : ℤ)).inv.app O0d) ≫
        (P.ι.commShiftIso (1 : ℤ)).hom.app O0d = δ0 :=
      (cAs _ _ _).trans ((congrArg (δ0 ≫ ·)
        ((P.ι.commShiftIso (1 : ℤ)).inv_hom_id_app O0d)).trans (cId δ0))
    exact (congrArg (fun m => tMk (s0.map x0)
      (s0.map (S2b.x0Ck k e1 h01 hmul)) m ∈ distTriang _) hm3).mpr hDT0
  have hO_sub1 : ∀ (d m : ℤ) (f : s0.obj (OSh d) ⟶ (s0.obj (OSh (d - 1)))⟦m⟧), f = 0 := by
    refine S2b.dHomOSub1 k hcov h01 hmul (fun m α => ?_)
    obtain ⟨hfg_mv, hS_mv, hbij_mv⟩ := S2b.mvSesBij k hcov h01 hmul (S2a.laurentMvBij k)
      (fun f' g' hi hfg' hk hl => S4h.sesOfLoc f' g' hi hfg' hk
      fun U x hx c => let ⟨W, hW, hxW, b, hb⟩ := hl U x hx c; ⟨W, hW, hxW, b, hb⟩)
    refine S2b.dHomUnitSes (fun M N n hn f => S1.dHomNeg M N hn f)
      (fun g hs φ => S1.liftUnitTop g hs φ)
      (fun hfg' hE => S1.singleSesDT hE)
      (fun hT n β hβ => S1.dHomLiftDT hT _ (n - 1) n (by omega) hβ)
      hfg_mv hS_mv hbij_mv (fun n hn β => ?_)
      (fun n hn β => S1.dHomUnitPfPid (S2b.j01 k) hn β) m α
    let p0 : s0.obj (S2b.mvB0 k ⊞ S2b.mvB1 k) ⟶ s0.obj (S2b.mvB0 k) := s0.map biprod.fst
    let p1 : s0.obj (S2b.mvB0 k ⊞ S2b.mvB1 k) ⟶ s0.obj (S2b.mvB1 k) := s0.map biprod.snd
    let i0 : s0.obj (S2b.mvB0 k) ⟶ s0.obj (S2b.mvB0 k ⊞ S2b.mvB1 k) := s0.map biprod.inl
    let i1 : s0.obj (S2b.mvB1 k) ⟶ s0.obj (S2b.mvB0 k ⊞ S2b.mvB1 k) := s0.map biprod.inr
    have hid : (p0 ≫ i0)⟦n⟧' + (p1 ≫ i1)⟦n⟧' = 𝟙 _ := by
      rw [← Functor.map_add, ← s0.map_comp, ← s0.map_comp, ← s0.map_add, biprod.total,
        s0.map_id, CategoryTheory.Functor.map_id]
    have hβ0 : β ≫ p0⟦n⟧' = 0 := S1.dHomUnitPfPid (S2b.j0 k) hn _
    have hβ1 : β ≫ p1⟦n⟧' = 0 := S1.dHomUnitPfPid (S2b.j1 k) hn _
    calc β = β ≫ ((p0 ≫ i0)⟦n⟧' + (p1 ≫ i1)⟦n⟧') := by rw [hid, cId]
      _ = (β ≫ p0⟦n⟧') ≫ i0⟦n⟧' + (β ≫ p1⟦n⟧') ≫ i1⟦n⟧' := by
          simp only [Preadditive.comp_add, Functor.map_comp, cAs]
      _ = 0 := by rw [hβ0, hβ1, zero_comp, zero_comp, add_zero]
  have hO2_O0 : ∀ f : s0.obj (OSh 2) ⟶ s0.obj (S2b.O0 k), f = 0 := S2b.dHomO2O0 k h01 hmul
      (S2b.x0_mono k hcov h01 hmul inferInstance hvar1 hpid1)
      (fun f => hO_sub1 2 0 f)
  have hOp_flasque : S1.Flq Op := S1.flqPf (S2b.j1 k)
      (fun {U V} hVU => S2b.kMod1Flq k e1 hpid1 U V hVU)
  have hO_Op := S2b.dHomOOp k e1 heX heC hcov h01 hmul hpid1
    (fun m hm α => S1.dHomUnitFlq hOp_flasque hm α)
  let S : cCh (pLn k).Modules ℤ → Prop := fun K => K.IsKInjective ∧ P (DerivedCategory.Q.obj K)
  have hS0 : S (S3.zCpx (pLn k).Modules) := by
    have hZ : IsZero (S3.zCpx (pLn k).Modules) :=
      (Limits.IsZero.iff_id_eq_zero _).mpr (HomologicalComplex.Hom.ext
        (funext fun n => (S3.isZzCpx _ n).eq_of_src _ _))
    exact ⟨S4h.kInj0 _ hZ, P.prop_of_isZero (DerivedCategory.Q.map_isZero hZ)⟩
  have hSshift : ∀ K, S K → ∀ n : ℤ, S (K⟦n⟧) := fun K ⟨hKI, hPK⟩ n => by
    have := hKI
    exact ⟨inferInstance, P.prop_of_iso ((DerivedCategory.Q.commShiftIso n).symm.app K)
      (P.le_shift n _ hPK)⟩
  have hScone : ∀ {X Y : cCh (pLn k).Modules ℤ} (φ : X ⟶ Y),
      S X → S Y → S (mCn φ) := fun φ ⟨hXI, hPX⟩ ⟨hYI, hPY⟩ => by
    have := hXI; have := hYI
    obtain ⟨W, hPW, ⟨eW⟩⟩ := P.ext_of_isTriangulatedClosed₃' _
      (DerivedCategory.mappingCone_triangle_distinguished φ) hPX hPY
    exact ⟨S4h.kInjCone φ, P.prop_of_iso eW.symm hPW⟩
  have hSess : ∀ Z : dCt (pLn k).Modules, P Z →
      ∃ K, S K ∧ Nonempty (DerivedCategory.Q.obj K ≅ Z) := fun Z hPZ => by
    have ⟨⟨a, _, hGE, _⟩, _⟩ := hPZ
    have := hGE
    obtain ⟨K, hb, hinj, ⟨eK⟩⟩ := S3.exInjRes Z a
    exact ⟨K, ⟨S3.kInjOfInj K hb hinj, P.prop_of_iso eK.symm hPZ⟩, ⟨eK⟩⟩
  let E := S3.subDGE k P S hS0 hSshift hScone (fun _ h => h.1) (fun _ h => h.2) hSess
  let E' := S3.modDGE k
  obtain ⟨I₂, _, _, ⟨eI₂⟩⟩ := S3.exInjRes (s0.obj (OSh 2)) 0
  obtain ⟨I₃, _, _, ⟨eI₃⟩⟩ := S3.exInjRes (s0.obj (OSh 3)) 0
  let Phi₂ := S3.repDGF k S I₂
  let Phi₃ := S3.repDGF k S I₃
  let F := S3.indF E E' Phi₂
  let G := S3.indF E E' Phi₃
  let _ : F.Additive := S3.indF_add E E' Phi₂
  let _ : G.Additive := S3.indF_add E E' Phi₃
  let _ : F.Linear k := S3.indF_lin E E' Phi₂
  let _ : G.Linear k := S3.indF_lin E E' Phi₃
  let _ : F.CommShift ℤ := S3.indF_csRep k P S hS0 hSshift hScone
      (fun _ h => h.1) (fun _ h => h.2) hSess I₂
  let _ : G.CommShift ℤ := S3.indF_csRep k P S hS0 hSshift hScone
      (fun _ h => h.1) (fun _ h => h.2) hSess I₃
  have hcsF := fun X n => S3.indCsApp E E' Phi₂ X n
  have hcsG := fun X n => S3.indCsApp E E' Phi₃ X n
  have : F.IsTriangulated := S3.indF_tri E E' Phi₂ hcsF
  have : G.IsTriangulated := S3.indF_tri E E' Phi₃ hcsG
  have hFdg : ComesFromDGFunctor E E' F := S3.indF_dg E E' Phi₂ hcsF
  have hGdg : ComesFromDGFunctor E E' G := S3.indF_dg E E' Phi₃ hcsG
  have honeDim : ∀ (d : ℤ) (I : cCh (pLn k).Modules ℤ)
      (eI : DerivedCategory.Q.obj I ≅ s0.obj (OSh d))
      (X : E.dg.Obj) (eX : E.toT X ≅ coneX0),
      Nonempty ((dSg (ModuleCat.{u} k) 0).obj (mOf k k) ≅
        DerivedCategory.Q.obj (S3.hCx k I X.1)) :=
    fun d I eI X eX => by
      have : X.1.IsKInjective := X.2.1
      obtain ⟨hoth, g₀, hg₀, hsp⟩ := hO_Op d
      have heX' : DerivedCategory.Q.obj X.1 ≅ s0.obj Op := P.ι.mapIso eX
      let g₀D : DerivedCategory.Q.obj I ⟶ DerivedCategory.Q.obj X.1 :=
        eI.hom ≫ s0.map g₀ ≫ heX'.inv
      have hg₀D : g₀D ≠ 0 := fun h => hg₀ (s0.map_injective (by
        have h1 : s0.map g₀ = 0 := by
          simpa [g₀D] using congrArg (fun t => eI.inv ≫ t ≫ heX'.hom) h
        exact h1.trans (Functor.map_zero s0 _ _).symm))
      refine S3.iso1HomCpx k I X.1
        (fun m hm g => by
          have h0 := hoth m hm (eI.inv ≫ g ≫ (heX'.hom)⟦m⟧')
          simpa using congrArg (fun t => eI.hom ≫ t ≫ (heX'.inv)⟦m⟧') h0)
        g₀D hg₀D (fun g => ?_)
      obtain ⟨gM, hgM⟩ := s0.map_surjective (eI.inv ≫ g ≫ heX'.hom)
      obtain ⟨c, hc⟩ := hsp gM
      have hgMc : gM = c • g₀ := by
        apply sEx; apply pEx; funext U; apply mEx; apply lEx; intro x; exact hc U x
      refine ⟨c, ?_⟩
      have h1 : eI.inv ≫ g ≫ heX'.hom = c • s0.map g₀ := by
        rw [← hgM, hgMc, Functor.map_smul]
      have h2 := congrArg (fun t => eI.hom ≫ t ≫ heX'.inv) h1
      simpa [g₀D, Linear.smul_comp, Linear.comp_smul, cAs] using h2
  let Xc := (E.toT_essSurj coneX0).choose
  have eXc : E.toT Xc ≅ coneX0 := (E.toT_essSurj coneX0).choose_spec.some
  let eF : (dSg (ModuleCat.{u} k) 0).obj (mOf k k) ≅ F.obj coneX0 := (honeDim 2 I₂ eI₂ Xc eXc).some
  let eG : (dSg (ModuleCat.{u} k) 0).obj (mOf k k) ≅ G.obj coneX0 := (honeDim 3 I₃ eI₃ Xc eXc).some
  let ψ : F.obj coneX0 ≅ G.obj coneX0 := eF.symm ≪≫ eG
  have hzeroSub : ∀ (d : ℤ) (I : cCh (pLn k).Modules ℤ)
      (eI : DerivedCategory.Q.obj I ≅ s0.obj (OSh d))
      (Z : P.FullSubcategory) (hZ : Z.obj = s0.obj (OSh (d - 1))),
      IsZero (DerivedCategory.Q.obj (S3.hCx k I (E.toT_essSurj Z).choose.1)) :=
    fun d I eI Z hZ => by
      let XZ := (E.toT_essSurj Z).choose
      have : XZ.1.IsKInjective := XZ.2.1
      let eZ : DerivedCategory.Q.obj XZ.1 ≅ s0.obj (OSh (d - 1)) :=
        P.ι.mapIso (E.toT_essSurj Z).choose_spec.some ≪≫ eqToIso hZ
      exact S3.isZHomCpx k I XZ.1 fun m g => by
        have h0 := hO_sub1 d m (eI.inv ≫ g ≫ (eZ.hom)⟦m⟧')
        simpa using congrArg (fun t => eI.hom ≫ t ≫ (eZ.inv)⟦m⟧') h0
  have hFO1_zero : IsZero (F.obj O1d) := hzeroSub 2 I₂ eI₂ O1d rfl
  have hGO2_zero : IsZero (G.obj O2d) := hzeroSub 3 I₃ eI₃ O2d rfl
  have hFO0_to_k : ∀ α : F.obj O0d ⟶ (dSg (ModuleCat.{u} k) 0).obj (mOf k k), α = 0 :=
    fun α => by
      let X0 := (E.toT_essSurj O0d).choose
      have : X0.1.IsKInjective := X0.2.1
      let e0 : DerivedCategory.Q.obj X0.1 ≅ s0.obj (S2b.O0 k) :=
        P.ι.mapIso (E.toT_essSurj O0d).choose_spec.some
      exact S3.homTo1Zero k I₂ X0.1 (fun g => by
        have h0 := hO2_O0 (eI₂.inv ≫ g ≫ e0.hom)
        simpa using congrArg (fun t => eI₂.hom ≫ t ≫ e0.inv) h0) α
  obtain ⟨phi, hphi_c⟩ := mkTriplePhi (k := k) (a := O0d) (b := O1d) (c := coneX0) F G ψ.hom
    (fun g => by
      obtain ⟨gM, hgM⟩ := s0.map_surjective g.hom
      obtain ⟨c, hc⟩ := S2b.endOpSc k e1 heC hpid1 gM
      have hgMc : gM = c • 𝟙 Op := sEx (pEx (funext fun U => mEx (lEx (hc U))))
      exact ⟨c, P.ι.map_injective (hgM.symm.trans ((congrArg s0.map hgMc).trans
        ((Functor.map_smul s0 c (𝟙 Op)).trans (congrArg (c • ·) (s0.map_id Op)))))⟩)
    (fun g => by
      obtain ⟨gM, hgM⟩ := s0.map_surjective g.hom
      exact P.ι.map_injective (hgM.symm.trans
        ((S2b.homOpO0 k e1 heX hcov h01 hmul inferInstance hvar1 hpid1 gM) ▸
          Functor.map_zero s0 _ _)))
    (fun g => by
      obtain ⟨gM, hgM⟩ := s0.map_surjective g.hom
      exact P.ι.map_injective (hgM.symm.trans
        ((S2b.homOpO1 k e1 heX hcov h01 hmul inferInstance hvar1 hpid1 gM) ▸
          Functor.map_zero s0 _ _)))
    (fun g => (cAs (F.map g) eF.inv eG.hom).symm.trans
      ((congrArg (· ≫ eG.hom) (hFO0_to_k (F.map g ≫ eF.inv))).trans zero_comp))
    (fun g => hFO1_zero.eq_of_src (F.map g ≫ ψ.hom) 0)
  obtain ⟨phiTilde, hrestr⟩ := hmain k hlin (OSh 1) x0 hx0 hO0 hO1 coneX0 q delta hDT
    (dCt (ModuleCat.{u} k)) F G E E' hFdg hGdg phi
  have hcone : phiTilde.app coneX0 = ψ.hom :=
    (NatTrans.congr_app hrestr ⟨coneX0, Or.inr (Or.inr rfl)⟩).trans hphi_c
  obtain ⟨_, g₂, hg₂, _⟩ := hO_Op 2
  let u : O2d ⟶ coneX0 := oHM (s0.map g₂)
  have hnat : F.map u ≫ phiTilde.app coneX0 = phiTilde.app O2d ≫ G.map u := phiTilde.naturality u
  have hrhs : phiTilde.app O2d ≫ G.map u = 0 :=
    (congrArg (phiTilde.app O2d ≫ ·) (hGO2_zero.eq_of_src (G.map u) 0)).trans comp_zero
  have hFu0 : F.map u = 0 := (cancel_mono ψ.hom).mp
    ((hcone ▸ hnat.trans hrhs).trans (zero_comp (f := ψ.hom)).symm)
  have hgu : eI₂.hom ≫ u.hom ≠ 0 := fun h => hg₂ (s0.map_injective
    (((cancel_epi eI₂.hom).mp (h.trans (comp_zero (f := eI₂.hom)).symm)).trans
      (Functor.map_zero s0 _ _).symm))
  exact S3.repMapNe0 k P S hS0 hSshift hScone
    (fun _ h => h.1) (fun _ h => h.2) hSess I₂ u eI₂.hom hgu hFu0
end S4
end
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195102.main) :=
  S4.p1_counterexample_field (ULift.{_} ℚ)
