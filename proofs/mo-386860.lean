import OMAStatements.S_mo_386860
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Topology.Sheaves.MayerVietoris

/-!
# Disproof of Castelnuovo-Mumford regularity for wedge powers in positive characteristic

Source: https://mathoverflow.net/questions/386860

Over the algebraically closed characteristic-2 field `K = AlgebraicClosure (ZMod 2)` (`p = 2`),
for `n = 4`, `k = 2` (`p <= k`), and `r = 0`, we construct the rank-6 algebraic vector bundle
`F = Omega^2_{P^4_K}(3)` on `P^4_K`, prove that `F` is Castelnuovo-Mumford `0`-regular
(`H^i(P^4_K, F(-i)) = 0` for all `i > 0`), and prove via the characteristic-2 divided-power Koszul
resolution of `(Lambda^2 F)(-1)` and Serre duality / Cech-Mayer-Vietoris cohomology
`H^4(P^4_K, O(-5)) != 0` that `H^1(P^4_K, (Lambda^2 F)(-1)) != 0`, so `Lambda^2 F` is not
`0`-regular.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped MonoidalCategory TensorProduct

namespace OMA.P_mo_386860

open OMA.S_mo_386860

/-! ### 1. Flasque sheaves are acyclic for `Sheaf.H` and `Sheaf.H'` -/

noncomputable abbrev freeYoneda (X : TopCat.{0}) (U : Opens X) :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
    (yoneda.obj U ⋙ AddCommGrpCat.free)

noncomputable abbrev freeYonedaMap (X : TopCat.{0}) {V U : Opens X} (inc : V ⟶ U) :
    freeYoneda X V ⟶ freeYoneda X U :=
  (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map
    (Functor.whiskerRight (yoneda.map inc) AddCommGrpCat.free)

noncomputable def freeYonedaHomEquiv {X : TopCat.{0}} (U : Opens X)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :
    (freeYoneda X U ⟶ F) ≃+ F.obj.obj (op U) :=
  ((sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{0}).homAddEquiv
    (yoneda.obj U ⋙ AddCommGrpCat.free) F).trans
    { toFun := fun α => α.app (op U) (FreeAbelianGroup.of (𝟙 U))
      invFun := fun s =>
        { app := fun W => AddCommGrpCat.ofHom
            (FreeAbelianGroup.lift fun h : unop W ⟶ U => F.obj.map h.op s)
          naturality := fun {_ _} g => AddCommGrpCat.ext fun z =>
            FreeAbelianGroup.induction_on z
              ((map_zero _).trans (map_zero _).symm)
              (fun f => by
                change FreeAbelianGroup.lift (fun h : _ ⟶ U => F.obj.map h.op s)
                    (FreeAbelianGroup.of (g.unop ≫ f)) =
                  F.obj.map g (FreeAbelianGroup.lift (fun h : _ ⟶ U => F.obj.map h.op s)
                    (FreeAbelianGroup.of f))
                rw [FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
                  show (g.unop ≫ f).op = f.op ≫ g from rfl, Functor.map_comp_apply])
              (fun _ ih => (map_neg _ _).trans ((congrArg Neg.neg ih).trans (map_neg _ _).symm))
              (fun _ _ hu hv =>
                (map_add _ _ _).trans ((congrArg₂ _ hu hv).trans (map_add _ _ _).symm)) }
      left_inv := fun α => NatTrans.ext (funext fun W => AddCommGrpCat.ext fun z =>
        FreeAbelianGroup.induction_on z
          ((map_zero _).trans (map_zero _).symm)
          (fun f => by
            have hnat := ConcreteCategory.congr_hom (α.naturality f.op) (FreeAbelianGroup.of (𝟙 U))
            change FreeAbelianGroup.lift (fun h : unop W ⟶ U =>
                F.obj.map h.op (α.app (op U) (FreeAbelianGroup.of (𝟙 U))))
              (FreeAbelianGroup.of f) = α.app W (FreeAbelianGroup.of f)
            rw [FreeAbelianGroup.lift_apply_of]
            refine hnat.symm.trans ?_
            change α.app W (FreeAbelianGroup.of (f ≫ 𝟙 U)) = α.app W (FreeAbelianGroup.of f)
            rw [Category.comp_id])
          (fun _ ih => (map_neg _ _).trans ((congrArg Neg.neg ih).trans (map_neg _ _).symm))
          (fun _ _ hu hv =>
            (map_add _ _ _).trans ((congrArg₂ _ hu hv).trans (map_add _ _ _).symm)))
      right_inv := fun s =>
        (FreeAbelianGroup.lift_apply_of _ (𝟙 U)).trans (by rw [op_id, F.obj.map_id]; rfl)
      map_add' := fun _ _ => rfl }

lemma freeYonedaHomEquiv_naturality_left {X : TopCat.{0}} {V U : Opens X} (inc : V ⟶ U)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (φ : freeYoneda X U ⟶ F) :
    freeYonedaHomEquiv V F (freeYonedaMap X inc ≫ φ) =
      F.obj.map inc.op (freeYonedaHomEquiv U F φ) := by
  let adj := sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{0}
  have h1 : adj.homEquiv _ F (freeYonedaMap X inc ≫ φ) =
      Functor.whiskerRight (yoneda.map inc) AddCommGrpCat.free ≫ adj.homEquiv _ F φ :=
    Adjunction.homEquiv_naturality_left adj _ φ
  dsimp only [freeYonedaHomEquiv, AddEquiv.trans_apply, AddEquiv.coe_mk, Equiv.coe_fn_mk,
    Adjunction.homAddEquiv_apply]
  rw [h1]
  have hnat := ConcreteCategory.congr_hom ((adj.homEquiv _ F φ).naturality inc.op)
    (FreeAbelianGroup.of (𝟙 U))
  refine (show (adj.homEquiv _ F φ).app (op V) (FreeAbelianGroup.of (𝟙 V ≫ inc)) = _ from ?_)
  rw [Category.id_comp]
  refine Eq.trans ?_ hnat
  change (adj.homEquiv _ F φ).app (op V) (FreeAbelianGroup.of inc) =
    (adj.homEquiv _ F φ).app (op V) (FreeAbelianGroup.of (inc ≫ 𝟙 U))
  rw [Category.comp_id]

lemma freeYonedaHomEquiv_naturality_right {X : TopCat.{0}} (U : Opens X)
    {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}} (f : F ⟶ G)
    (φ : freeYoneda X U ⟶ F) :
    freeYonedaHomEquiv U G (φ ≫ f) = f.hom.app (op U) (freeYonedaHomEquiv U F φ) := by
  let adj := sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{0}
  have h1 : adj.homEquiv _ G (φ ≫ f) =
      adj.homEquiv _ F φ ≫ (sheafToPresheaf _ _).map f :=
    Adjunction.homEquiv_naturality_right adj φ f
  dsimp only [freeYonedaHomEquiv, AddEquiv.trans_apply, AddEquiv.coe_mk, Equiv.coe_fn_mk,
    Adjunction.homAddEquiv_apply]
  rw [h1]
  rfl

lemma freeYonedaMap_mono (X : TopCat.{0}) {V U : Opens X} (inc : V ⟶ U) :
    Mono (freeYonedaMap X inc) := by
  have hpre : Mono (Functor.whiskerRight (yoneda.map inc) AddCommGrpCat.free) := by
    refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun W => ?_
    rw [AddCommGrpCat.mono_iff_injective]
    intro a b hab
    classical
    let r : FreeAbelianGroup (unop W ⟶ U) →+ FreeAbelianGroup (unop W ⟶ V) :=
      FreeAbelianGroup.lift fun _ =>
        if h : unop W ≤ V then FreeAbelianGroup.of (homOfLE h) else 0
    have hret : ∀ z : FreeAbelianGroup (unop W ⟶ V),
        r (FreeAbelianGroup.map (fun g : unop W ⟶ V => g ≫ inc) z) = z := fun z =>
      FreeAbelianGroup.induction_on z (by simp)
        (fun g => by
          rw [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.lift_apply_of, dif_pos (leOfHom g)]
          exact congrArg FreeAbelianGroup.of (Subsingleton.elim _ _))
        (fun g ih => by rw [map_neg, map_neg, ih])
        (fun u v hu hv => by rw [map_add, map_add, hu, hv])
    exact (hret a).symm.trans ((congrArg r hab).trans (hret b))
  infer_instance

lemma injective_isFlasque {X : TopCat.{0}}
    (I : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) [hI : Injective I] :
    TopCat.Presheaf.IsFlasque I.obj where
  epi {U V} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro s
    have hm : Mono (freeYonedaMap X i.unop) := freeYonedaMap_mono X i.unop
    let φ : freeYoneda X V.unop ⟶ I := (freeYonedaHomEquiv V.unop I).symm s
    obtain ⟨ψ, hψ⟩ := hI.factors φ (freeYonedaMap X i.unop)
    refine ⟨freeYonedaHomEquiv U.unop I ψ, ?_⟩
    have hnat := freeYonedaHomEquiv_naturality_left i.unop I ψ
    rw [hψ, AddEquiv.apply_symm_apply] at hnat
    exact hnat.symm

lemma flasque_epi_of_shortExact {X : TopCat.{0}}
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})}
    (hS : S.ShortExact) [TopCat.Presheaf.IsFlasque S.X₁.obj] (U : Opens X) :
    Function.Surjective (S.g.hom.app (op U)) := by
  let St : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X) :=
    ShortComplex.mk (X₁ := ⟨S.X₁.obj, S.X₁.property⟩) (X₂ := ⟨S.X₂.obj, S.X₂.property⟩)
      (X₃ := ⟨S.X₃.obj, S.X₃.property⟩) ⟨S.f.hom⟩ ⟨S.g.hom⟩
      (Sheaf.hom_ext (by change (S.f ≫ S.g).hom = 0; rw [S.zero]; rfl))
  have hSt : St.ShortExact := { exact := hS.exact, mono_f := hS.mono_f, epi_g := hS.epi_g }
  have he : Epi (St.g.hom.app (op U)) :=
    TopCat.Sheaf.IsFlasque.epi_of_shortExact (S := St) (U := U) hSt
  exact (AddCommGrpCat.epi_iff_surjective _).mp he

lemma flasque_of_shortExact {X : TopCat.{0}}
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})}
    (hS : S.ShortExact) [TopCat.Presheaf.IsFlasque S.X₁.obj]
    [TopCat.Presheaf.IsFlasque S.X₂.obj] :
    TopCat.Presheaf.IsFlasque S.X₃.obj := by
  let St : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X) :=
    ShortComplex.mk (X₁ := ⟨S.X₁.obj, S.X₁.property⟩) (X₂ := ⟨S.X₂.obj, S.X₂.property⟩)
      (X₃ := ⟨S.X₃.obj, S.X₃.property⟩) ⟨S.f.hom⟩ ⟨S.g.hom⟩
      (Sheaf.hom_ext (by change (S.f ≫ S.g).hom = 0; rw [S.zero]; rfl))
  have hSt : St.ShortExact := { exact := hS.exact, mono_f := hS.mono_f, epi_g := hS.epi_g }
  exact TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ (S := St) hSt

lemma ext_one_zero_of_shortExact {X : TopCat.{0}}
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})}
    (hS : S.ShortExact) (U : Opens X)
    (hsurj : Function.Surjective (S.g.hom.app (op U)))
    (hI : Subsingleton (Abelian.Ext (freeYoneda X U) S.X₂ 1)) :
    Subsingleton (Abelian.Ext (freeYoneda X U) S.X₁ 1) := by
  refine Subsingleton.intro fun x y => sub_eq_zero.mp ?_
  have hz0 : (x - y).comp (Abelian.Ext.mk₀ S.f) (add_zero 1) = 0 := hI.elim _ _
  obtain ⟨w, hw⟩ := Abelian.Ext.covariant_sequence_exact₁ (X := freeYoneda X U)
    hS (x - y) hz0 (n₀ := 0) (zero_add 1)
  obtain ⟨t, ht⟩ := hsurj (freeYonedaHomEquiv U S.X₃ (Abelian.Ext.homEquiv₀ w))
  let ft : freeYoneda X U ⟶ S.X₂ := (freeYonedaHomEquiv U S.X₂).symm t
  have hwt : (Abelian.Ext.mk₀ ft).comp (Abelian.Ext.mk₀ S.g) (add_zero 0) = w := by
    rw [Abelian.Ext.mk₀_comp_mk₀, ← Abelian.Ext.mk₀_homEquiv₀_apply w]
    congr 1
    apply (freeYonedaHomEquiv U S.X₃).injective
    rw [freeYonedaHomEquiv_naturality_right, AddEquiv.apply_symm_apply, ht]
  rw [← hw, ← hwt, Abelian.Ext.comp_assoc _ _ _ (add_zero 0) (zero_add 1) (zero_add 1),
    hS.comp_extClass, Abelian.Ext.comp_zero]

lemma ext_succ_zero_of_shortExact {X : TopCat.{0}}
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})}
    (hS : S.ShortExact) (U : Opens X) (m : ℕ)
    (hQ : Subsingleton (Abelian.Ext (freeYoneda X U) S.X₃ (m + 1)))
    (hI : Subsingleton (Abelian.Ext (freeYoneda X U) S.X₂ (m + 2))) :
    Subsingleton (Abelian.Ext (freeYoneda X U) S.X₁ (m + 2)) := by
  refine Subsingleton.intro fun x y => sub_eq_zero.mp ?_
  have hz0 : (x - y).comp (Abelian.Ext.mk₀ S.f) (add_zero (m + 2)) = 0 := hI.elim _ _
  obtain ⟨w, hw⟩ := Abelian.Ext.covariant_sequence_exact₁ (X := freeYoneda X U)
    hS (x - y) hz0 (n₀ := m + 1) rfl
  rw [← hw, hQ.elim w 0, Abelian.Ext.zero_comp]

lemma flasque_H'_succ_zero {X : TopCat.{0}} (n : ℕ) :
    ∀ (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
      [TopCat.Presheaf.IsFlasque F.obj] (U : Opens X),
      Subsingleton (F.H' (n + 1) U) := by
  induction n with
  | zero =>
    intro F _ U
    let f : F ⟶ Injective.under F := Injective.ι F
    let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_cokernel f, mono_f := inferInstance, epi_g := inferInstance }
    exact ext_one_zero_of_shortExact hS U (flasque_epi_of_shortExact hS U)
      (Abelian.Ext.subsingleton_of_injective _ _ 0)
  | succ m ih =>
    intro F _ U
    let f : F ⟶ Injective.under F := Injective.ι F
    let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_cokernel f, mono_f := inferInstance, epi_g := inferInstance }
    have : TopCat.Presheaf.IsFlasque S.X₂.obj := injective_isFlasque (Injective.under F)
    have : TopCat.Presheaf.IsFlasque S.X₃.obj := flasque_of_shortExact hS
    exact ext_succ_zero_of_shortExact hS U m (ih S.X₃ U)
      (Abelian.Ext.subsingleton_of_injective _ _ (m + 1))

noncomputable def freeYonedaTopIso (X : TopCat.{0}) :
    freeYoneda X (⊤ : Opens X) ≅
      (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of (ULift.{0} ℤ)) :=
  Functor.mapIso (presheafToSheaf _ _)
    (NatIso.ofComponents
      (fun W =>
        let φ : FreeAbelianGroup (unop W ⟶ (⊤ : Opens X)) →+ ULift.{0} ℤ :=
          { toFun := fun x => ULift.up (FreeAbelianGroup.lift (fun _ => (1 : ℤ)) x)
            map_zero' := congrArg ULift.up (map_zero _)
            map_add' := fun u v => congrArg ULift.up (map_add _ u v) }
        AddEquiv.toAddCommGrpIso
          { toFun := φ
            invFun := fun a => a.down • FreeAbelianGroup.of (Opens.leTop W.unop)
            left_inv := fun x => by
              change (AddMonoidHom.comp
                (zmultiplesHom _ (FreeAbelianGroup.of (Opens.leTop W.unop)))
                (FreeAbelianGroup.lift (fun _ => (1 : ℤ)))) x = AddMonoidHom.id _ x
              refine DFunLike.congr_fun (FreeAbelianGroup.lift.symm.injective
                (funext fun g : unop W ⟶ (⊤ : Opens X) => ?_)) x
              change (FreeAbelianGroup.lift (fun _ => (1 : ℤ)) (FreeAbelianGroup.of g)) •
                FreeAbelianGroup.of (Opens.leTop W.unop) = FreeAbelianGroup.of g
              rw [FreeAbelianGroup.lift_apply_of, one_zsmul,
                Subsingleton.elim g (Opens.leTop W.unop)]
            right_inv := fun a => by
              cases a with | up k =>
              apply congrArg ULift.up
              simp [FreeAbelianGroup.lift_apply_of]
            map_add' := φ.map_add })
      (fun {_ _} g => AddCommGrpCat.ext fun z => by
        refine FreeAbelianGroup.induction_on z (map_zero _ |>.trans (map_zero _).symm)
          (fun f => congrArg ULift.up
            ((FreeAbelianGroup.lift_apply_of (fun _ : _ ⟶ (⊤ : Opens X) => (1 : ℤ)) (g.unop ≫ f)).trans
              (FreeAbelianGroup.lift_apply_of (fun _ : _ ⟶ (⊤ : Opens X) => (1 : ℤ)) f).symm))
          (fun f ih => (map_neg _ _).trans ((congrArg Neg.neg ih).trans (map_neg _ _).symm))
          (fun u v hu hv => (map_add _ u v).trans ((congrArg₂ _ hu hv).trans (map_add _ u v).symm))))

noncomputable def H'TopEquiv {X : TopCat.{0}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) (n : ℕ) :
    (F.H' n (⊤ : Opens X)) ≃+ Sheaf.H F n where
  toFun x := (Abelian.Ext.mk₀ (freeYonedaTopIso X).inv).comp x (zero_add n)
  invFun y := (Abelian.Ext.mk₀ (freeYonedaTopIso X).hom).comp y (zero_add n)
  left_inv x := by
    refine (Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ (freeYonedaTopIso X).hom)
      (Abelian.Ext.mk₀ (freeYonedaTopIso X).inv) x
      (zero_add 0) (zero_add n) (zero_add n)).symm.trans ?_
    rw [Abelian.Ext.mk₀_comp_mk₀, Iso.hom_inv_id]
    exact Abelian.Ext.mk₀_id_comp x
  right_inv y := by
    refine (Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ (freeYonedaTopIso X).inv)
      (Abelian.Ext.mk₀ (freeYonedaTopIso X).hom) y
      (zero_add 0) (zero_add n) (zero_add n)).symm.trans ?_
    rw [Abelian.Ext.mk₀_comp_mk₀, Iso.inv_hom_id]
    exact Abelian.Ext.mk₀_id_comp y
  map_add' x y := Abelian.Ext.comp_add _ _ _ _

lemma flasque_H_succ_zero {X : TopCat.{0}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    [TopCat.Presheaf.IsFlasque F.obj] (n : ℕ) :
    Subsingleton (Sheaf.H F (n + 1)) :=
  have : Subsingleton (F.H' (n + 1) (⊤ : Opens X)) := flasque_H'_succ_zero n F ⊤
  (H'TopEquiv F (n + 1)).symm.injective.subsingleton

lemma H_succ_zero_of_iso {X : TopCat.{0}}
    {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}} (e : F ≅ G) (n : ℕ)
    (hG : Subsingleton (Sheaf.H G n)) : Subsingleton (Sheaf.H F n) := by
  refine Function.Injective.subsingleton (f := fun x : Sheaf.H F n =>
    x.comp (Abelian.Ext.mk₀ e.hom) (add_zero n)) fun x y h => ?_
  have h1 := congrArg (fun z => z.comp (Abelian.Ext.mk₀ e.inv) (add_zero n)) h
  dsimp only at h1
  rw [Abelian.Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (add_zero n),
    Abelian.Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (add_zero n),
    Abelian.Ext.mk₀_comp_mk₀, e.hom_inv_id,
    Abelian.Ext.comp_mk₀_id, Abelian.Ext.comp_mk₀_id] at h1
  exact h1

/-! ### 2. Bass-Papp and Matlis primary decomposition over Noetherian rings -/

def IsPrimePrimary (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] : Prop :=
  ∃ p : PrimeSpectrum R,
    (∀ x : M, ∃ m : ℕ, ∀ r ∈ p.asIdeal, r ^ m • x = 0) ∧
    (∀ s : R, s ∉ p.asIdeal → Function.Bijective (fun x : M => s • x))

lemma bass_papp {R : Type} [CommRing R] [IsNoetherianRing R]
    {ι : Type} (E : ι → Type) [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)]
    [∀ i, Module.Injective R (E i)] :
    Module.Injective R (DirectSum ι E) := by
  classical
  apply Module.Baer.injective
  intro I g
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian I
  let A : Finset ι := S.attach.biUnion fun a =>
    DFinsupp.support (g ⟨a.1, hS ▸ Submodule.subset_span a.2⟩)
  have hsupp : ∀ (x : R) (hx : x ∈ I) (i : ι), i ∉ A → (g ⟨x, hx⟩) i = 0 := by
    intro x hx i hi
    let K : Submodule R R :=
      { carrier := {y | ∃ hy : y ∈ I, (g ⟨y, hy⟩) i = 0}
        zero_mem' := ⟨I.zero_mem, by change (g 0) i = 0; rw [map_zero]; rfl⟩
        add_mem' := fun ⟨ha, hga⟩ ⟨hb, hgb⟩ =>
          ⟨I.add_mem ha hb, by
            change (g (⟨_, ha⟩ + ⟨_, hb⟩)) i = 0
            rw [map_add, DirectSum.add_apply, hga, hgb, add_zero]⟩
        smul_mem' := fun r {_} ⟨ha, hga⟩ =>
          ⟨I.smul_mem r ha, by
            change (g (r • ⟨_, ha⟩)) i = 0
            rw [map_smul, DirectSum.smul_apply, hga, smul_zero]⟩ }
    have hle : Submodule.span R (S : Set R) ≤ K := Submodule.span_le.mpr fun a ha =>
      ⟨hS ▸ Submodule.subset_span ha, by
        by_contra hne
        exact hi (Finset.mem_biUnion.mpr ⟨⟨a, ha⟩, Finset.mem_attach S ⟨a, ha⟩,
          (DFinsupp.mem_support_toFun _ i).mpr hne⟩)⟩
    obtain ⟨_, hgx⟩ := hle (hS.symm ▸ hx)
    exact hgx
  have hext : ∀ i : A, ∃ v : E i.1, ∀ x : I, x.1 • v = (g x) i.1 := fun i => by
    obtain ⟨fi, hfi⟩ := Module.Baer.iff_injective.mpr inferInstance I
      ((DirectSum.component R ι E i.1).comp g)
    refine ⟨fi 1, fun x => ?_⟩
    have h1 : fi x.1 = (g x) i.1 := hfi x.1 x.2
    rw [← h1, ← map_smul, smul_eq_mul, mul_one]
  choose v hv using hext
  let vsum : DirectSum ι E := ∑ i : A.attach, DirectSum.of E i.1.1 (v i.1)
  refine ⟨LinearMap.toSpanSingleton R (DirectSum ι E) vsum, fun x hx => ?_⟩
  apply DFinsupp.ext
  intro i
  have happ : (x • vsum) i = ∑ b : A.attach, x • ((DirectSum.of E b.1.1 (v b.1)) i) := by
    change (DirectSum.component R ι E i) (x • vsum) = _
    rw [map_smul]
    simp only [vsum, map_sum, Finset.smul_sum]
    rfl
  change (x • vsum) i = (g ⟨x, hx⟩) i
  rw [happ]
  by_cases hi : i ∈ A
  · rw [Finset.sum_eq_single ⟨⟨i, hi⟩, Finset.mem_attach _ ⟨i, hi⟩⟩]
    · rw [DirectSum.of_eq_same, hv ⟨i, hi⟩ ⟨x, hx⟩]
    · intro b _ hb
      have hne : i ≠ b.1.1 := fun h => hb (Subtype.ext (Subtype.ext h.symm))
      rw [DirectSum.of_eq_of_ne (β := E) b.1.1 i _ hne, smul_zero]
    · intro h; exact absurd (Finset.mem_attach _ _) h
  · rw [hsupp x hx i hi, Finset.sum_eq_zero]
    intro b _
    have hne : i ≠ b.1.1 := fun h => hi (h.symm ▸ b.1.2)
    rw [DirectSum.of_eq_of_ne (β := E) b.1.1 i _ hne, smul_zero]

def IsEssential {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (N H : Submodule R M) : Prop :=
  N ≤ H ∧ ∀ K : Submodule R M, K ≤ H → K ≠ ⊥ → N ⊓ K ≠ ⊥

lemma exists_injHull_sub {R E : Type} [CommRing R] [AddCommGroup E] [Module R E]
    [Module.Injective R E] (N : Submodule R E) :
    ∃ H : Submodule R E, IsEssential N H ∧ Module.Injective R H := by
  let S : Set (Submodule R E) := {H | IsEssential N H}
  obtain ⟨H, hHS, hHmax⟩ := zorn_le₀ S fun c hc hch => by
    rcases c.eq_empty_or_nonempty with rfl | ⟨H₀, hH₀⟩
    · exact ⟨N, ⟨le_rfl, fun K hK hKne => by rwa [inf_eq_right.mpr hK]⟩, by simp⟩
    · refine ⟨sSup c, ⟨le_trans (hc hH₀).1 (le_sSup hH₀), fun K hK hKne => ?_⟩,
        fun H hH => le_sSup hH⟩
      obtain ⟨y, hyK, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
      obtain ⟨H, hHc, hyH⟩ :=
        (Submodule.mem_sSup_of_directed ⟨H₀, hH₀⟩ hch.directedOn).mp (hK hyK)
      have hne' : K ⊓ H ≠ ⊥ := fun hbot =>
        hy0 ((Submodule.eq_bot_iff _).mp hbot y ⟨hyK, hyH⟩)
      exact fun hbot => (hc hHc).2 (K ⊓ H) inf_le_right hne'
        (by rw [← inf_assoc, hbot, bot_inf_eq])
  refine ⟨H, hHS, ?_⟩
  obtain ⟨L, hLT, hLmax⟩ := zorn_le₀ {L : Submodule R E | H ⊓ L = ⊥} fun c hc hch => by
    rcases c.eq_empty_or_nonempty with rfl | ⟨L₀, hL₀⟩
    · exact ⟨⊥, inf_bot_eq H, by simp⟩
    · refine ⟨sSup c, (Submodule.eq_bot_iff _).mpr fun y ⟨hyH, hyS⟩ => ?_,
        fun M hM => le_sSup hM⟩
      obtain ⟨M, hMc, hyM⟩ := (Submodule.mem_sSup_of_directed ⟨L₀, hL₀⟩ hch.directedOn).mp hyS
      exact (Submodule.eq_bot_iff _).mp (hc hMc) y ⟨hyH, hyM⟩
  let q : H →ₗ[R] E ⧸ L := L.mkQ.comp H.subtype
  have hq_inj : Function.Injective q := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    have hmem : (y : E) ∈ H ⊓ L := ⟨y.2, (Submodule.Quotient.mk_eq_zero L).mp hy⟩
    rw [hLT] at hmem
    exact Subtype.ext hmem
  obtain ⟨g, hg⟩ := Module.Injective.out q hq_inj H.subtype
  have hHle : H ≤ LinearMap.range g := fun y hy => ⟨q ⟨y, hy⟩, hg ⟨y, hy⟩⟩
  have hessRange : IsEssential N (LinearMap.range g) := by
    refine ⟨le_trans hHS.1 hHle, fun K hK hKne => ?_⟩
    obtain ⟨y, hyK, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
    obtain ⟨z, rfl⟩ := hK hyK
    have hz0 : z ≠ 0 := fun h => hy0 (h ▸ map_zero g)
    obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective L z
    have heL : e ∉ L := fun h => hz0 ((Submodule.Quotient.mk_eq_zero L).mpr h)
    have hsup : L < L ⊔ Submodule.span R {e} :=
      lt_of_le_of_ne le_sup_left fun heq =>
        heL (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self e))
    have hnotT : H ⊓ (L ⊔ Submodule.span R {e}) ≠ ⊥ := fun hT => hsup.not_ge (hLmax hT hsup.le)
    obtain ⟨w, ⟨hwH, hwLe⟩, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnotT
    obtain ⟨l, hl, u, hu, rfl⟩ := Submodule.mem_sup.mp hwLe
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have hwl : l + r • e = r • g (L.mkQ e) := calc
      l + r • e = g (L.mkQ (l + r • e)) := (hg ⟨l + r • e, hwH⟩).symm
      _ = r • g (L.mkQ e) := by
        rw [map_add, map_add, (show L.mkQ l = 0 from (Submodule.Quotient.mk_eq_zero L).mpr hl),
          map_zero, zero_add, map_smul, map_smul]
    have hHKne : K ⊓ H ≠ ⊥ := fun hbot =>
      hw0 ((Submodule.eq_bot_iff _).mp hbot (l + r • e) ⟨hwl ▸ K.smul_mem r hyK, hwH⟩)
    exact fun hbot => hHS.2 (K ⊓ H) inf_le_right hHKne (by rw [← inf_assoc, hbot, bot_inf_eq])
  have hHeq : LinearMap.range g = H := le_antisymm (hHmax hessRange hHle) hHle
  let ret : E →ₗ[R] H :=
    { toFun := fun e => ⟨g (L.mkQ e), hHeq ▸ LinearMap.mem_range_self g (L.mkQ e)⟩
      map_add' := fun a b => Subtype.ext (by simp)
      map_smul' := fun r a => Subtype.ext (by simp) }
  refine Module.Baer.injective fun I f => ?_
  obtain ⟨F, hF⟩ := Module.Baer.iff_injective.mpr (inferInstance : Module.Injective R E)
    I (H.subtype.comp f)
  refine ⟨ret.comp F, fun r hr => Subtype.ext ?_⟩
  change g (L.mkQ (F r)) = (f ⟨r, hr⟩).1
  rw [hF r hr]
  exact hg (f ⟨r, hr⟩)

lemma sum_nilp_smul {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {ι : Type} [DecidableEq ι] (s : Finset ι) (a : ι → R) (m : ι → ℕ) :
    ∀ (y : M), (∀ i ∈ s, ∀ k ≥ m i, (a i ^ k) • y = 0) →
      ((∑ i ∈ s, a i) ^ (∑ i ∈ s, m i + 1)) • y = 0 := by
  refine Finset.induction_on s (by simp) fun i₀ t hi₀ ih y hy => ?_
  rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀, add_assoc, add_pow, Finset.sum_smul]
  apply Finset.sum_eq_zero
  intro k hk
  rw [Finset.mem_range] at hk
  rw [← Nat.cast_comm, mul_smul]
  by_cases hkm : m i₀ ≤ k
  · rw [mul_comm, mul_smul, hy i₀ (Finset.mem_insert_self i₀ t) k hkm, smul_zero, smul_zero]
  · have hrem : ∑ i ∈ t, m i + 1 ≤ m i₀ + (∑ i ∈ t, m i + 1) - k := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hrem
    rw [mul_smul, hd, add_comm _ d, pow_add, mul_smul,
      ih y (fun i hi l hl => hy i (Finset.mem_insert_of_mem hi) l hl), smul_zero, smul_zero,
      smul_zero]

lemma primePrimary_of_essential_prime {R E : Type} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup E] [Module R E] {x : E} {p : PrimeSpectrum R}
    (hann : (Submodule.span R ({x} : Set E)).annihilator = p.asIdeal)
    {H : Submodule R E} (hess : IsEssential (Submodule.span R ({x} : Set E)) H)
    (hHinj : Module.Injective R H) :
    IsPrimePrimary R H := by
  classical
  have hxann : ∀ r : R, r • x = 0 ↔ r ∈ p.asIdeal := fun r => by
    rw [← hann, Submodule.mem_annihilator_span_singleton]
  refine ⟨p, ?_, ?_⟩
  · obtain ⟨G, hG⟩ := IsNoetherian.noetherian p.asIdeal
    let T : Submodule R H :=
      { carrier := {y | ∃ m : ℕ, ∀ r ∈ p.asIdeal, r ^ m • y = 0}
        zero_mem' := ⟨0, fun _ _ => smul_zero _⟩
        add_mem' := fun {a b} ⟨ma, ha⟩ ⟨mb, hb⟩ =>
          ⟨ma + mb, fun r hr => by
            rw [smul_add, pow_add, mul_smul, mul_smul, hb r hr, smul_zero, add_zero,
              smul_comm, ha r hr, smul_zero]⟩
        smul_mem' := fun c {a} ⟨m, ha⟩ =>
          ⟨m, fun r hr => by rw [smul_comm, ha r hr, smul_zero]⟩ }
    have hpow : ∀ y : H, (∀ g : G, g.1 • y ∈ T) → y ∈ T := by
      intro y hy
      choose m hm using hy
      refine ⟨(∑ g ∈ G.attach, (m g + 1)) + 1, fun r hr => ?_⟩
      have hspan : ∀ s ∈ Submodule.span R (G : Set R),
          ∃ c : G → R, s = ∑ g ∈ G.attach, c g * g.1 := fun s hs =>
        Submodule.span_induction
          (fun a ha => ⟨fun g => if g.1 = a then 1 else 0, by
            rw [Finset.sum_eq_single ⟨a, ha⟩]
            · simp
            · intro b _ hb; have : b.1 ≠ a := fun h => hb (Subtype.ext h); simp [this]
            · intro h; exact absurd (Finset.mem_attach G ⟨a, ha⟩) h⟩)
          ⟨0, by simp⟩
          (fun u v _ _ ⟨cu, hu⟩ ⟨cv, hv⟩ =>
            ⟨cu + cv, by simp [hu, hv, add_mul, Finset.sum_add_distrib]⟩)
          (fun a u _ ⟨cu, hu⟩ =>
            ⟨fun g => a * cu g, by simp [hu, mul_assoc, Finset.mul_sum]⟩) hs
      obtain ⟨c, rfl⟩ := hspan r (hG.symm ▸ hr)
      refine sum_nilp_smul G.attach (fun g => c g * g.1) (fun g => m g + 1) y fun g _ k hk => ?_
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      have hgp : (g.1 : R) ∈ p.asIdeal := hG ▸ Submodule.subset_span g.2
      have h1 : (g.1 : R) ^ (m g + 1 + d) • y = 0 := by
        rw [show m g + 1 + d = d + (m g + 1) by omega, pow_add, mul_smul,
          add_comm (m g) 1, pow_add, pow_one, mul_comm (g.1 : R), mul_smul,
          hm g g.1 hgp, smul_zero]
      rw [mul_pow, mul_smul, h1, smul_zero]
    intro y
    by_contra hy
    let annSet : Set (Ideal R) :=
      {J | ∃ z : H, z ∉ T ∧ J = (Submodule.span R ({z} : Set H)).annihilator}
    obtain ⟨J, ⟨z, hzT, rfl⟩, hJmax⟩ :=
      set_has_maximal_iff_noetherian.mpr inferInstance annSet ⟨_, y, hy, rfl⟩
    have hex : ∃ a ∈ p.asIdeal, a • z ∉ T := by
      by_contra hall
      exact hzT (hpow z fun g => Classical.not_not.mp fun h =>
        hall ⟨g.1, hG ▸ Submodule.subset_span g.2, h⟩)
    obtain ⟨a, hap, hazT⟩ := hex
    have hle : (Submodule.span R ({z} : Set H)).annihilator ≤
        (Submodule.span R ({a • z} : Set H)).annihilator := fun r hr => by
      rw [Submodule.mem_annihilator_span_singleton] at hr ⊢
      rw [smul_comm, hr, smul_zero]
    have heq : (Submodule.span R ({a • z} : Set H)).annihilator =
        (Submodule.span R ({z} : Set H)).annihilator :=
      Classical.byContradiction fun hne => hJmax _ ⟨a • z, hazT, rfl⟩ (lt_of_le_of_ne hle (Ne.symm hne))
    have hz0 : (z : E) ≠ 0 := fun h => hzT ((Subtype.ext h : z = 0) ▸ T.zero_mem)
    have hne : Submodule.span R ({(z : E)} : Set E) ≠ ⊥ := fun hb =>
      hz0 ((Submodule.eq_bot_iff _).mp hb z.1 (Submodule.mem_span_singleton_self z.1))
    obtain ⟨w, ⟨hwx, hwz⟩, hw0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot
        (hess.2 _ ((Submodule.span_singleton_le_iff_mem _ _).mpr z.2) hne)
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hwx
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hwz
    have hraz : r • (a • z) = 0 := Subtype.ext (by
      change r • (a • (z : E)) = 0
      rw [smul_comm, hr, ← mul_smul, (hxann (a * b)).mpr (p.asIdeal.mul_mem_right b hap)])
    have hrz : r • z = 0 :=
      (Submodule.mem_annihilator_span_singleton _ _).mp
        (heq ▸ (Submodule.mem_annihilator_span_singleton _ _).mpr hraz)
    exact hw0 (hr.symm.trans (congrArg Subtype.val hrz))
  · intro s hs
    have hinj : Function.Injective (fun y : H => s • y) := by
      intro y₁ y₂ h
      have hs' : s • y₁ = s • y₂ := h
      have h0 : s • (y₁ - y₂) = 0 := by rw [smul_sub, hs', sub_self]
      by_contra hne
      have hy0 : ((y₁ - y₂ : H) : E) ≠ 0 := fun he => hne (sub_eq_zero.mp (Subtype.ext he))
      have hK : Submodule.span R ({((y₁ - y₂ : H) : E)} : Set E) ≤ H :=
        (Submodule.span_singleton_le_iff_mem _ _).mpr (y₁ - y₂).2
      have hKne : Submodule.span R ({((y₁ - y₂ : H) : E)} : Set E) ≠ ⊥ := fun hb =>
        hy0 ((Submodule.eq_bot_iff _).mp hb _ (Submodule.mem_span_singleton_self _))
      obtain ⟨w, ⟨hwx, hwy⟩, hw0⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot (hess.2 _ hK hKne)
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hwx
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hwy
      have hb : b ∉ p.asIdeal := fun hbp => hw0 ((hxann b).mpr hbp)
      have hsb : (s * b) • x = 0 := by
        rw [mul_smul, ← hr, smul_comm]
        exact congrArg Subtype.val (show r • (s • (y₁ - y₂)) = 0 by rw [h0, smul_zero])
      exact p.isPrime.mul_notMem hs hb ((hxann (s * b)).mp hsb)
    refine ⟨hinj, ?_⟩
    let sm : H →ₗ[R] H := LinearMap.lsmul R H s
    obtain ⟨g, hg⟩ := hHinj.out sm hinj LinearMap.id
    have hker : LinearMap.ker g = ⊥ := by
      by_contra hne
      obtain ⟨y, hyk, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hyE : (y : E) ≠ 0 := fun h => hy0 (Subtype.ext h)
      have hK : Submodule.span R ({(y : E)} : Set E) ≤ H :=
        (Submodule.span_singleton_le_iff_mem _ _).mpr y.2
      have hKne : Submodule.span R ({(y : E)} : Set E) ≠ ⊥ := fun hb =>
        hyE ((Submodule.eq_bot_iff _).mp hb _ (Submodule.mem_span_singleton_self _))
      obtain ⟨w, ⟨_, hwy⟩, hw0⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot (hess.2 _ hK hKne)
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hwy
      have hgy : r • y = g (s • (r • y)) := (hg (r • y)).symm
      have hgy0 : g (s • (r • y)) = 0 := by
        rw [map_smul, map_smul, (show g y = 0 from hyk), smul_zero, smul_zero]
      exact hw0 (hr.symm.trans (congrArg Subtype.val (hgy.trans hgy0)))
    intro y
    exact ⟨g y, LinearMap.ker_eq_bot.mp hker (hg (g y))⟩

lemma matlis_decomposition (R : Type) [CommRing R] [IsNoetherianRing R]
    (E : Type) [AddCommGroup E] [Module R E] [Module.Injective R E] :
    ∃ (ι : Type) (H : ι → Submodule R E),
      (∀ i, IsPrimePrimary R (H i)) ∧ Nonempty (DirectSum ι (fun i => H i) ≃ₗ[R] E) := by
  let SetInd (A : Set (Submodule R E)) : Prop :=
    ∀ M ∈ A, Disjoint M (sSup (A \ {M}))
  let P : Set (Submodule R E) := {M | IsPrimePrimary R M ∧ Module.Injective R M}
  let Fam : Set (Set (Submodule R E)) := {A | A ⊆ P ∧ SetInd A}
  obtain ⟨A, ⟨hAP, hAind⟩, hAmax⟩ := zorn_subset Fam fun c hc hch => by
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun A hA => (hc hA).1, fun M hM => ?_⟩,
      fun A hA => Set.subset_sUnion_of_mem hA⟩
    rw [disjoint_iff, Submodule.eq_bot_iff]
    intro y ⟨hyM, hyS⟩
    obtain ⟨A₀, hA₀, hMA₀⟩ := hM
    let img : Set (Submodule R E) := (fun B : Set (Submodule R E) => sSup (B \ {M})) '' c
    have hdir : DirectedOn (· ≤ ·) img := by
      rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩
      rcases hch.total hB₁ hB₂ with h12 | h21
      · exact ⟨_, ⟨B₂, hB₂, rfl⟩, sSup_le_sSup (Set.sdiff_subset_sdiff_left h12), le_rfl⟩
      · exact ⟨_, ⟨B₁, hB₁, rfl⟩, le_rfl, sSup_le_sSup (Set.sdiff_subset_sdiff_left h21)⟩
    have hle : sSup (⋃₀ c \ {M}) ≤ sSup img :=
      sSup_le fun N ⟨⟨B, hBc, hNB⟩, hNM⟩ =>
        le_trans (le_sSup (show N ∈ B \ {M} from ⟨hNB, hNM⟩))
          (le_sSup (show sSup (B \ {M}) ∈ img from ⟨B, hBc, rfl⟩))
    have hne : img.Nonempty := ⟨sSup (A₀ \ {M}), A₀, hA₀, rfl⟩
    obtain ⟨_, ⟨B, hBc, rfl⟩, hyB⟩ := (Submodule.mem_sSup_of_directed hne hdir).mp (hle hyS)
    rcases hch.total hA₀ hBc with hAB | hBA
    · exact (Submodule.eq_bot_iff _).mp (disjoint_iff.mp ((hc hBc).2 M (hAB hMA₀))) y ⟨hyM, hyB⟩
    · exact (Submodule.eq_bot_iff _).mp (disjoint_iff.mp ((hc hA₀).2 M hMA₀)) y
        ⟨hyM, sSup_le_sSup (Set.sdiff_subset_sdiff_left hBA) hyB⟩
  have h1 : ∀ i : A, Module.Injective R i.1 := fun i => (hAP i.2).2
  have h2 : Module.Injective R (DirectSum A (fun i : A => i.1)) := bass_papp (fun i : A => i.1)
  let S : Submodule R E := ⨆ i : A, i.1
  let toS : DirectSum A (fun i : A => i.1) →ₗ[R] S :=
    DirectSum.toModule R A S fun i => Submodule.inclusion (le_iSup (fun j : A => j.1) i)
  have htoS_inj : Function.Injective toS := by
    classical
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro a ha
    apply DFinsupp.ext
    intro i
    have hval : (toS a : E) = 0 := congrArg Subtype.val ha
    have hsum : ∑ j ∈ a.support, (a j : E) = 0 := by
      have hcoe : (toS a : E) = DirectSum.toModule R A E (fun j => j.1.subtype) a := by
        refine DirectSum.induction_on a (by simp)
          (fun j z => by simp only [toS]; rfl)
          (fun u v hu hv => by simp only [map_add, Submodule.coe_add, hu, hv])
      rw [hcoe] at hval
      exact (DFinsupp.sumAddHom_apply (fun j : A => j.1.subtype.toAddMonoidHom) a).symm.trans hval
    by_cases his : i ∈ a.support
    · have hmem : (a i : E) ∈ i.1 ⊓ sSup (A \ {i.1}) := by
        refine ⟨(a i).2, ?_⟩
        rw [← Finset.add_sum_erase _ _ his] at hsum
        rw [eq_neg_of_add_eq_zero_left hsum]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
        have hne : j.1 ≠ i.1 := fun h => (Finset.ne_of_mem_erase hj) (Subtype.ext h)
        exact le_sSup (show j.1 ∈ A \ {i.1} from ⟨j.2, hne⟩) (a j).2
      exact Subtype.ext ((Submodule.eq_bot_iff _).mp (disjoint_iff.mp (hAind i.1 i.2)) _ hmem)
    · exact Classical.not_not.mp (mt (DFinsupp.mem_support_toFun a i).mpr his)
  have htoS_surj : Function.Surjective toS := fun ⟨y, hy⟩ => by
    have hle : S ≤ (LinearMap.range toS).map S.subtype := iSup_le fun i z hz =>
      ⟨⟨z, le_iSup (fun j : A => j.1) i hz⟩,
        ⟨DirectSum.of (fun j : A => j.1) i ⟨z, hz⟩, by
          change toS (DirectSum.lof R A (fun j : A => j.1) i ⟨z, hz⟩) = _
          rw [DirectSum.toModule_lof]; rfl⟩, rfl⟩
    obtain ⟨_, ⟨a, rfl⟩, hya⟩ := hle hy
    exact ⟨a, Subtype.ext hya⟩
  let eDS : DirectSum A (fun i : A => i.1) ≃ₗ[R] S :=
    LinearEquiv.ofBijective toS ⟨htoS_inj, htoS_surj⟩
  have hSinj : Module.Injective R S :=
    Module.Baer.injective (Module.Baer.of_equiv eDS (Module.Baer.iff_injective.mpr h2))
  obtain ⟨ret, hret⟩ := hSinj.out S.subtype Subtype.val_injective LinearMap.id
  let C : Submodule R E := LinearMap.ker ret
  have hSC : S ⊓ C = ⊥ := (Submodule.eq_bot_iff _).mpr fun y ⟨hyS, hyC⟩ =>
    congrArg Subtype.val ((hret ⟨y, hyS⟩).symm.trans hyC)
  have hCeq : C = ⊥ := by
    by_contra hCne
    have : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hCne
    have hCinj : Module.Injective R C := by
      let pC : E →ₗ[R] C :=
        { toFun := fun e => ⟨e - (ret e).1, by
            change ret (e - S.subtype (ret e)) = 0
            rw [map_sub, hret (ret e)]; exact sub_self (ret e)⟩
          map_add' := fun a b => Subtype.ext (by simp only [map_add, Submodule.coe_add]; abel)
          map_smul' := fun r a => Subtype.ext (by
            change r • a - (ret (r • a)).1 = r • (a - (ret a).1)
            rw [map_smul, Submodule.coe_smul, smul_sub]) }
      refine Module.Baer.injective fun I f => ?_
      obtain ⟨F, hF⟩ := Module.Baer.iff_injective.mpr (inferInstance : Module.Injective R E)
        I (C.subtype.comp f)
      refine ⟨pC.comp F, fun r hr => Subtype.ext ?_⟩
      change F r - (ret (F r)).1 = (f ⟨r, hr⟩).1
      rw [hF r hr]
      have h0 : ret ((C.subtype.comp f) ⟨r, hr⟩) = 0 := (f ⟨r, hr⟩).2
      rw [h0, Submodule.coe_zero, sub_zero]; rfl
    obtain ⟨I, hI⟩ := associatedPrimes.nonempty R C
    obtain ⟨hIp, x, hIx⟩ := isAssociatedPrime_iff.mp hI
    let pC' : PrimeSpectrum R := ⟨I, hIp⟩
    have hann : (Submodule.span R ({x} : Set C)).annihilator = pC'.asIdeal := by
      ext r
      change r ∈ (Submodule.span R ({x} : Set C)).annihilator ↔ r ∈ I
      rw [hIx, Submodule.mem_annihilator_span_singleton]
      simp [Submodule.mem_colon_singleton]
    obtain ⟨H₀, hH₀ess, hH₀inj⟩ :=
      @exists_injHull_sub R C _ _ _ hCinj (Submodule.span R ({x} : Set C))
    have hH₀pp : IsPrimePrimary R H₀ :=
      primePrimary_of_essential_prime (p := pC') hann hH₀ess hH₀inj
    let H₁ : Submodule R E := H₀.map C.subtype
    let eH : H₀ ≃ₗ[R] H₁ := H₀.equivMapOfInjective C.subtype Subtype.val_injective
    have hH₁pp : IsPrimePrimary R H₁ := by
      obtain ⟨p, hp1, hp2⟩ := hH₀pp
      refine ⟨p, fun y => ?_, fun s hs => ?_⟩
      · obtain ⟨m, hm⟩ := hp1 (eH.symm y)
        exact ⟨m, fun r hr => by simpa using congrArg eH (hm r hr)⟩
      · constructor
        · intro a b h
          exact eH.symm.injective ((hp2 s hs).1 (by simpa using congrArg eH.symm h))
        · intro y
          obtain ⟨z, hz⟩ := (hp2 s hs).2 (eH.symm y)
          exact ⟨eH z, by simpa using congrArg eH hz⟩
    have hH₁inj : Module.Injective R H₁ := by
      refine Module.Baer.injective fun J gJ => ?_
      obtain ⟨G₀, hG₀⟩ := Module.Baer.iff_injective.mpr hH₀inj J (eH.symm.toLinearMap.comp gJ)
      refine ⟨eH.toLinearMap.comp G₀, fun r hr => ?_⟩
      change eH (G₀ r) = gJ ⟨r, hr⟩
      rw [hG₀ r hr]; exact eH.apply_symm_apply _
    have hH₁leC : H₁ ≤ C := by rintro _ ⟨z, _, rfl⟩; exact z.2
    have hH₁ne : H₁ ≠ ⊥ := fun hb => by
      have hxH : (x : E) ∈ H₁ := ⟨x, hH₀ess.1 (Submodule.mem_span_singleton_self x), rfl⟩
      have hx0 : x = 0 := Subtype.ext ((Submodule.eq_bot_iff _).mp hb x.1 hxH)
      exact hIp.ne_top (top_le_iff.mp fun r _ => by
        change r ∈ pC'.asIdeal
        rw [← hann, Submodule.mem_annihilator_span_singleton, hx0, smul_zero])
    have hH₁notA : H₁ ∉ A := fun hmem =>
      hH₁ne (le_bot_iff.mp (hSC ▸ le_inf (le_iSup (fun j : A => j.1) ⟨H₁, hmem⟩) hH₁leC))
    have hind' : SetInd (insert H₁ A) := by
      intro M hM
      rcases Set.mem_insert_iff.mp hM with rfl | hMA
      · rw [Set.insert_sdiff_self_of_notMem hH₁notA, disjoint_iff]
        have hsle : sSup A ≤ S := sSup_le fun N hN => le_iSup (fun j : A => j.1) ⟨N, hN⟩
        exact le_bot_iff.mp (le_trans (inf_le_inf hH₁leC hsle) (by rw [inf_comm, hSC]))
      · have hdiff : insert H₁ A \ {M} = insert H₁ (A \ {M}) := by
          ext N; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun h => Or.inl h) (fun h => Or.inr ⟨h, h2⟩),
            fun h => h.elim (fun h => ⟨Or.inl h, fun hNM => hH₁notA (h ▸ hNM ▸ hMA)⟩)
              (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩)⟩
        rw [hdiff, sSup_insert, disjoint_iff, Submodule.eq_bot_iff]
        intro y ⟨hyM, hyS⟩
        obtain ⟨u, huH, v, hvA, rfl⟩ := Submodule.mem_sup.mp hyS
        have huS : u ∈ S := by
          have hyS' : u + v ∈ S := le_iSup (fun j : A => j.1) ⟨M, hMA⟩ hyM
          have hvS : v ∈ S := sSup_le (fun N hN => le_iSup (fun j : A => j.1) ⟨N, hN.1⟩) hvA
          exact (add_sub_cancel_right u v) ▸ S.sub_mem hyS' hvS
        have hu0 : u = 0 := (Submodule.eq_bot_iff _).mp hSC u ⟨huS, hH₁leC huH⟩
        rw [hu0, zero_add] at hyM ⊢
        exact (Submodule.eq_bot_iff _).mp (disjoint_iff.mp (hAind M hMA)) v ⟨hyM, hvA⟩
    have hsub : A ⊂ insert H₁ A := Set.ssubset_insert hH₁notA
    exact hsub.not_subset (hAmax ⟨Set.insert_subset ⟨hH₁pp, hH₁inj⟩ hAP, hind'⟩ hsub.subset)
  have hStop : S = ⊤ := top_le_iff.mp fun e _ => by
    have hmem : e - (ret e).1 ∈ C := by
      change ret (e - S.subtype (ret e)) = 0
      rw [map_sub, hret (ret e)]; exact sub_self (ret e)
    rw [hCeq] at hmem
    exact (sub_eq_zero.mp hmem : e = (ret e).1) ▸ (ret e).2
  exact ⟨A, fun i => i.1, fun i => (hAP i.2).1,
    ⟨eDS.trans ((LinearEquiv.ofEq S ⊤ hStop).trans Submodule.topEquiv)⟩⟩

/-! ### 3. Flasqueness of `tilde E` for injective `E` and Serre affine vanishing -/

/-- Concrete abelian sheaf `tilde` of an `R`-module on `Spec R`. -/
noncomputable abbrev tildeAbSheaf (R : Type) [CommRing R] (M : ModuleCat.{0} R) :
    Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of R))) AddCommGrpCat.{0} :=
  (SheafOfModules.toSheaf _).obj (AlgebraicGeometry.tilde (R := CommRingCat.of R) M)

noncomputable abbrev tildeAbMap {R : Type} [CommRing R] {M N : ModuleCat.{0} R} (f : M ⟶ N) :
    tildeAbSheaf R M ⟶ tildeAbSheaf R N :=
  (SheafOfModules.toSheaf _).map ((AlgebraicGeometry.tilde.functor (R := CommRingCat.of R)).map f)

lemma prime_mem_open_of_le {R : Type} [CommRing R] {p q : PrimeSpectrum R}
    (hle : p.asIdeal ≤ q.asIdeal) {W : Opens (PrimeSpectrum.Top R)} (hq : q ∈ W) :
    p ∈ W := by
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp W.2.isClosed_compl
  by_contra hp
  have hpZ : I ≤ p.asIdeal := by
    change p ∈ PrimeSpectrum.zeroLocus I; rw [← hI]; exact hp
  have hqZ : q ∈ PrimeSpectrum.zeroLocus I := le_trans hpZ hle
  rw [← hI] at hqZ
  exact hqZ hq

lemma tilde_primePrimary_isFlasque {R : Type} [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M] (hpp : IsPrimePrimary R M) :
    TopCat.Presheaf.IsFlasque (tildeAbSheaf R (ModuleCat.of R M)).obj where
  epi {U V} inc := by
    rw [AddCommGrpCat.epi_iff_surjective]
    obtain ⟨p, hnil, hbij⟩ := hpp
    have hstalk_zero : ∀ q : PrimeSpectrum R, ¬ (p.asIdeal ≤ q.asIdeal) →
        Subsingleton (LocalizedModule q.asIdeal.primeCompl M) := fun q hnotle => by
      obtain ⟨r, hrp, hrq⟩ : ∃ r ∈ p.asIdeal, r ∉ q.asIdeal := by
        by_contra hall
        exact hnotle fun r hrp => Classical.not_not.mp fun hrq => hall ⟨r, hrp, hrq⟩
      refine Subsingleton.intro fun a b => ?_
      induction a using LocalizedModule.induction_on with | h x sx =>
      induction b using LocalizedModule.induction_on with | h y sy =>
      obtain ⟨mx, hmx⟩ := hnil x
      obtain ⟨my, hmy⟩ := hnil y
      refine LocalizedModule.mk_eq.mpr
        ⟨⟨r ^ (mx + my), q.asIdeal.primeCompl.pow_mem hrq (mx + my)⟩, ?_⟩
      change (r ^ (mx + my)) • (sy.1 • x) = (r ^ (mx + my)) • (sx.1 • y)
      rw [smul_comm (r ^ (mx + my)) sy.1, smul_comm (r ^ (mx + my)) sx.1,
        pow_add, mul_smul, mul_smul, hmy r hrp, smul_zero, smul_zero,
        smul_comm (r ^ mx), hmx r hrp, smul_zero, smul_zero]
    have hstalk_bij : ∀ q : PrimeSpectrum R, p.asIdeal ≤ q.asIdeal →
        Function.Bijective (LocalizedModule.mkLinearMap q.asIdeal.primeCompl M) := fun q hle =>
      ⟨fun x y h => by
        obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp h
        simp only [one_smul] at hu
        exact (hbij u.1 fun hup => u.2 (hle hup)).1 hu,
       fun a => by
        induction a using LocalizedModule.induction_on with | h x s =>
        obtain ⟨y, hy⟩ := (hbij s.1 fun hsp => s.2 (hle hsp)).2 x
        exact ⟨y, LocalizedModule.mk_eq.mpr ⟨1, by simp only [one_smul]; exact hy⟩⟩⟩
    intro s
    by_cases hpV : p ∈ V.unop
    · obtain ⟨y, hy⟩ := (hstalk_bij p le_rfl).2 (s.1 ⟨p, hpV⟩)
      let sU : (tildeAbSheaf R (ModuleCat.of R M)).obj.obj U :=
        ⟨fun q => LocalizedModule.mk y 1, fun q =>
          ⟨U.unop, q.2, 𝟙 U.unop, y, 1, fun z => ⟨z.1.isPrime.one_notMem, rfl⟩⟩⟩
      refine ⟨sU, Subtype.ext (funext fun q => ?_)⟩
      by_cases hle : p.asIdeal ≤ q.1.asIdeal
      · obtain ⟨W, hqW, incW, r, t, hval⟩ := s.2 q
        have hpW : p ∈ W := prime_mem_open_of_le hle hqW
        obtain ⟨htp, hsp⟩ := hval ⟨p, hpW⟩
        obtain ⟨htq, hsq⟩ := hval ⟨q.1, hqW⟩
        have hty : t • y = r := by
          apply (hstalk_bij p le_rfl).1
          obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp (hy.trans hsp)
          refine LocalizedModule.mk_eq.mpr ⟨u, ?_⟩
          change u • (1 : p.asIdeal.primeCompl) • (t • y) = u • (1 : p.asIdeal.primeCompl) • r
          rw [one_smul, one_smul]
          have hu' : u • (⟨t, htp⟩ : p.asIdeal.primeCompl) • y = u • (1 : p.asIdeal.primeCompl) • r := hu
          rw [one_smul] at hu'
          exact hu'
        have hsq' : s.1 q = LocalizedModule.mk r ⟨t, htq⟩ := hsq
        change LocalizedModule.mk y 1 = s.1 q
        rw [hsq', ← hty]
        exact LocalizedModule.mk_eq.mpr ⟨1, by simp [Submonoid.smul_def]⟩
      · exact (hstalk_zero q.1 hle).elim _ _
    · refine ⟨0, Subtype.ext (funext fun q => ?_)⟩
      have hnotle : ¬ (p.asIdeal ≤ q.1.asIdeal) := fun hle => hpV (prime_mem_open_of_le hle q.2)
      exact (hstalk_zero q.1 hnotle).elim _ _

lemma tilde_directSum_isFlasque {R : Type} [CommRing R] [IsNoetherianRing R]
    {ι : Type} (H : ι → Type) [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
    (hpp : ∀ i, IsPrimePrimary R (H i)) :
    TopCat.Presheaf.IsFlasque
      (tildeAbSheaf R (ModuleCat.of R (DirectSum ι H))).obj := by
  classical
  have hfl : ∀ i, TopCat.Presheaf.IsFlasque (tildeAbSheaf R (ModuleCat.of R (H i))).obj :=
    fun i => tilde_primePrimary_isFlasque (H i) (hpp i)
  let proj (i : ι) (U : (Opens (Spec (CommRingCat.of R)))ᵒᵖ) :=
    (tildeAbMap (ModuleCat.ofHom (DirectSum.component R ι H i))).hom.app U
  let inj (i : ι) (U : (Opens (Spec (CommRingCat.of R)))ᵒᵖ) :=
    (tildeAbMap (ModuleCat.ofHom (DirectSum.lof R ι H i))).hom.app U
  constructor
  intro U V inc
  rw [AddCommGrpCat.epi_iff_surjective]
  intro s
  have hfin : ∃ K : Finset ι, ∀ i ∉ K, proj i V s = 0 := by
    have hloc : ∀ q : V.unop, ∃ (W : Opens (Spec (CommRingCat.of R)))
        (_ : q.1 ∈ W) (incW : W ⟶ V.unop) (Kq : Finset ι),
          ∀ (z : W) (i : ι), i ∉ Kq → (proj i V s).1 (incW z) = 0 := fun q => by
      obtain ⟨W, hqW, incW, r, t, hval⟩ := s.2 q
      let rDS : DirectSum ι H := r
      refine ⟨W, hqW, incW, DFinsupp.support rDS, fun z i hi => ?_⟩
      have hri : rDS i = 0 := Classical.not_not.mp (mt (DFinsupp.mem_support_toFun rDS i).mpr hi)
      obtain ⟨htz, hsz⟩ := hval z
      have : z.1.asIdeal.IsPrime := z.1.isPrime
      have hsz' : s.1 (incW z) = LocalizedModule.mk r ⟨t, htz⟩ := hsz
      change LocalizedModule.map z.1.asIdeal.primeCompl (DirectSum.component R ι H i)
        (s.1 (incW z)) = 0
      rw [hsz', LocalizedModule.map_mk]
      change LocalizedModule.mk (rDS i) ⟨t, htz⟩ = 0
      rw [hri, LocalizedModule.zero_mk]
    choose W hqW incW Kq hKq using hloc
    have hnoeth : NoetherianSpace (Spec (CommRingCat.of R)) :=
      inferInstanceAs (NoetherianSpace (PrimeSpectrum R))
    have hcomp : IsCompact (V.unop : Set (Spec (CommRingCat.of R))) :=
      NoetherianSpace.isCompact (V.unop : Set (Spec (CommRingCat.of R)))
    obtain ⟨B, hB⟩ := hcomp.elim_finite_subcover
      (fun q : V.unop => (W q : Set (Spec (CommRingCat.of R))))
      (fun q => (W q).2) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hqW ⟨x, hx⟩⟩)
    refine ⟨B.biUnion Kq, fun i hi => Subtype.ext (funext fun z => ?_)⟩
    obtain ⟨q, hqB, hzW⟩ : ∃ q ∈ B, z.1 ∈ W q := by
      have hz := Set.mem_iUnion.mp (hB z.2)
      obtain ⟨q, hz'⟩ := hz
      obtain ⟨hqB, hzW⟩ := Set.mem_iUnion.mp hz'
      exact ⟨q, hqB, hzW⟩
    have hz := hKq q ⟨z.1, hzW⟩ i fun hiq => hi (Finset.mem_biUnion.mpr ⟨q, hqB, hiq⟩)
    exact hz
  obtain ⟨K, hK⟩ := hfin
  have hlift : ∀ i : ι, ∃ ti : (tildeAbSheaf R (ModuleCat.of R (H i))).obj.obj U,
      (tildeAbSheaf R (ModuleCat.of R (H i))).obj.map inc ti = proj i V s := fun i =>
    (AddCommGrpCat.epi_iff_surjective _).mp
      (@TopCat.Presheaf.IsFlasque.epi _ _ _ _ (hfl i) U V inc) (proj i V s)
  choose ti hti using hlift
  refine ⟨∑ i ∈ K, inj i U (ti i), Subtype.ext (funext fun q => ?_)⟩
  have hmap_sum :
      (tildeAbSheaf R (ModuleCat.of R (DirectSum ι H))).obj.map inc
        (∑ i ∈ K, inj i U (ti i)) =
      ∑ i ∈ K, inj i V (proj i V s) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hti i]
    exact ConcreteCategory.congr_hom
      ((tildeAbMap (ModuleCat.ofHom (DirectSum.lof R ι H i))).hom.naturality inc).symm (ti i)
  rw [hmap_sum]
  obtain ⟨W, hqW, incW, r, t, hval⟩ := s.2 q
  obtain ⟨htq, hsq⟩ := hval ⟨q.1, hqW⟩
  have hsum_apply : ∀ B : Finset ι, (∑ i ∈ B, inj i V (proj i V s)).1 q =
      ∑ i ∈ B, (inj i V (proj i V s)).1 q := fun B => by
    induction B using Finset.induction_on with
    | empty => rfl
    | insert a B ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (inj a V (proj a V s)).1 q + (∑ i ∈ B, inj i V (proj i V s)).1 q = _
      rw [ih]
  rw [hsum_apply K]
  have : q.1.asIdeal.IsPrime := q.1.isPrime
  have hsq' : s.1 q = LocalizedModule.mk r ⟨t, htq⟩ := hsq
  have hterm : ∀ i : ι, (inj i V (proj i V s)).1 q =
      LocalizedModule.mk (DirectSum.of H i (r i)) (⟨t, htq⟩ : q.1.asIdeal.primeCompl) := fun i => by
    change LocalizedModule.map q.1.asIdeal.primeCompl (DirectSum.lof R ι H i)
      (LocalizedModule.map q.1.asIdeal.primeCompl (DirectSum.component R ι H i) (s.1 q)) = _
    rw [hsq', LocalizedModule.map_mk, LocalizedModule.map_mk]; rfl
  have hsupp_zero : ∀ i ∉ K, LocalizedModule.mk (DirectSum.of H i (r i))
      (⟨t, htq⟩ : q.1.asIdeal.primeCompl) = 0 := fun i hi => by
    rw [← hterm i, hK i hi, map_zero]; rfl
  have hr_decomp : r = ∑ i ∈ K ∪ r.support, DirectSum.of H i (r i) := by
    apply DFinsupp.ext; intro i
    have hc : (∑ j ∈ K ∪ r.support, DirectSum.of H j (r j)) i =
        ∑ j ∈ K ∪ r.support, (DirectSum.of H j (r j)) i := by
      change DirectSum.component R ι H i _ = _; rw [map_sum]; rfl
    rw [hc]
    by_cases hi : i ∈ K ∪ r.support
    · rw [Finset.sum_eq_single i (fun b _ hb => DirectSum.of_eq_of_ne (β := H) b i _ hb.symm)
        (fun h => absurd hi h), DirectSum.of_eq_same]
    · rw [Finset.sum_eq_zero fun b hb =>
        DirectSum.of_eq_of_ne (β := H) b i _ (fun h => hi (h ▸ hb))]
      exact Classical.not_not.mp fun hne =>
        hi (Finset.mem_union_right K ((DFinsupp.mem_support_toFun r i).mpr hne))
  have hmk_sum : ∀ B : Finset ι,
      LocalizedModule.mk (∑ i ∈ B, DirectSum.of H i (r i)) (⟨t, htq⟩ : q.1.asIdeal.primeCompl) =
      ∑ i ∈ B, LocalizedModule.mk (DirectSum.of H i (r i)) ⟨t, htq⟩ := fun B => by
    induction B using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, LocalizedModule.zero_mk]
    | insert a B ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, LocalizedModule.mk_add_mk]
      exact LocalizedModule.mk_eq.mpr ⟨1, by simp [smul_add, mul_smul]⟩
  change _ = s.1 q
  rw [hsq']
  conv_rhs => rw [hr_decomp, hmk_sum]
  symm
  exact (Finset.sum_subset Finset.subset_union_left fun i _ hiK => hsupp_zero i hiK).symm.trans
    (Finset.sum_congr rfl fun i _ => (hterm i).symm)

lemma tilde_shortExact {R : Type} [CommRing R]
    {A B C : ModuleCat.{0} R} (f : A ⟶ B) (g : B ⟶ C)
    (hf : Function.Injective f.hom) (hg : Function.Surjective g.hom)
    (hex : Function.Exact f.hom g.hom) :
    ∃ hzero : tildeAbMap f ≫ tildeAbMap g = 0,
      (ShortComplex.mk (tildeAbMap f) (tildeAbMap g) hzero).ShortExact := by
  let tf := tildeAbMap f
  let tg := tildeAbMap g
  have hfg : f ≫ g = 0 := ModuleCat.hom_ext (LinearMap.ext fun x => hex.apply_apply_eq_zero x)
  have hzero : tf ≫ tg = 0 := Sheaf.hom_ext (NatTrans.ext (funext fun U =>
    AddCommGrpCat.ext fun s => Subtype.ext (funext fun q => by
      have : q.1.asIdeal.IsPrime := q.1.isPrime
      change LocalizedModule.map q.1.asIdeal.primeCompl g.hom
        (LocalizedModule.map q.1.asIdeal.primeCompl f.hom (s.1 q)) = 0
      induction hsq : s.1 q using LocalizedModule.induction_on with
      | h a t =>
        rw [LocalizedModule.map_mk, LocalizedModule.map_mk, hex.apply_apply_eq_zero,
          LocalizedModule.zero_mk])))
  refine ⟨hzero, ?_⟩
  have hmono : Mono tf := by
    refine ⟨fun {Z} u v huv => Sheaf.hom_ext (NatTrans.ext (funext fun U =>
      AddCommGrpCat.ext fun z => Subtype.ext (funext fun q => ?_)))⟩
    have : q.1.asIdeal.IsPrime := q.1.isPrime
    have hq : LocalizedModule.map q.1.asIdeal.primeCompl f.hom ((u.hom.app U z).1 q) =
        LocalizedModule.map q.1.asIdeal.primeCompl f.hom ((v.hom.app U z).1 q) :=
      congrFun (congrArg Subtype.val (ConcreteCategory.congr_hom
        (congrArg (fun h => h.hom.app U) huv) z)) q
    exact LocalizedModule.map_injective q.1.asIdeal.primeCompl f.hom hf hq
  have hlsurj : Presheaf.IsLocallySurjective
      (Opens.grothendieckTopology (Spec (CommRingCat.of R))) tg.hom := by
    refine (TopCat.Presheaf.isLocallySurjective_iff tg.hom).mpr fun U s x hx => ?_
    obtain ⟨W, hxW, incW, c, t, hval⟩ := s.2 ⟨x, hx⟩
    obtain ⟨b, rfl⟩ := hg c
    obtain ⟨htx, _⟩ := hval ⟨x, hxW⟩
    let W' : Opens (Spec (CommRingCat.of R)) := W ⊓ PrimeSpectrum.basicOpen t
    let sb : (tildeAbSheaf R B).obj.obj (op W') :=
      ⟨fun z => LocalizedModule.mk b ⟨t, z.2.2⟩, fun z =>
        ⟨W', z.2, 𝟙 W', b, t, fun w => ⟨w.2.2, rfl⟩⟩⟩
    refine ⟨W', le_trans inf_le_left incW.le, ⟨sb, Subtype.ext (funext fun z => ?_)⟩, ⟨hxW, htx⟩⟩
    have : z.1.asIdeal.IsPrime := z.1.isPrime
    change LocalizedModule.map z.1.asIdeal.primeCompl g.hom (LocalizedModule.mk b ⟨t, z.2.2⟩) = _
    rw [LocalizedModule.map_mk]
    exact (hval ⟨z.1, z.2.1⟩).2.symm
  have hepi : Epi tg := Sheaf.epi_of_isLocallySurjective tg
  refine { exact := (ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero _).mpr ?_,
           mono_f := hmono, epi_g := hepi }
  let imMap : kernel tg ⟶ cokernel tf := kernel.ι tg ≫ cokernel.π tf
  refine Sheaf.hom_ext (NatTrans.ext (funext fun U => AddCommGrpCat.ext fun x => ?_))
  have hfloc : ∀ q : U.unop,
      ∃ (W : Opens (Spec (CommRingCat.of R))) (_ : q.1 ∈ W) (incW : W ⟶ U.unop),
        (cokernel tf).obj.map incW.op (imMap.hom.app U x) = 0 := fun q => by
    let s : (tildeAbSheaf R B).obj.obj U := (kernel.ι tg).hom.app U x
    have hs : tg.hom.app U s = 0 :=
      ConcreteCategory.congr_hom (congrArg (fun h => h.hom.app U) (kernel.condition tg)) x
    obtain ⟨W, hqW, incW, b, t, hval⟩ := s.2 q
    obtain ⟨htq, hsq⟩ := hval ⟨q.1, hqW⟩
    have : q.1.asIdeal.IsPrime := q.1.isPrime
    have hsq' : s.1 q = LocalizedModule.mk b ⟨t, htq⟩ := hsq
    have hgb0 : LocalizedModule.mk (g.hom b) (⟨t, htq⟩ : q.1.asIdeal.primeCompl) = 0 := by
      have h0 : LocalizedModule.map q.1.asIdeal.primeCompl g.hom (s.1 q) = 0 :=
        congrFun (congrArg Subtype.val hs) q
      rw [hsq', LocalizedModule.map_mk] at h0
      exact h0
    obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp (hgb0.trans (LocalizedModule.zero_mk 1).symm)
    have hu0 : g.hom (u.1 • b) = 0 := by
      rw [map_smul]
      have hu' : u • (1 : q.1.asIdeal.primeCompl) • g.hom b =
          u • (⟨t, htq⟩ : q.1.asIdeal.primeCompl) • (0 : C) := hu
      rw [one_smul, smul_zero, smul_zero] at hu'
      exact hu'
    obtain ⟨a, ha⟩ := (hex (u.1 • b)).mp hu0
    let W' : Opens (Spec (CommRingCat.of R)) := W ⊓ PrimeSpectrum.basicOpen (u.1 * t)
    have hqW' : q.1 ∈ W' := ⟨hqW, q.1.asIdeal.primeCompl.mul_mem u.2 htq⟩
    let incW' : W' ⟶ U.unop := homOfLE inf_le_left ≫ incW
    let sa : (tildeAbSheaf R A).obj.obj (op W') :=
      ⟨fun z => LocalizedModule.mk a ⟨u.1 * t, z.2.2⟩, fun z =>
        ⟨W', z.2, 𝟙 W', a, u.1 * t, fun w => ⟨w.2.2, rfl⟩⟩⟩
    have hsa : tf.hom.app (op W') sa = (tildeAbSheaf R B).obj.map incW'.op s :=
      Subtype.ext (funext fun z => by
        have : z.1.asIdeal.IsPrime := z.1.isPrime
        obtain ⟨htz, hsz⟩ := hval ⟨z.1, z.2.1⟩
        have hsz' : s.1 (incW' z) = LocalizedModule.mk b ⟨t, htz⟩ := hsz
        change LocalizedModule.map z.1.asIdeal.primeCompl f.hom
          (LocalizedModule.mk a ⟨u.1 * t, z.2.2⟩) = s.1 (incW' z)
        rw [LocalizedModule.map_mk, ha, hsz']
        exact LocalizedModule.mk_eq.mpr ⟨1, by simp only [Submonoid.smul_def, one_smul, mul_smul]; exact smul_comm t u.1 b⟩)
    refine ⟨W', hqW', incW', ?_⟩
    refine (ConcreteCategory.congr_hom (imMap.hom.naturality incW'.op) x).symm.trans ?_
    change (cokernel.π tf).hom.app (op W') ((kernel.ι tg).hom.app (op W') ((kernel tg).obj.map incW'.op x)) = 0
    rw [show (kernel.ι tg).hom.app (op W') ((kernel tg).obj.map incW'.op x) =
      (tildeAbSheaf R B).obj.map incW'.op s from
        ConcreteCategory.congr_hom ((kernel.ι tg).hom.naturality incW'.op) x]
    rw [← hsa]
    exact ConcreteCategory.congr_hom
      (congrArg (fun h => h.hom.app (op W')) (cokernel.condition tf)) sa
  choose W hqW incW hW0 using hfloc
  have hsup : U.unop ≤ iSup W := fun z hz => Opens.mem_iSup.mpr ⟨⟨z, hz⟩, hqW ⟨z, hz⟩⟩
  refine TopCat.Sheaf.eq_of_locally_eq'
    (⟨(cokernel tf).obj, (cokernel tf).property⟩ : TopCat.Sheaf AddCommGrpCat.{0} _)
    W U.unop (fun q => incW q) hsup (imMap.hom.app U x) 0 fun q => ?_
  rw [map_zero]; exact hW0 q

lemma tilde_injective_H_succ_zero (R : Type) [CommRing R] [IsNoetherianRing R]
    (E : ModuleCat.{0} R) [Injective E] (n : ℕ) :
    Subsingleton (Sheaf.H (tildeAbSheaf R E) (n + 1)) := by
  have : Module.Injective R E := Module.injective_module_of_injective_object R E
  obtain ⟨ι, H, hpp, ⟨e⟩⟩ := matlis_decomposition R E
  have : TopCat.Presheaf.IsFlasque
      (tildeAbSheaf R (ModuleCat.of R (DirectSum ι fun i => H i))).obj :=
    tilde_directSum_isFlasque (fun i => H i) hpp
  let iso : tildeAbSheaf R E ≅
      tildeAbSheaf R (ModuleCat.of R (DirectSum ι fun i => H i)) :=
    (AlgebraicGeometry.tilde.functor (R := CommRingCat.of R) ⋙ SheafOfModules.toSheaf _).mapIso
      e.symm.toModuleIso
  exact H_succ_zero_of_iso iso (n + 1) (flasque_H_succ_zero _ n)

/-- Serre's affine vanishing theorem: `H^{n+1}(Spec R, tilde M) = 0` for every Noetherian
commutative ring `R` and every `R`-module `M`. -/
theorem serre_affine_vanishing (R : Type) [CommRing R] [IsNoetherianRing R] (n : ℕ) :
    ∀ (M : ModuleCat.{0} R), Subsingleton (Sheaf.H (tildeAbSheaf R M) (n + 1)) := by
  induction n with
  | zero =>
    intro M
    let E : ModuleCat.{0} R := Injective.under M
    let f : M ⟶ E := Injective.ι M
    let g : E ⟶ cokernel f := cokernel.π f
    have hf : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).mp inferInstance
    have hg : Function.Surjective g.hom := (ModuleCat.epi_iff_surjective g).mp inferInstance
    have hex : Function.Exact f.hom g.hom :=
      LinearMap.exact_iff.mpr
        ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp (ShortComplex.exact_cokernel f)).symm
    obtain ⟨_, hS⟩ := tilde_shortExact f g hf hg hex
    have hsurj_top : Function.Surjective ((tildeAbMap g).hom.app (op ⊤)) := fun s => by
      have : IsIso (AlgebraicGeometry.tilde.toOpen (R := CommRingCat.of R) (cokernel f) ⊤) :=
        AlgebraicGeometry.tilde.isIso_toOpen_top (R := CommRingCat.of R) (M := cokernel f)
      obtain ⟨c, hc⟩ :=
        (ConcreteCategory.bijective_of_isIso
          (AlgebraicGeometry.tilde.toOpen (R := CommRingCat.of R) (cokernel f) ⊤)).2 s
      obtain ⟨b, rfl⟩ := hg c
      refine ⟨AlgebraicGeometry.tilde.toOpen (R := CommRingCat.of R) E ⊤ b, ?_⟩
      refine Eq.trans ?_ hc
      exact Subtype.ext (funext fun q => by
        have : q.1.asIdeal.IsPrime := q.1.isPrime
        change LocalizedModule.map q.1.asIdeal.primeCompl g.hom (LocalizedModule.mk b 1) =
          LocalizedModule.mk (g.hom b) 1
        rw [LocalizedModule.map_mk])
    have hsubE : Subsingleton (Abelian.Ext (freeYoneda _ ⊤) (tildeAbSheaf R E) 1) :=
      have : Subsingleton (Sheaf.H (tildeAbSheaf R E) 1) := tilde_injective_H_succ_zero R E 0
      (H'TopEquiv (tildeAbSheaf R E) 1).injective.subsingleton
    have hM : Subsingleton ((tildeAbSheaf R M).H' 1 ⊤) :=
      ext_one_zero_of_shortExact hS ⊤ hsurj_top hsubE
    exact (H'TopEquiv (tildeAbSheaf R M) 1).symm.injective.subsingleton
  | succ m ih =>
    intro M
    let E : ModuleCat.{0} R := Injective.under M
    let f : M ⟶ E := Injective.ι M
    let g : E ⟶ cokernel f := cokernel.π f
    have hf : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).mp inferInstance
    have hg : Function.Surjective g.hom := (ModuleCat.epi_iff_surjective g).mp inferInstance
    have hex : Function.Exact f.hom g.hom :=
      LinearMap.exact_iff.mpr
        ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp (ShortComplex.exact_cokernel f)).symm
    obtain ⟨_, hS⟩ := tilde_shortExact f g hf hg hex
    have hsubE : Subsingleton (Abelian.Ext (freeYoneda _ ⊤) (tildeAbSheaf R E) (m + 2)) :=
      have : Subsingleton (Sheaf.H (tildeAbSheaf R E) (m + 2)) :=
        tilde_injective_H_succ_zero R E (m + 1)
      (H'TopEquiv (tildeAbSheaf R E) (m + 2)).injective.subsingleton
    have hsubQ :
        Subsingleton (Abelian.Ext (freeYoneda _ ⊤) (tildeAbSheaf R (cokernel f)) (m + 1)) :=
      have : Subsingleton (Sheaf.H (tildeAbSheaf R (cokernel f)) (m + 1)) := ih (cokernel f)
      (H'TopEquiv (tildeAbSheaf R (cokernel f)) (m + 1)).injective.subsingleton
    have hM : Subsingleton ((tildeAbSheaf R M).H' (m + 2) ⊤) :=
      ext_succ_zero_of_shortExact hS ⊤ m hsubQ hsubE
    exact (H'TopEquiv (tildeAbSheaf R M) (m + 2)).symm.injective.subsingleton

noncomputable def openPullbackAbSheaf {Y X : TopCat.{0}} {f : Y ⟶ X}
    (hf : Topology.IsOpenEmbedding f) :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} ⥤
      Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0} where
  obj F :=
    { obj := hf.isOpenMap.functor.op ⋙ F.obj
      property := TopCat.Presheaf.isSheaf_of_isOpenEmbedding hf F.property }
  map φ := { hom := Functor.whiskerLeft hf.isOpenMap.functor.op φ.hom }

local instance openPullback_preservesZero {Y X : TopCat.{0}} {f : Y ⟶ X}
    (hf : Topology.IsOpenEmbedding f) :
    (openPullbackAbSheaf hf).PreservesZeroMorphisms where
  map_zero _ _ := Sheaf.hom_ext (NatTrans.ext (funext fun _ => rfl))

lemma openPullback_isFlasque {Y X : TopCat.{0}} {f : Y ⟶ X} (hf : Topology.IsOpenEmbedding f)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    [TopCat.Presheaf.IsFlasque F.obj] :
    TopCat.Presheaf.IsFlasque ((openPullbackAbSheaf hf).obj F).obj where
  epi {_ _} inc := TopCat.Presheaf.IsFlasque.epi (hf.isOpenMap.functor.map inc.unop).op

lemma openPullback_shortExact {Y X : TopCat.{0}} {f : Y ⟶ X} (hf : Topology.IsOpenEmbedding f)
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})}
    (hS : S.ShortExact) :
    (S.map (openPullbackAbSheaf hf)).ShortExact := by
  have : Mono S.f := hS.mono_f
  have : Epi S.g := hS.epi_g
  have hmono_app : ∀ W : (Opens X)ᵒᵖ, Function.Injective (S.f.hom.app W) := fun W =>
    (AddCommGrpCat.mono_iff_injective _).mp
      (show Mono (((sheafToPresheaf _ _).map S.f).app W) from inferInstance)
  have hmono : Mono ((openPullbackAbSheaf hf).map S.f) :=
    ⟨fun {Z} u v huv => Sheaf.hom_ext (NatTrans.ext (funext fun V => AddCommGrpCat.ext fun z =>
      hmono_app (op (hf.isOpenMap.functor.obj V.unop))
        (ConcreteCategory.congr_hom (congrArg (fun h => h.hom.app V) huv) z)))⟩
  have hlsg : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) S.g.hom :=
    (Sheaf.isLocallySurjective_iff_epi' (φ := S.g)).mpr hS.epi_g
  have hlsg' : Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y)
      ((openPullbackAbSheaf hf).map S.g).hom := by
    refine (TopCat.Presheaf.isLocallySurjective_iff _).mpr fun V s y hy => ?_
    obtain ⟨W, incW, ⟨b, hb⟩, hfyW⟩ :=
      (TopCat.Presheaf.isLocallySurjective_iff S.g.hom).mp hlsg
        (hf.isOpenMap.functor.obj V) s (f y) ⟨y, hy, rfl⟩
    let W₀ : Opens Y := ⟨f ⁻¹' (W : Set X), W.2.preimage f.hom.continuous⟩
    have hW : hf.isOpenMap.functor.obj W₀ = W := Opens.ext (Set.image_preimage_eq_iff.mpr
      (le_trans incW (Set.image_subset_range f _)))
    have hle : W₀ ≤ V := fun z hz => hf.injective.mem_set_image.mp (incW hz)
    refine ⟨W₀, hle, ⟨S.X₂.obj.map (eqToHom hW).op b, ?_⟩, hfyW⟩
    have hnat := ConcreteCategory.congr_hom (S.g.hom.naturality (eqToHom hW).op) b
    change S.g.hom.app (op (hf.isOpenMap.functor.obj W₀)) (S.X₂.obj.map (eqToHom hW).op b) =
      S.X₃.obj.map (hf.isOpenMap.functor.map (homOfLE hle)).op s
    refine hnat.trans ?_
    change S.X₃.obj.map (eqToHom hW).op (S.g.hom.app (op W) b) = _
    rw [hb]
    let s0 : S.X₃.obj.obj (op (hf.isOpenMap.functor.obj V)) := s
    change S.X₃.obj.map (eqToHom hW).op (S.X₃.obj.map (homOfLE incW).op s0) = S.X₃.obj.map _ s0
    rw [← Functor.map_comp_apply, ← op_comp]; rfl
  have hepi : Epi ((openPullbackAbSheaf hf).map S.g) :=
    Sheaf.epi_of_isLocallySurjective ((openPullbackAbSheaf hf).map S.g)
  have hexact_loc : ∀ (W : Opens X) (b : S.X₂.obj.obj (op W)),
      S.g.hom.app (op W) b = 0 → ∀ x : W, ∃ (W' : Opens X) (_ : x.1 ∈ W') (inc : W' ⟶ W)
        (a : S.X₁.obj.obj (op W')), S.f.hom.app (op W') a = S.X₂.obj.map inc.op b := by
    intro W b hb x
    let K := S.cycles
    let liftK : freeYoneda X W ⟶ K :=
      S.liftCycles ((freeYonedaHomEquiv W S.X₂).symm b) (by
        apply (freeYonedaHomEquiv W S.X₃).injective
        rw [freeYonedaHomEquiv_naturality_right, AddEquiv.apply_symm_apply, hb, map_zero])
    let c : K.obj.obj (op W) := freeYonedaHomEquiv W K liftK
    have hc : S.iCycles.hom.app (op W) c = b := by
      change S.iCycles.hom.app (op W) (freeYonedaHomEquiv W K liftK) = b
      rw [← freeYonedaHomEquiv_naturality_right, S.liftCycles_i, AddEquiv.apply_symm_apply]
    let toK : S.X₁ ⟶ K := S.toCycles
    have hepi_toK : Epi toK := hS.exact.epi_toCycles
    have hlstoK : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) toK.hom :=
      (Sheaf.isLocallySurjective_iff_epi' (φ := toK)).mpr hepi_toK
    obtain ⟨W', inc', ⟨a, ha⟩, hxW'⟩ :=
      (TopCat.Presheaf.isLocallySurjective_iff toK.hom).mp hlstoK W c x.1 x.2
    refine ⟨W', hxW', homOfLE inc', a, ?_⟩
    have hfac : toK ≫ S.iCycles = S.f := S.toCycles_i
    rw [← hfac]
    change S.iCycles.hom.app (op W') (toK.hom.app (op W') a) = _
    rw [ha]
    have hnat := ConcreteCategory.congr_hom (S.iCycles.hom.naturality (homOfLE inc').op) c
    exact hnat.trans (congrArg (S.X₂.obj.map (homOfLE inc').op) hc)
  let S' := S.map (openPullbackAbSheaf hf)
  have hex_sec : ∀ (V : (Opens Y)ᵒᵖ) (b : S'.X₂.obj.obj V),
      S'.g.hom.app V b = 0 → ∃ a : S'.X₁.obj.obj V, S'.f.hom.app V a = b := fun V b hb => by
    have hloc : ∀ y : V.unop, ∃ (W₀ : Opens Y) (_ : y.1 ∈ W₀) (inc : W₀ ⟶ V.unop)
        (a : S'.X₁.obj.obj (op W₀)),
        S'.f.hom.app (op W₀) a = S'.X₂.obj.map inc.op b := fun y => by
      obtain ⟨W', hfy, inc', a, ha⟩ := hexact_loc _ b hb ⟨f y.1, y.1, y.2, rfl⟩
      let W₀ : Opens Y := ⟨f ⁻¹' (W' : Set X), W'.2.preimage f.hom.continuous⟩
      have hW : hf.isOpenMap.functor.obj W₀ = W' :=
        Opens.ext (Set.image_preimage_eq_iff.mpr
          (le_trans inc'.le (Set.image_subset_range f _)))
      have hle : W₀ ≤ V.unop := fun w hw => hf.injective.mem_set_image.mp (inc'.le hw)
      refine ⟨W₀, hfy, homOfLE hle, S.X₁.obj.map (eqToHom hW).op a, ?_⟩
      have hnat := ConcreteCategory.congr_hom (S.f.hom.naturality (eqToHom hW).op) a
      refine hnat.trans ?_
      change S.X₂.obj.map (eqToHom hW).op (S.f.hom.app (op W') a) = _
      rw [ha]
      let b0 : S.X₂.obj.obj (op (hf.isOpenMap.functor.obj V.unop)) := b
      change S.X₂.obj.map (eqToHom hW).op (S.X₂.obj.map inc'.op b0) = S.X₂.obj.map _ b0
      rw [← Functor.map_comp_apply, ← op_comp]; rfl
    choose W₀ hyW inc a ha using hloc
    have hcomp : TopCat.Presheaf.IsCompatible S'.X₁.obj W₀ a := fun y₁ y₂ => by
      apply hmono_app (op (hf.isOpenMap.functor.obj (W₀ y₁ ⊓ W₀ y₂)))
      have h1 := ConcreteCategory.congr_hom
        (S'.f.hom.naturality (homOfLE (inf_le_left : W₀ y₁ ⊓ W₀ y₂ ≤ W₀ y₁)).op) (a y₁)
      have h2 := ConcreteCategory.congr_hom
        (S'.f.hom.naturality (homOfLE (inf_le_right : W₀ y₁ ⊓ W₀ y₂ ≤ W₀ y₂)).op) (a y₂)
      refine h1.trans (Eq.trans ?_ h2.symm)
      change S'.X₂.obj.map (homOfLE inf_le_left).op (S'.f.hom.app (op (W₀ y₁)) (a y₁)) =
        S'.X₂.obj.map (homOfLE inf_le_right).op (S'.f.hom.app (op (W₀ y₂)) (a y₂))
      rw [ha y₁, ha y₂, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
      rfl
    have hsup : V.unop ≤ ⨆ y : V.unop, W₀ y := fun w hw =>
      Opens.mem_iSup.mpr ⟨⟨w, hw⟩, hyW ⟨w, hw⟩⟩
    obtain ⟨t, ht, _⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨S'.X₁.obj, S'.X₁.property⟩ W₀ V.unop
      (fun y => inc y) hsup a hcomp
    refine ⟨t, ?_⟩
    exact (TopCat.Sheaf.existsUnique_gluing' ⟨S'.X₂.obj, S'.X₂.property⟩ W₀ V.unop
      (fun y => inc y) hsup (fun y => S'.X₂.obj.map (inc y).op b)
      (fun y₁ y₂ => by
        change S'.X₂.obj.map _ (S'.X₂.obj.map _ b) = S'.X₂.obj.map _ (S'.X₂.obj.map _ b)
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]; rfl)).unique
      (fun y => by
        have hn := ConcreteCategory.congr_hom (S'.f.hom.naturality (inc y).op) t
        exact hn.symm.trans ((congrArg (S'.f.hom.app (op (W₀ y))) (ht y)).trans (ha y)))
      (fun _ => rfl)
  have hlift : ∀ {Z₀ : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}}
      (fι : Z₀ ⟶ S'.X₂), fι ≫ S'.g = 0 →
      ∃ l : Z₀ ⟶ S'.X₁, l ≫ S'.f = fι := fun {Z₀} fι hcond => by
    have hsec : ∀ (V : (Opens Y)ᵒᵖ) (z : Z₀.obj.obj V),
        ∃ a : S'.X₁.obj.obj V, S'.f.hom.app V a = fι.hom.app V z := fun V z =>
      hex_sec V (fι.hom.app V z)
        (ConcreteCategory.congr_hom (congrArg (fun h => h.hom.app V) hcond) z)
    refine ⟨{ hom :=
      { app := fun V => AddCommGrpCat.ofHom
          { toFun := fun z => Classical.choose (hsec V z)
            map_zero' := hmono_app _ ((Classical.choose_spec (hsec V 0)).trans
              (by rw [map_zero, map_zero]; rfl))
            map_add' := fun z₁ z₂ => hmono_app _
              ((Classical.choose_spec (hsec V (z₁ + z₂))).trans
                (by
                  rw [map_add, map_add]
                  exact (congrArg₂ (· + ·) (Classical.choose_spec (hsec V z₁))
                    (Classical.choose_spec (hsec V z₂))).symm)) }
        naturality := fun {V₁ V₂} g => AddCommGrpCat.ext fun z => hmono_app _ (by
          change S'.f.hom.app V₂ (Classical.choose (hsec V₂ (Z₀.obj.map g z))) =
            S'.f.hom.app V₂ (S'.X₁.obj.map g (Classical.choose (hsec V₁ z)))
          rw [Classical.choose_spec (hsec V₂ _)]
          have hn1 := ConcreteCategory.congr_hom (fι.hom.naturality g) z
          have hn2 := ConcreteCategory.congr_hom (S'.f.hom.naturality g)
            (Classical.choose (hsec V₁ z))
          refine hn1.trans (Eq.trans ?_ hn2.symm)
          exact congrArg (S'.X₂.obj.map g) (Classical.choose_spec (hsec V₁ z)).symm) } },
      Sheaf.hom_ext (NatTrans.ext (funext fun V => AddCommGrpCat.ext fun z =>
        Classical.choose_spec (hsec V z)))⟩
  have hex' : S'.Exact := ShortComplex.exact_of_f_is_kernel S'
    (KernelFork.IsLimit.ofι S'.f S'.zero
      (fun fι hcond => Classical.choose (hlift fι hcond))
      (fun fι hcond => Classical.choose_spec (hlift fι hcond))
      (fun fι hcond m hm => hmono.right_cancellation _ _
        (hm.trans (Classical.choose_spec (hlift fι hcond)).symm)))
  exact { mono_f := hmono, epi_g := hepi, exact := hex' }

lemma openPullback_H'_succ_zero {Y X : TopCat.{0}} {f : Y ⟶ X}
    (hf : Topology.IsOpenEmbedding f) (U : Opens X)
    (hU : hf.isOpenMap.functor.obj (⊤ : Opens Y) = U) :
    ∀ (n : ℕ) (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}),
      (∀ k : ℕ, Subsingleton (Sheaf.H ((openPullbackAbSheaf hf).obj F) (k + 1))) →
      Subsingleton (F.H' (n + 1) U)
  | 0, F, hvan => by
    let I : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} := Injective.under F
    let ι : F ⟶ I := Injective.ι F
    have hS : (ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)).ShortExact :=
      { exact := ShortComplex.exact_cokernel ι }
    have hflI : TopCat.Presheaf.IsFlasque I.obj := injective_isFlasque I
    have hS' := openPullback_shortExact hf hS
    have hsurj_top : Function.Surjective
        (((openPullbackAbSheaf hf).map (cokernel.π ι)).hom.app (op (⊤ : Opens Y))) := fun s => by
      let φ : freeYoneda Y ⊤ ⟶ ((openPullbackAbSheaf hf).obj (cokernel ι)) :=
        (freeYonedaHomEquiv (⊤ : Opens Y) _).symm s
      have h0 : (Abelian.Ext.mk₀ φ).comp hS'.extClass (zero_add 1) = 0 :=
        have : Subsingleton (Sheaf.H ((openPullbackAbSheaf hf).obj F) 1) := hvan 0
        ((H'TopEquiv ((openPullbackAbSheaf hf).obj F) 1).injective.subsingleton).elim _ _
      obtain ⟨w, hw⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS' (Abelian.Ext.mk₀ φ) (zero_add 1) h0
      let w0 : freeYoneda Y ⊤ ⟶ (openPullbackAbSheaf hf).obj I := Abelian.Ext.homEquiv₀ w
      refine ⟨freeYonedaHomEquiv (⊤ : Opens Y) _ w0, ?_⟩
      rw [← freeYonedaHomEquiv_naturality_right]
      have hweq : w0 ≫ (openPullbackAbSheaf hf).map (cokernel.π ι) = φ :=
        (Abelian.Ext.mk₀_bijective _ _).1 (by
          rw [← Abelian.Ext.mk₀_comp_mk₀]
          exact (congrArg (fun z : Abelian.Ext _ ((openPullbackAbSheaf hf).obj I) 0 =>
            z.comp (Abelian.Ext.mk₀ ((openPullbackAbSheaf hf).map (cokernel.π ι))) (add_zero 0))
              (Abelian.Ext.mk₀_homEquiv₀_apply w)).trans hw)
      rw [hweq, AddEquiv.apply_symm_apply]
    have hsurjU : Function.Surjective ((cokernel.π ι).hom.app (op U)) := fun s => by
      obtain ⟨b, hb⟩ := hsurj_top ((cokernel ι).obj.map (eqToHom hU).op s)
      refine ⟨I.obj.map (eqToHom hU.symm).op b, ?_⟩
      have hn := ConcreteCategory.congr_hom ((cokernel.π ι).hom.naturality (eqToHom hU.symm).op) b
      refine hn.trans ?_
      change (cokernel ι).obj.map (eqToHom hU.symm).op
        (((openPullbackAbSheaf hf).map (cokernel.π ι)).hom.app (op ⊤) b) = s
      rw [hb, ← Functor.map_comp_apply, ← op_comp, eqToHom_trans, eqToHom_refl,
        op_id, (cokernel ι).obj.map_id]; rfl
    exact ext_one_zero_of_shortExact hS U hsurjU (flasque_H'_succ_zero 0 I U)
  | m + 1, F, hvan => by
    let I : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} := Injective.under F
    let ι : F ⟶ I := Injective.ι F
    have hS : (ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)).ShortExact :=
      { exact := ShortComplex.exact_cokernel ι }
    have hflI : TopCat.Presheaf.IsFlasque I.obj := injective_isFlasque I
    have hflI' : TopCat.Presheaf.IsFlasque ((openPullbackAbSheaf hf).obj I).obj :=
      openPullback_isFlasque hf I
    have hS' := openPullback_shortExact hf hS
    have hvanQ : ∀ k : ℕ,
        Subsingleton (Sheaf.H ((openPullbackAbSheaf hf).obj (cokernel ι)) (k + 1)) := fun k => by
      have hI' : Subsingleton (((openPullbackAbSheaf hf).obj I).H' (k + 1) ⊤) :=
        flasque_H'_succ_zero k ((openPullbackAbSheaf hf).obj I) ⊤
      have hF' : Subsingleton (((openPullbackAbSheaf hf).obj F).H' (k + 2) ⊤) :=
        have : Subsingleton (Sheaf.H ((openPullbackAbSheaf hf).obj F) (k + 2)) := hvan (k + 1)
        (H'TopEquiv ((openPullbackAbSheaf hf).obj F) (k + 2)).injective.subsingleton
      have hQ' : Subsingleton (((openPullbackAbSheaf hf).obj (cokernel ι)).H' (k + 1) ⊤) :=
        Subsingleton.intro fun x y => sub_eq_zero.mp (by
          have h0 : (x - y).comp hS'.extClass (by omega : (k + 1) + 1 = k + 2) = 0 := hF'.elim _ _
          obtain ⟨w, hw⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS' (x - y) rfl h0
          rw [← hw, hI'.elim w 0]
          exact @Abelian.Ext.zero_comp _ _ _ _ _ _ _ _ _ (Abelian.Ext.mk₀ _) _ (add_zero (k + 1)))
      exact (H'TopEquiv ((openPullbackAbSheaf hf).obj (cokernel ι)) (k + 1)).symm.injective.subsingleton
    exact ext_succ_zero_of_shortExact hS U m
      (openPullback_H'_succ_zero hf U hU m (cokernel ι) hvanQ)
      (flasque_H'_succ_zero (m + 1) I U)

theorem open_affine_H'_succ_zero {X : TopCat.{0}} (U : Opens X)
    (R : Type) [CommRing R] [IsNoetherianRing R] (M : ModuleCat.{0} R)
    (f : (Spec (CommRingCat.of R)).toTopCat ⟶ X) (hf : Topology.IsOpenEmbedding f)
    (hU : hf.isOpenMap.functor.obj (⊤ : Opens (Spec (CommRingCat.of R)).toTopCat) = U)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (e : (openPullbackAbSheaf hf).obj F ≅ tildeAbSheaf R M) (n : ℕ) :
    Subsingleton (F.H' (n + 1) U) :=
  openPullback_H'_succ_zero hf U hU n F fun k =>
    H_succ_zero_of_iso e (k + 1) (serre_affine_vanishing R k M)

/-! ### 1. Naturality of Mayer-Vietoris connecting homomorphism `δ` and exactness helpers -/

lemma mv_exact_toBiprod_fromBiprod {X : TopCat.{0}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (U V : Opens X) (n : ℕ) :
    (ShortComplex.mk
      ((Opens.mayerVietorisSquare U V).toBiprod F n)
      ((Opens.mayerVietorisSquare U V).fromBiprod F n)
      ((Opens.mayerVietorisSquare U V).toBiprod_fromBiprod F n)).Exact :=
  ((Opens.mayerVietorisSquare U V).sequence_exact F n (n + 1) rfl).exact 0

lemma mv_exact_fromBiprod_δ {X : TopCat.{0}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (U V : Opens X) (n : ℕ) :
    (ShortComplex.mk
      ((Opens.mayerVietorisSquare U V).fromBiprod F n)
      ((Opens.mayerVietorisSquare U V).δ F n (n + 1) rfl)
      ((Opens.mayerVietorisSquare U V).fromBiprod_δ F n (n + 1) rfl)).Exact :=
  ((Opens.mayerVietorisSquare U V).sequence_exact F n (n + 1) rfl).exact 1

lemma mv_exact_δ_toBiprod {X : TopCat.{0}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (U V : Opens X) (n : ℕ) :
    (ShortComplex.mk
      ((Opens.mayerVietorisSquare U V).δ F n (n + 1) rfl)
      ((Opens.mayerVietorisSquare U V).toBiprod F (n + 1))
      ((Opens.mayerVietorisSquare U V).δ_toBiprod F n (n + 1) rfl)).Exact :=
  ((Opens.mayerVietorisSquare U V).sequence_exact F n (n + 1) rfl).exact 2

lemma mv_δ_natural {X : TopCat.{0}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    {U U' V V' : Opens X} (hU : U' ≤ U) (hV : V' ≤ V) (n : ℕ) :
    (Opens.mayerVietorisSquare U V).δ F n (n + 1) rfl ≫
        (F.cohomologyPresheaf (n + 1)).map (homOfLE (sup_le_sup hU hV)).op =
      (F.cohomologyPresheaf n).map (homOfLE (inf_le_inf hU hV)).op ≫
        (Opens.mayerVietorisSquare U' V').δ F n (n + 1) rfl := by
  let S := Opens.mayerVietorisSquare U V
  let S' := Opens.mayerVietorisSquare U' V'
  let G := yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
    presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}
  let τ₁ : S'.shortComplex.X₁ ⟶ S.shortComplex.X₁ := G.map (homOfLE (inf_le_inf hU hV))
  let τ₂ : S'.shortComplex.X₂ ⟶ S.shortComplex.X₂ :=
    biprod.map (G.map (homOfLE hU)) (G.map (homOfLE hV))
  let τ₃ : S'.shortComplex.X₃ ⟶ S.shortComplex.X₃ := G.map (homOfLE (sup_le_sup hU hV))
  have hmap_comp : ∀ {A B C : Opens X} (f₁ : A ⟶ B) (f₂ : B ⟶ C),
      G.map f₁ ≫ (presheafToSheaf _ _).map (Functor.whiskerRight (yoneda.map f₂) AddCommGrpCat.free) =
      G.map (f₁ ≫ f₂) := fun f₁ f₂ => (G.map_comp f₁ f₂).symm
  have hmap_comp' : ∀ {A B C : Opens X} (f₁ : A ⟶ B) (f₂ : B ⟶ C),
      (presheafToSheaf _ _).map (Functor.whiskerRight (yoneda.map f₁) AddCommGrpCat.free) ≫ G.map f₂ =
      G.map (f₁ ≫ f₂) := fun f₁ f₂ => (G.map_comp f₁ f₂).symm
  have h12 : τ₁ ≫ S.shortComplex.f = S'.shortComplex.f ≫ τ₂ := by
    dsimp only [S, S', τ₁, τ₂, GrothendieckTopology.MayerVietorisSquare.shortComplex]
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.lift_fst, Category.assoc, biprod.map_fst,
        ← Category.assoc, biprod.lift_fst, hmap_comp, hmap_comp']; rfl
    · rw [Category.assoc, biprod.lift_snd, Category.assoc, biprod.map_snd,
        ← Category.assoc, biprod.lift_snd]
      refine (Preadditive.comp_neg _ _).trans (Eq.trans ?_ (Preadditive.neg_comp _ _).symm)
      rw [hmap_comp, hmap_comp']; rfl
  have h23 : τ₂ ≫ S.shortComplex.g = S'.shortComplex.g ≫ τ₃ := by
    dsimp only [S, S', τ₂, τ₃, GrothendieckTopology.MayerVietorisSquare.shortComplex]
    apply biprod.hom_ext'
    · rw [← Category.assoc, biprod.inl_map, Category.assoc, biprod.inl_desc,
        ← Category.assoc, biprod.inl_desc, hmap_comp, hmap_comp']; rfl
    · rw [← Category.assoc, biprod.inr_map, Category.assoc, biprod.inr_desc,
        ← Category.assoc, biprod.inr_desc, hmap_comp, hmap_comp']; rfl
  have hext : S'.shortComplex_shortExact.extClass.comp (Abelian.Ext.mk₀ τ₁) (add_zero 1) =
      (Abelian.Ext.mk₀ τ₃).comp S.shortComplex_shortExact.extClass (zero_add 1) :=
    S'.shortComplex_shortExact.extClass_naturality S.shortComplex_shortExact
      { τ₁ := τ₁, τ₂ := τ₂, τ₃ := τ₃, comm₁₂ := h12, comm₂₃ := h23 }
  ext x
  have h1n : 1 + n = n + 1 := Nat.add_comm 1 n
  change (Abelian.Ext.mk₀ τ₃).comp
      (S.shortComplex_shortExact.extClass.comp x h1n) (zero_add (n + 1)) =
    S'.shortComplex_shortExact.extClass.comp
      ((Abelian.Ext.mk₀ τ₁).comp x (zero_add n)) h1n
  refine (Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ τ₃) S.shortComplex_shortExact.extClass x
    (zero_add 1) h1n h1n).symm.trans ?_
  rw [← hext]
  exact Abelian.Ext.comp_assoc S'.shortComplex_shortExact.extClass (Abelian.Ext.mk₀ τ₁) x
    (add_zero 1) (zero_add n) h1n

lemma subsingleton_of_mv_zero {X : TopCat.{0}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (U V : Opens X) (n : ℕ)
    (h1 : Subsingleton (F.H' n (U ⊓ V)))
    (hU : Subsingleton (F.H' (n + 1) U))
    (hV : Subsingleton (F.H' (n + 1) V)) :
    Subsingleton (F.H' (n + 1) (U ⊔ V)) := by
  have hex := (ShortComplex.ab_exact_iff_function_exact _).mp (mv_exact_δ_toBiprod F U V n)
  refine Subsingleton.intro fun x y => sub_eq_zero.mp <| by
    have h0 : (Opens.mayerVietorisSquare U V).toBiprod F (n + 1) (x - y) = 0 := by
      apply (AddCommGrpCat.biprodIsoProd _ _).addCommGroupIsoToAddEquiv.injective
      rw [map_zero]; exact Prod.ext (hU.elim _ _) (hV.elim _ _)
    obtain ⟨w, hw⟩ := (hex (x - y)).mp h0
    rw [← hw, h1.elim w 0]
    exact map_zero ((Opens.mayerVietorisSquare U V).δ F n (n + 1) rfl).hom

/-! ### 2. Exponent sets and Laurent-monomial Mayer-Vietoris induction on 5 charts -/

lemma mv_toBiprod_fst {X : TopCat.{0}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (U V : Opens X) (n : ℕ) (z : F.H' n (U ⊔ V)) :
    (biprod.fst : F.H' n U ⊞ F.H' n V ⟶ F.H' n U)
      ((Opens.mayerVietorisSquare U V).toBiprod F n z) =
    (F.cohomologyPresheaf n).map (homOfLE le_sup_left).op z :=
  ConcreteCategory.congr_hom (biprod.lift_fst _ _) z

lemma mv_toBiprod_snd {X : TopCat.{0}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (U V : Opens X) (n : ℕ) (z : F.H' n (U ⊔ V)) :
    (biprod.snd : F.H' n U ⊞ F.H' n V ⟶ F.H' n V)
      ((Opens.mayerVietorisSquare U V).toBiprod F n z) =
    (F.cohomologyPresheaf n).map (homOfLE le_sup_right).op z :=
  ConcreteCategory.congr_hom (biprod.lift_snd _ _) z

lemma mv_toBiprod_eq_iff {X : TopCat.{0}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (U V : Opens X) (n : ℕ) (z : F.H' n (U ⊔ V)) (a : F.H' n U) (b : F.H' n V) :
    (Opens.mayerVietorisSquare U V).toBiprod F n z =
      (AddCommGrpCat.biprodIsoProd (F.H' n U) (F.H' n V)).inv ⟨a, b⟩ ↔
    (F.cohomologyPresheaf n).map (homOfLE le_sup_left).op z = a ∧
      (F.cohomologyPresheaf n).map (homOfLE le_sup_right).op z = b := by
  constructor
  · intro h
    have hp := congrArg (AddCommGrpCat.biprodIsoProd (F.H' n U) (F.H' n V)).hom h
    rw [Iso.inv_hom_id_apply] at hp
    exact ⟨(mv_toBiprod_fst F U V n z).symm.trans (congrArg Prod.fst hp),
      (mv_toBiprod_snd F U V n z).symm.trans (congrArg Prod.snd hp)⟩
  · rintro ⟨ha, hb⟩
    apply (AddCommGrpCat.biprodIsoProd (F.H' n U) (F.H' n V)).addCommGroupIsoToAddEquiv.injective
    rw [Iso.addCommGroupIsoToAddEquiv_apply, Iso.inv_hom_id_apply]
    exact Prod.ext ((mv_toBiprod_fst F U V n z).trans ha) ((mv_toBiprod_snd F U V n z).trans hb)

lemma mv_toBiprod_zero_inj {X : TopCat.{0}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (U V : Opens X) :
    Function.Injective ((Opens.mayerVietorisSquare U V).toBiprod F 0) := by
  let MV := Opens.mayerVietorisSquare U V
  rw [injective_iff_map_eq_zero]
  intro z hz
  have h1 : (F.cohomologyPresheaf 0).map (homOfLE le_sup_left).op z = 0 :=
    (mv_toBiprod_fst F U V 0 z).symm.trans (by
      rw [hz]; exact map_zero (biprod.fst : F.H' 0 U ⊞ F.H' 0 V ⟶ F.H' 0 U).hom)
  have h2 : (F.cohomologyPresheaf 0).map (homOfLE le_sup_right).op z = 0 :=
    (mv_toBiprod_snd F U V 0 z).symm.trans (by
      rw [hz]; exact map_zero (biprod.snd : F.H' 0 U ⊞ F.H' 0 V ⟶ F.H' 0 V).hom)
  obtain ⟨fz, rfl⟩ := (Abelian.Ext.mk₀_bijective _ F).2 z
  have hepi : Epi MV.shortComplex.g := MV.shortComplex_shortExact.epi_g
  let fz' : MV.shortComplex.X₃ ⟶ F := fz
  have hg0 : MV.shortComplex.g ≫ fz' = 0 := by
    let gU := (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map
      (Functor.whiskerRight (yoneda.map MV.f₂₄) AddCommGrpCat.free)
    let gV := (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map
      (Functor.whiskerRight (yoneda.map MV.f₃₄) AddCommGrpCat.free)
    change biprod.desc gU gV ≫ fz' = 0
    apply biprod.hom_ext'
    · refine (Category.assoc _ _ _).symm.trans ?_
      rw [biprod.inl_desc]
      have h1' : Abelian.Ext.mk₀ (gU ≫ fz') = Abelian.Ext.mk₀ 0 :=
        (Abelian.Ext.mk₀_comp_mk₀ gU fz').symm.trans
          (h1.trans (Abelian.Ext.mk₀_zero _ _).symm)
      exact ((Abelian.Ext.mk₀_bijective _ F).1 h1').trans Limits.comp_zero.symm
    · refine (Category.assoc _ _ _).symm.trans ?_
      rw [biprod.inr_desc]
      have h2' : Abelian.Ext.mk₀ (gV ≫ fz') = Abelian.Ext.mk₀ 0 :=
        (Abelian.Ext.mk₀_comp_mk₀ gV fz').symm.trans
          (h2.trans (Abelian.Ext.mk₀_zero _ _).symm)
      exact ((Abelian.Ext.mk₀_bijective _ F).1 h2').trans Limits.comp_zero.symm
  have hfz0 : fz' = 0 := (cancel_epi MV.shortComplex.g).mp (hg0.trans Limits.comp_zero.symm)
  exact (congrArg Abelian.Ext.mk₀ hfz0).trans (Abelian.Ext.mk₀_zero _ _)

lemma mv_fromBiprod_pair {X : TopCat.{0}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (U V : Opens X) (n : ℕ) (a : F.H' n U) (b : F.H' n V) :
    (Opens.mayerVietorisSquare U V).fromBiprod F n
      ((AddCommGrpCat.biprodIsoProd
        (F.H' n (Opens.mayerVietorisSquare U V).X₂)
        (F.H' n (Opens.mayerVietorisSquare U V).X₃)).inv ⟨a, b⟩) =
    (F.cohomologyPresheaf n).map (homOfLE inf_le_left).op a -
      (F.cohomologyPresheaf n).map (homOfLE inf_le_right).op b :=
  GrothendieckTopology.MayerVietorisSquare.fromBiprod_biprodIsoProd_inv_apply
    (Opens.mayerVietorisSquare U V) F a b

/-- Abstract Mayer-Vietoris cohomology functor on `Opens X`, separating the 5-chart
combinatorial induction cleanly from `Sheaf.H'` and `Abelian.Ext`. -/
structure MVTheory (X : TopCat.{0}) where
  cp : ℕ → (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{0}
  toB : ∀ (U V : Opens X) (n : ℕ),
    (cp n).obj (op (U ⊔ V)) ⟶ (cp n).obj (op U) ⊞ (cp n).obj (op V)
  fromB : ∀ (U V : Opens X) (n : ℕ),
    (cp n).obj (op U) ⊞ (cp n).obj (op V) ⟶ (cp n).obj (op (U ⊓ V))
  del : ∀ (U V : Opens X) (n : ℕ),
    (cp n).obj (op (U ⊓ V)) ⟶ (cp (n + 1)).obj (op (U ⊔ V))
  toB_zero_inj : ∀ U V : Opens X, Function.Injective (toB U V 0)
  toB_eq_iff : ∀ (U V : Opens X) (n : ℕ) (z : (cp n).obj (op (U ⊔ V)))
    (a : (cp n).obj (op U)) (b : (cp n).obj (op V)),
    toB U V n z = (AddCommGrpCat.biprodIsoProd ((cp n).obj (op U)) ((cp n).obj (op V))).inv ⟨a, b⟩ ↔
      (cp n).map (homOfLE le_sup_left).op z = a ∧ (cp n).map (homOfLE le_sup_right).op z = b
  fromB_pair : ∀ (U V : Opens X) (n : ℕ) (a : (cp n).obj (op U)) (b : (cp n).obj (op V)),
    fromB U V n
      ((AddCommGrpCat.biprodIsoProd ((cp n).obj (op U)) ((cp n).obj (op V))).inv ⟨a, b⟩) =
      (cp n).map (homOfLE inf_le_left).op a - (cp n).map (homOfLE inf_le_right).op b
  ex_tf : ∀ (U V : Opens X) (n : ℕ), Function.Exact (toB U V n) (fromB U V n)
  ex_fd : ∀ (U V : Opens X) (n : ℕ), Function.Exact (fromB U V n) (del U V n)
  ex_dt : ∀ (U V : Opens X) (n : ℕ), Function.Exact (del U V n) (toB U V (n + 1))
  del_nat : ∀ {U U' V V' : Opens X} (hU : U' ≤ U) (hV : V' ≤ V) (n : ℕ),
    del U V n ≫ (cp (n + 1)).map (homOfLE (sup_le_sup hU hV)).op =
      (cp n).map (homOfLE (inf_le_inf hU hV)).op ≫ del U' V' n

abbrev MVTheory.H' {X : TopCat.{0}} (F : MVTheory X) (n : ℕ) (U : Opens X) : AddCommGrpCat.{0} :=
  (F.cp n).obj (op U)

lemma MVTheory.toB_fromB {X : TopCat.{0}} (F : MVTheory X) (U V : Opens X) (n : ℕ) :
    F.toB U V n ≫ F.fromB U V n = 0 :=
  AddCommGrpCat.ext fun x => (F.ex_tf U V n).apply_apply_eq_zero x

lemma MVTheory.fromB_del {X : TopCat.{0}} (F : MVTheory X) (U V : Opens X) (n : ℕ) :
    F.fromB U V n ≫ F.del U V n = 0 :=
  AddCommGrpCat.ext fun x => (F.ex_fd U V n).apply_apply_eq_zero x

lemma MVTheory.subsingleton_succ {X : TopCat.{0}} (F : MVTheory X) (U V : Opens X) (n : ℕ)
    (h1 : Subsingleton (F.H' n (U ⊓ V))) (hU : Subsingleton (F.H' (n + 1) U))
    (hV : Subsingleton (F.H' (n + 1) V)) : Subsingleton (F.H' (n + 1) (U ⊔ V)) :=
  Subsingleton.intro fun x y => sub_eq_zero.mp <| by
    have h0 : F.toB U V (n + 1) (x - y) = 0 :=
      (F.toB_eq_iff U V (n + 1) (x - y) 0 0).mpr ⟨hU.elim _ _, hV.elim _ _⟩ |>.trans
        (map_zero (AddCommGrpCat.biprodIsoProd _ _).inv.hom)
    obtain ⟨w, hw⟩ := (F.ex_dt U V n (x - y)).mp h0
    rw [← hw, h1.elim w 0]; exact map_zero (F.del U V n).hom

lemma MVTheory.toB_fst {X : TopCat.{0}} (F : MVTheory X) (U V : Opens X) (n : ℕ)
    (z : F.H' n (U ⊔ V)) :
    (biprod.fst : F.H' n U ⊞ F.H' n V ⟶ F.H' n U) (F.toB U V n z) =
      (F.cp n).map (homOfLE le_sup_left).op z := by
  have h := (F.toB_eq_iff U V n z _ _).mpr ⟨rfl, rfl⟩
  exact (congrArg (biprod.fst : F.H' n U ⊞ F.H' n V ⟶ F.H' n U) h).trans
    (congrArg Prod.fst ((AddCommGrpCat.biprodIsoProd (F.H' n U) (F.H' n V)).inv_hom_id_apply _))

lemma MVTheory.toB_snd {X : TopCat.{0}} (F : MVTheory X) (U V : Opens X) (n : ℕ)
    (z : F.H' n (U ⊔ V)) :
    (biprod.snd : F.H' n U ⊞ F.H' n V ⟶ F.H' n V) (F.toB U V n z) =
      (F.cp n).map (homOfLE le_sup_right).op z := by
  have h := (F.toB_eq_iff U V n z _ _).mpr ⟨rfl, rfl⟩
  exact (congrArg (biprod.snd : F.H' n U ⊞ F.H' n V ⟶ F.H' n V) h).trans
    (congrArg Prod.snd ((AddCommGrpCat.biprodIsoProd (F.H' n U) (F.H' n V)).inv_hom_id_apply _))

noncomputable def sheafMVTheory {X : TopCat.{0}}
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) : MVTheory X where
  cp := F.cohomologyPresheaf
  toB U V n := (Opens.mayerVietorisSquare U V).toBiprod F n
  fromB U V n := (Opens.mayerVietorisSquare U V).fromBiprod F n
  del U V n := (Opens.mayerVietorisSquare U V).δ F n (n + 1) rfl
  toB_zero_inj := mv_toBiprod_zero_inj F
  toB_eq_iff := mv_toBiprod_eq_iff F
  fromB_pair := mv_fromBiprod_pair F
  ex_tf U V n := (ShortComplex.ab_exact_iff_function_exact _).mp (mv_exact_toBiprod_fromBiprod F U V n)
  ex_fd U V n := (ShortComplex.ab_exact_iff_function_exact _).mp (mv_exact_fromBiprod_δ F U V n)
  ex_dt U V n := (ShortComplex.ab_exact_iff_function_exact _).mp (mv_exact_δ_toBiprod F U V n)
  del_nat hU hV n := mv_δ_natural F hU hV n

def expSet (S : Finset (Fin 5)) (d : ℤ) : Set (Fin 5 → ℤ) :=
  {e | (∑ j : Fin 5, e j = d) ∧ ∀ j : Fin 5, j ∉ S → 0 ≤ e j}

def negExpSet (S T : Finset (Fin 5)) (d : ℤ) : Set (Fin 5 → ℤ) :=
  {e | (∑ j : Fin 5, e j = d) ∧ (∀ t ∈ T, e t < 0) ∧ ∀ j : Fin 5, j ∉ S ∪ T → 0 ≤ e j}

lemma expSet_mono {S₁ S₂ : Finset (Fin 5)} (h : S₁ ⊆ S₂) (d : ℤ) :
    expSet S₁ d ⊆ expSet S₂ d :=
  fun _ ⟨h1, h2⟩ => ⟨h1, fun j hj => h2 j fun h' => hj (h h')⟩

lemma negExpSet_mono {S₁ S₂ T : Finset (Fin 5)} (h : S₁ ⊆ S₂) (d : ℤ) :
    negExpSet S₁ T d ⊆ negExpSet S₂ T d :=
  fun _ ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, fun j hj => h3 j fun h' => hj (Finset.union_subset_union_left h h')⟩

noncomputable def inclFinsupp (K : Type) [Field K] {α : Type} {A B : Set α} (h : A ⊆ B) :
    (A →₀ K) →+ (B →₀ K) :=
  (Finsupp.mapDomain.addMonoidHom (fun x : A => (⟨x.1, h x.2⟩ : B)))

lemma inclFinsupp_comp (K : Type) [Field K] {α : Type} {A B C : Set α}
    (hAB : A ⊆ B) (hBC : B ⊆ C) (x : A →₀ K) :
    inclFinsupp K hBC (inclFinsupp K hAB x) = inclFinsupp K (le_trans hAB hBC) x :=
  Finsupp.mapDomain_comp.symm

lemma cohom_map_comp {X : TopCat.{0}}
    (F : MVTheory X) (n : ℕ)
    {U V W : Opens X} (f : W ⟶ V) (g : V ⟶ U) (g' : W ⟶ U) (x : F.H' n U) :
    (F.cp n).map f.op ((F.cp n).map g.op x) =
      (F.cp n).map g'.op x := by
  have heq : f ≫ g = g' := Subsingleton.elim _ _
  rw [← heq, op_comp, Functor.map_comp_apply]

lemma inclFinsupp_injective (K : Type) [Field K] {α : Type} {A B : Set α} (h : A ⊆ B) :
    Function.Injective (inclFinsupp K h) :=
  Finsupp.mapDomain_injective fun _ _ heq => Subtype.ext (congrArg (Subtype.val : B → α) heq)

noncomputable def projFinsupp (K : Type) [Field K] {α : Type} {B C : Set α} :
    (B →₀ K) →+ (C →₀ K) :=
  Finsupp.liftAddHom fun b : B =>
    open scoped Classical in
    if hb : b.1 ∈ C then Finsupp.singleAddHom (⟨b.1, hb⟩ : C) else 0

lemma projFinsupp_inclFinsupp (K : Type) [Field K] {α : Type} {A B C : Set α}
    (hAB : A ⊆ B) (hAC : A ⊆ C) (y : A →₀ K) :
    projFinsupp K (C := C) (inclFinsupp K hAB y) = inclFinsupp K hAC y := by
  classical
  refine Finsupp.induction_linear y (by simp)
    (fun u v hu hv => by rw [map_add, map_add, hu, hv, map_add]) fun a c => ?_
  simp only [inclFinsupp, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single,
    projFinsupp, Finsupp.liftAddHom_apply_single, dif_pos (hAC a.2), Finsupp.singleAddHom_apply]

lemma projFinsupp_inclFinsupp_self (K : Type) [Field K] {α : Type} {B C : Set α}
    (h : C ⊆ B) (y : C →₀ K) :
    projFinsupp K (C := C) (inclFinsupp K h y) = y := by
  rw [projFinsupp_inclFinsupp K h Set.Subset.rfl y]
  exact Finsupp.mapDomain_id

lemma projFinsupp_surjective (K : Type) [Field K] {α : Type} {B C : Set α} (h : C ⊆ B) :
    Function.Surjective (projFinsupp K (B := B) (C := C)) :=
  fun y => ⟨inclFinsupp K h y, projFinsupp_inclFinsupp_self K h y⟩

lemma projFinsupp_apply_of_subset (K : Type) [Field K] {α : Type} {B C : Set α}
    (h : C ⊆ B) (w : B →₀ K) (e : C) :
    (projFinsupp K (C := C) w) e = w ⟨e.1, h e.2⟩ := by
  classical
  refine Finsupp.induction_linear w (by simp)
    (fun u v hu hv => by rw [map_add, Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply, hu, hv])
    fun u c => ?_
  simp only [projFinsupp, Finsupp.liftAddHom_apply_single]
  by_cases hu : u.1 ∈ C
  · rw [dif_pos hu, Finsupp.singleAddHom_apply, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hue : u.1 = e.1
    · rw [if_pos (Subtype.ext hue), if_pos (Subtype.ext hue)]
    · rw [if_neg (fun h' => hue (congrArg Subtype.val h')),
        if_neg (fun h' => hue (congrArg Subtype.val h'))]
  · rw [dif_neg hu, AddMonoidHom.zero_apply, Finsupp.coe_zero, Pi.zero_apply]
    have hne : (⟨e.1, h e.2⟩ : B) ≠ u := fun h' => hu ((congrArg Subtype.val h' : e.1 = u.1) ▸ e.2)
    rw [Finsupp.single_apply, if_neg hne.symm]

lemma inclFinsupp_apply_mem (K : Type) [Field K] {α : Type} {A B : Set α}
    (h : A ⊆ B) (x : A →₀ K) (e : A) :
    (inclFinsupp K h x) ⟨e.1, h e.2⟩ = x e :=
  Finsupp.mapDomain_apply (f := fun z : A => (⟨z.1, h z.2⟩ : B))
    (fun _ _ heq => Subtype.ext (congrArg (Subtype.val : B → α) heq)) x e

lemma inclFinsupp_apply_notMem (K : Type) [Field K] {α : Type} {A B : Set α}
    (h : A ⊆ B) (x : A →₀ K) (b : B) (hb : b.1 ∉ A) :
    (inclFinsupp K h x) b = 0 :=
  Finsupp.mapDomain_of_notMem_range x b fun ⟨a, ha⟩ =>
    hb ((congrArg (Subtype.val : B → α) ha : a.1 = b.1) ▸ a.2)

/-- Abstract Mayer-Vietoris input package on a 5-open cover of `X`. -/
structure ChartPackage (K : Type) [Field K] (X : TopCat.{0}) (d : ℤ)
    (F : MVTheory X) where
  chart : Fin 5 → Opens X
  cover_top : (⨆ m : Fin 5, chart m) = ⊤
  acyclic : ∀ (S : Finset (Fin 5)), S.Nonempty → ∀ i : ℕ,
    Subsingleton (F.H' (i + 1) (⨅ m ∈ S, chart m))
  h0Equiv : ∀ (S : Finset (Fin 5)), S.Nonempty →
    (expSet S d →₀ K) ≃+ F.H' 0 (⨅ m ∈ S, chart m)
  h0_nat : ∀ {S₁ S₂ : Finset (Fin 5)} (h1 : S₁.Nonempty) (h2 : S₂.Nonempty) (hsub : S₁ ⊆ S₂)
    (x : expSet S₁ d →₀ K),
    (F.cp 0).map
        (homOfLE (biInf_mono (f := chart) hsub)).op (h0Equiv S₁ h1 x) =
      h0Equiv S₂ h2 (inclFinsupp K (expSet_mono hsub d) x)

namespace ChartPackage

def openS {K X d F} [Field K] (P : ChartPackage K X d F) (S : Finset (Fin 5)) : Opens X :=
  ⨅ m ∈ S, P.chart m

def openW {K X d F} [Field K] (P : ChartPackage K X d F) (S T : Finset (Fin 5)) : Opens X :=
  ⨆ t ∈ T, P.openS (S ∪ {t})

lemma openS_anti {K X d F} [Field K] (P : ChartPackage K X d F)
    {S₁ S₂ : Finset (Fin 5)} (h : S₁ ⊆ S₂) : P.openS S₂ ≤ P.openS S₁ :=
  biInf_mono h

lemma openW_anti_S {K X d F} [Field K] (P : ChartPackage K X d F)
    {S₁ S₂ : Finset (Fin 5)} (h : S₁ ⊆ S₂) (T : Finset (Fin 5)) :
    P.openW S₂ T ≤ P.openW S₁ T :=
  iSup₂_mono fun _ _ => P.openS_anti (Finset.union_subset_union_left h)

lemma mem_openS {K X d F} [Field K] (P : ChartPackage K X d F)
    (S : Finset (Fin 5)) (x : X) : x ∈ P.openS S ↔ ∀ m ∈ S, x ∈ P.chart m := by
  classical
  unfold openS
  induction S using Finset.induction_on with
  | empty => simp
  | insert a B ha ih =>
    rw [Finset.iInf_insert]
    change (x ∈ P.chart a ∧ x ∈ ⨅ m ∈ B, P.chart m) ↔ _
    rw [ih, Finset.forall_mem_insert]

lemma openS_union {K X d F} [Field K] (P : ChartPackage K X d F)
    (S₁ S₂ : Finset (Fin 5)) : P.openS (S₁ ∪ S₂) = P.openS S₁ ⊓ P.openS S₂ :=
  Opens.ext (Set.ext fun x => by
    change x ∈ P.openS (S₁ ∪ S₂) ↔ x ∈ P.openS S₁ ∧ x ∈ P.openS S₂
    simp only [P.mem_openS, Finset.mem_union]
    exact ⟨fun h => ⟨fun m hm => h m (Or.inl hm), fun m hm => h m (Or.inr hm)⟩,
      fun ⟨h1, h2⟩ m hm => hm.elim (h1 m) (h2 m)⟩)

lemma openW_insert {K X d F} [Field K] (P : ChartPackage K X d F)
    (S T' : Finset (Fin 5)) (t : Fin 5) :
    P.openW S (insert t T') = P.openW S T' ⊔ P.openS (S ∪ {t}) := by
  rw [openW, Finset.iSup_insert, sup_comm]; rfl

lemma openW_inf_openS {K X d F} [Field K] (P : ChartPackage K X d F)
    (S T' : Finset (Fin 5)) (t : Fin 5) :
    P.openW S T' ⊓ P.openS (S ∪ {t}) = P.openW (S ∪ {t}) T' :=
  Opens.ext (Set.ext fun x => by
    change (x ∈ P.openW S T' ∧ x ∈ P.openS (S ∪ {t})) ↔ x ∈ P.openW (S ∪ {t}) T'
    simp only [openW, Opens.mem_iSup, P.mem_openS, Finset.mem_union, Finset.mem_singleton,
      exists_prop]
    constructor
    · rintro ⟨⟨u, hu, hxu⟩, hxt⟩
      refine ⟨u, hu, fun m hm => ?_⟩
      rcases hm with (hmS | hmt) | hmu
      · exact hxu m (Or.inl hmS)
      · exact hmt ▸ hxt t (Or.inr rfl)
      · exact hmu ▸ hxu u (Or.inr rfl)
    · rintro ⟨u, hu, hxu⟩
      exact ⟨⟨u, hu, fun m hm => hxu m (hm.elim (fun h => Or.inl (Or.inl h)) Or.inr)⟩,
        fun m hm => hxu m (Or.inl hm)⟩)

lemma openW_singleton {K X d F} [Field K] (P : ChartPackage K X d F)
    (S : Finset (Fin 5)) (t : Fin 5) :
    P.openW S {t} = P.openS (S ∪ {t}) := by
  simp [openW]

lemma openW_empty_univ {K X d F} [Field K] (P : ChartPackage K X d F) :
    P.openW ∅ Finset.univ = ⊤ := by
  rw [← P.cover_top]
  ext x
  simp [openW, openS]

end ChartPackage

noncomputable def cokerAddEquiv {A B C D : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D]
    (f : A →+ B) (δ : B →+ C) (p : B →+ D)
    (hex : Function.Exact f δ) (hδsurj : Function.Surjective δ)
    (hpsurj : Function.Surjective p)
    (hker : ∀ b : B, p b = 0 ↔ ∃ a : A, f a = b) :
    D ≃+ C := by
  have hwd : ∀ b₁ b₂ : B, p b₁ = p b₂ → δ b₁ = δ b₂ := fun b₁ b₂ h => by
    obtain ⟨a, ha⟩ := (hker (b₁ - b₂)).mp (by rw [map_sub, h, sub_self])
    exact sub_eq_zero.mp (by rw [← map_sub, ← ha]; exact hex.apply_apply_eq_zero a)
  have hsec : ∀ y : D, ∃ b : B, p b = y := hpsurj
  choose sec hsec using hsec
  refine
    { toFun := fun y => δ (sec y)
      invFun := fun c => p (Classical.choose (hδsurj c))
      left_inv := fun y => by
        let b₀ := Classical.choose (hδsurj (δ (sec y)))
        have h1 : δ b₀ = δ (sec y) := Classical.choose_spec (hδsurj (δ (sec y)))
        obtain ⟨a, ha⟩ := (hex (b₀ - sec y)).mp (by rw [map_sub, h1, sub_self])
        have hp0 : p (Classical.choose (hδsurj (δ (sec y))) - sec y) = 0 :=
          (hker _).mpr ⟨a, ha⟩
        rw [map_sub, sub_eq_zero] at hp0
        exact hp0.trans (hsec y)
      right_inv := fun c =>
        (hwd _ _ (hsec _)).trans (Classical.choose_spec (hδsurj c))
      map_add' := fun y₁ y₂ =>
        (hwd _ (sec y₁ + sec y₂) (by rw [hsec, map_add, hsec, hsec])).trans (map_add δ _ _) }

lemma cokerAddEquiv_apply {A B C D : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D]
    (f : A →+ B) (δ : B →+ C) (p : B →+ D)
    (hex : Function.Exact f δ) (hδsurj : Function.Surjective δ)
    (hpsurj : Function.Surjective p)
    (hker : ∀ b : B, p b = 0 ↔ ∃ a : A, f a = b) (b : B) :
    cokerAddEquiv f δ p hex hδsurj hpsurj hker (p b) = δ b := by
  change δ (Classical.choose (hpsurj (p b))) = δ b
  have h0 : p (Classical.choose (hpsurj (p b)) - b) = 0 := by
    rw [map_sub, Classical.choose_spec (hpsurj (p b)), sub_self]
  obtain ⟨a, ha⟩ := (hker _).mp h0
  rw [← sub_eq_zero, ← map_sub, ← ha]
  exact hex.apply_apply_eq_zero a

/-- Complete Mayer-Vietoris cohomology computation on `P.openW S T` for `|T| = k + 2`. -/
def MVProp {K : Type} [Field K] {X : TopCat.{0}} {d : ℤ}
    {F : MVTheory X}
    (P : ChartPackage K X d F) (k : ℕ) (T : Finset (Fin 5)) : Prop :=
  (∃ (e0 : ∀ (S : Finset (Fin 5)), Disjoint S T →
      (expSet S d →₀ K) ≃+ F.H' 0 (P.openW S T)),
    (∀ {S₁ S₂ : Finset (Fin 5)} (h1 : Disjoint S₁ T) (h2 : Disjoint S₂ T)
      (hsub : S₁ ⊆ S₂) (x : expSet S₁ d →₀ K),
      (F.cp 0).map (homOfLE (P.openW_anti_S hsub T)).op (e0 S₁ h1 x) =
        e0 S₂ h2 (inclFinsupp K (expSet_mono hsub d) x)) ∧
    (∀ (S : Finset (Fin 5)) (hST : Disjoint S T) (u : Fin 5) (hu : u ∈ T)
      (x : expSet S d →₀ K),
      (F.cp 0).map
          (homOfLE (le_iSup₂ (f := fun v _ => P.openS (S ∪ {v})) u hu)).op (e0 S hST x) =
        P.h0Equiv (S ∪ {u}) ⟨u, Finset.mem_union_right S (Finset.mem_singleton_self u)⟩
          (inclFinsupp K (expSet_mono Finset.subset_union_left d) x))) ∧
  (∀ (S : Finset (Fin 5)), Disjoint S T → ∀ i : ℕ, 1 ≤ i → i ≠ k + 1 →
    Subsingleton (F.H' i (P.openW S T))) ∧
  (∃ (ek : ∀ (S : Finset (Fin 5)), Disjoint S T →
      (negExpSet S T d →₀ K) ≃+ F.H' (k + 1) (P.openW S T)),
    ∀ {S₁ S₂ : Finset (Fin 5)} (h1 : Disjoint S₁ T) (h2 : Disjoint S₂ T)
      (hsub : S₁ ⊆ S₂) (x : negExpSet S₁ T d →₀ K),
      (F.cp (k + 1)).map (homOfLE (P.openW_anti_S hsub T)).op (ek S₁ h1 x) =
        ek S₂ h2 (inclFinsupp K (negExpSet_mono hsub d) x))

lemma mv_base {K : Type} [Field K] {X : TopCat.{0}} {d : ℤ}
    {F : MVTheory X}
    (P : ChartPackage K X d F) (T : Finset (Fin 5)) (hTcard : T.card = 2) :
    MVProp P 0 T := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hTcard
  have hUeq : ∀ S : Finset (Fin 5),
      P.openW S {a, b} = P.openS (S ∪ {a}) ⊔ P.openS (S ∪ {b}) := fun S => by
    rw [P.openW_insert, P.openW_singleton, sup_comm]
  have hIeq : ∀ S : Finset (Fin 5),
      P.openS (S ∪ {a}) ⊓ P.openS (S ∪ {b}) = P.openS (S ∪ {a, b}) := fun S => by
    rw [← P.openS_union]
    congr 1; ext j; simp [or_left_comm]
  have hna : ∀ S : Finset (Fin 5), (S ∪ {a}).Nonempty := fun S => ⟨a, by simp⟩
  have hnb : ∀ S : Finset (Fin 5), (S ∪ {b}).Nonempty := fun S => ⟨b, by simp⟩
  have hnab : ∀ S : Finset (Fin 5), (S ∪ {a, b}).Nonempty := fun S => ⟨a, by simp⟩
  have hsub_a : ∀ S : Finset (Fin 5), S ⊆ S ∪ {a} := fun _ => Finset.subset_union_left
  have hsub_b : ∀ S : Finset (Fin 5), S ⊆ S ∪ {b} := fun _ => Finset.subset_union_left
  have hsub_ab1 : ∀ S : Finset (Fin 5), S ∪ {a} ⊆ S ∪ {a, b} := fun S j hj => by
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
    exact hj.elim Or.inl fun h => Or.inr (Or.inl h)
  have hsub_ab2 : ∀ S : Finset (Fin 5), S ∪ {b} ⊆ S ∪ {a, b} := fun S j hj => by
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
    exact hj.elim Or.inl fun h => Or.inr (Or.inr h)
  -- Helper: exactness at H^0 gives e0
  have mk_e0 : ∀ (S : Finset (Fin 5)), Disjoint S {a, b} →
      ∃ e : (expSet S d →₀ K) ≃+ F.H' 0 (P.openW S {a, b}),
        (∀ x, (F.cp 0).map
            (homOfLE (hUeq S ▸ le_sup_left : P.openS (S ∪ {a}) ≤ P.openW S {a, b})).op (e x) =
          P.h0Equiv (S ∪ {a}) (hna S) (inclFinsupp K (expSet_mono (hsub_a S) d) x)) ∧
        (∀ x, (F.cp 0).map
            (homOfLE (hUeq S ▸ le_sup_right : P.openS (S ∪ {b}) ≤ P.openW S {a, b})).op (e x) =
          P.h0Equiv (S ∪ {b}) (hnb S) (inclFinsupp K (expSet_mono (hsub_b S) d) x)) := by
    intro S hST
    have haS : a ∉ S := fun h => Finset.disjoint_left.mp hST h (by simp)
    have hbS : b ∉ S := fun h => Finset.disjoint_left.mp hST h (by simp)
    let U := P.openS (S ∪ {a})
    let V := P.openS (S ∪ {b})
    have hto_inj : Function.Injective (F.toB U V 0) := F.toB_zero_inj U V
    have hex0 := (F.ex_tf U V 0)
    have hlift : ∀ x : expSet S d →₀ K, ∃ z : F.H' 0 (U ⊔ V),
        (F.cp 0).map (homOfLE le_sup_left).op z =
          P.h0Equiv (S ∪ {a}) (hna S) (inclFinsupp K (expSet_mono (hsub_a S) d) x) ∧
        (F.cp 0).map (homOfLE le_sup_right).op z =
          P.h0Equiv (S ∪ {b}) (hnb S) (inclFinsupp K (expSet_mono (hsub_b S) d) x) := by
      intro x
      let ya := P.h0Equiv (S ∪ {a}) (hna S) (inclFinsupp K (expSet_mono (hsub_a S) d) x)
      let yb := P.h0Equiv (S ∪ {b}) (hnb S) (inclFinsupp K (expSet_mono (hsub_b S) d) x)
      let p := (AddCommGrpCat.biprodIsoProd (F.H' 0 U) (F.H' 0 V)).inv ⟨ya, yb⟩
      have hp0 : F.fromB U V 0 p = 0 := by
        refine (F.fromB_pair U V 0 _ _).trans (sub_eq_zero.mpr ?_)
        have hI : U ⊓ V = P.openS (S ∪ {a, b}) := hIeq S
        apply (ConcreteCategory.bijective_of_isIso ((F.cp 0).map (eqToHom hI.symm).op)).1
        rw [cohom_map_comp F 0 (eqToHom hI.symm) (homOfLE inf_le_left)
            (homOfLE (P.openS_anti (hsub_ab1 S))) ya,
          cohom_map_comp F 0 (eqToHom hI.symm) (homOfLE inf_le_right)
            (homOfLE (P.openS_anti (hsub_ab2 S))) yb]
        have hca : (F.cp 0).map
            (homOfLE (P.openS_anti (hsub_ab1 S))).op ya =
          P.h0Equiv (S ∪ {a, b}) (hnab S)
            (inclFinsupp K (expSet_mono (hsub_ab1 S) d)
              (inclFinsupp K (expSet_mono (hsub_a S) d) x)) :=
          P.h0_nat (hna S) (hnab S) (hsub_ab1 S) _
        have hcb : (F.cp 0).map
            (homOfLE (P.openS_anti (hsub_ab2 S))).op yb =
          P.h0Equiv (S ∪ {a, b}) (hnab S)
            (inclFinsupp K (expSet_mono (hsub_ab2 S) d)
              (inclFinsupp K (expSet_mono (hsub_b S) d) x)) :=
          P.h0_nat (hnb S) (hnab S) (hsub_ab2 S) _
        refine Eq.trans hca (Eq.trans ?_ hcb.symm)
        exact congrArg (P.h0Equiv (S ∪ {a, b}) (hnab S))
          ((inclFinsupp_comp K (expSet_mono (hsub_a S) d) (expSet_mono (hsub_ab1 S) d) x).trans
            (inclFinsupp_comp K (expSet_mono (hsub_b S) d) (expSet_mono (hsub_ab2 S) d) x).symm)
      obtain ⟨z, hz⟩ := (hex0 p).mp hp0
      exact ⟨z, (F.toB_eq_iff U V 0 z _ _).mp hz⟩
    choose g hga hgb using hlift
    have hg_inj : Function.Injective g := fun x₁ x₂ h =>
      inclFinsupp_injective K (expSet_mono (hsub_a S) d)
        ((P.h0Equiv _ (hna S)).injective ((hga x₁).symm.trans ((congrArg _ h).trans (hga x₂))))
    have hg_add : ∀ x₁ x₂, g (x₁ + x₂) = g x₁ + g x₂ := fun x₁ x₂ => hto_inj <|
      by
        have hL : (F.cp 0).map (homOfLE le_sup_left).op (g x₁ + g x₂) =
            P.h0Equiv _ (hna S) (inclFinsupp K (expSet_mono (hsub_a S) d) (x₁ + x₂)) :=
          (map_add _ _ _).trans ((congrArg₂ (· + ·) (hga x₁) (hga x₂)).trans
            (((P.h0Equiv _ (hna S)).map_add _ _).symm.trans
              (congrArg (P.h0Equiv _ (hna S)) (Finsupp.mapDomain_add).symm)))
        have hR : (F.cp 0).map (homOfLE le_sup_right).op (g x₁ + g x₂) =
            P.h0Equiv _ (hnb S) (inclFinsupp K (expSet_mono (hsub_b S) d) (x₁ + x₂)) :=
          (map_add _ _ _).trans ((congrArg₂ (· + ·) (hgb x₁) (hgb x₂)).trans
            (((P.h0Equiv _ (hnb S)).map_add _ _).symm.trans
              (congrArg (P.h0Equiv _ (hnb S)) (Finsupp.mapDomain_add).symm)))
        exact ((F.toB_eq_iff U V 0 (g (x₁ + x₂)) _ _).mpr ⟨hga _, hgb _⟩).trans
          ((F.toB_eq_iff U V 0 (g x₁ + g x₂) _ _).mpr ⟨hL, hR⟩).symm
    have hg_surj : Function.Surjective g := fun z => by
      let xa := (P.h0Equiv (S ∪ {a}) (hna S)).symm
        ((F.cp 0).map (homOfLE le_sup_left).op z)
      let xb := (P.h0Equiv (S ∪ {b}) (hnb S)).symm
        ((F.cp 0).map (homOfLE le_sup_right).op z)
      have heq_ab : inclFinsupp K (expSet_mono (hsub_ab1 S) d) xa =
          inclFinsupp K (expSet_mono (hsub_ab2 S) d) xb := by
        apply (P.h0Equiv (S ∪ {a, b}) (hnab S)).injective
        rw [← P.h0_nat (hna S) (hnab S) (hsub_ab1 S),
          ← P.h0_nat (hnb S) (hnab S) (hsub_ab2 S),
          AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
        have hL := Functor.map_comp_apply (F.cp 0)
          (homOfLE (le_sup_left : U ≤ U ⊔ V)).op (homOfLE (P.openS_anti (hsub_ab1 S))).op z
        have hR := Functor.map_comp_apply (F.cp 0)
          (homOfLE (le_sup_right : V ≤ U ⊔ V)).op (homOfLE (P.openS_anti (hsub_ab2 S))).op z
        exact hL.symm.trans ((by rw [← op_comp, ← op_comp]; rfl : _ = _).trans hR)
      let x : expSet S d →₀ K := projFinsupp K xa
      have hxa : inclFinsupp K (expSet_mono (hsub_a S) d) x = xa := by
        ext ⟨e, he⟩
        by_cases heS : e ∈ expSet S d
        · rw [inclFinsupp_apply_mem K (expSet_mono (hsub_a S) d) x ⟨e, heS⟩]
          exact projFinsupp_apply_of_subset K (expSet_mono (hsub_a S) d) xa ⟨e, heS⟩
        · have h0lhs : (inclFinsupp K (expSet_mono (hsub_a S) d) x) ⟨e, he⟩ = 0 :=
            inclFinsupp_apply_notMem K (expSet_mono (hsub_a S) d) x ⟨e, he⟩ heS
          rw [h0lhs]
          have hnotb : e ∉ expSet (S ∪ {b}) d := fun heb => heS ⟨he.1, fun j hj => by
            by_cases hja : j = a
            · subst hja
              exact heb.2 j (by simp [haS, hab])
            · exact he.2 j (by simp [hj, hja])⟩
          have h1 := DFunLike.congr_fun heq_ab ⟨e, expSet_mono (hsub_ab1 S) d he⟩
          have hl : (inclFinsupp K (expSet_mono (hsub_ab1 S) d) xa)
              ⟨e, expSet_mono (hsub_ab1 S) d he⟩ = xa ⟨e, he⟩ :=
            inclFinsupp_apply_mem K (expSet_mono (hsub_ab1 S) d) xa ⟨e, he⟩
          have hr : (inclFinsupp K (expSet_mono (hsub_ab2 S) d) xb)
              ⟨e, expSet_mono (hsub_ab1 S) d he⟩ = 0 :=
            inclFinsupp_apply_notMem K (expSet_mono (hsub_ab2 S) d) xb _ hnotb
          exact (hl.symm.trans (h1.trans hr)).symm
      have hxb : inclFinsupp K (expSet_mono (hsub_b S) d) x = xb := by
        apply inclFinsupp_injective K (expSet_mono (hsub_ab2 S) d)
        rw [← heq_ab, ← hxa, inclFinsupp_comp, inclFinsupp_comp]
      refine ⟨x, hto_inj ?_⟩
      exact (AddCommGrpCat.biprodIsoProd (F.H' 0 U) (F.H' 0 V)).addCommGroupIsoToAddEquiv.injective <|
        Prod.ext
          ((F.toB_fst U V 0 _).trans ((hga x).trans ((congrArg _ hxa).trans
            ((AddEquiv.apply_symm_apply _ _).trans (F.toB_fst U V 0 z).symm))))
          ((F.toB_snd U V 0 _).trans ((hgb x).trans ((congrArg _ hxb).trans
            ((AddEquiv.apply_symm_apply _ _).trans (F.toB_snd U V 0 z).symm))))
    let eUV : (expSet S d →₀ K) ≃+ F.H' 0 (U ⊔ V) :=
      AddEquiv.ofBijective (AddMonoidHom.mk' g hg_add) ⟨hg_inj, hg_surj⟩
    let isoW : F.H' 0 (U ⊔ V) ≃+ F.H' 0 (P.openW S {a, b}) :=
      ((F.cp 0).mapIso (eqToIso (hUeq S)).op).addCommGroupIsoToAddEquiv
    refine ⟨eUV.trans isoW, fun x => ?_, fun x => ?_⟩
    · change ((F.cp 0).map (eqToHom (hUeq S)).op ≫
        (F.cp 0).map (homOfLE _).op) (g x) = _
      rw [← Functor.map_comp, ← op_comp,
        Subsingleton.elim (_ ≫ _) (homOfLE (le_sup_left : U ≤ U ⊔ V))]
      exact hga x
    · change ((F.cp 0).map (eqToHom (hUeq S)).op ≫
        (F.cp 0).map (homOfLE _).op) (g x) = _
      rw [← Functor.map_comp, ← op_comp,
        Subsingleton.elim (_ ≫ _) (homOfLE (le_sup_right : V ≤ U ⊔ V))]
      exact hgb x
  choose e0 he0 he0b using mk_e0
  refine ⟨⟨e0, ?_, fun S hST u hu x => ?_⟩, ?_, ?_⟩
  · intro S₁ S₂ h1 h2 hsub x
    have hcomm : ∀ z : F.H' 0 (P.openW S₂ {a, b}),
        (F.cp 0).map
          (homOfLE (hUeq S₂ ▸ le_sup_left : P.openS (S₂ ∪ {a}) ≤ P.openW S₂ {a, b})).op z =
        (F.cp 0).map
          (homOfLE (hUeq S₂ ▸ le_sup_left)).op
            (e0 S₂ h2 (inclFinsupp K (expSet_mono hsub d) x)) →
        z = e0 S₂ h2 (inclFinsupp K (expSet_mono hsub d) x) := by
      intro z hz
      obtain ⟨y, rfl⟩ := (e0 S₂ h2).surjective z
      rw [he0 S₂ h2, he0 S₂ h2] at hz
      exact congrArg (e0 S₂ h2)
        (inclFinsupp_injective K (expSet_mono (hsub_a S₂) d)
          ((P.h0Equiv _ (hna S₂)).injective hz))
    apply hcomm
    rw [he0 S₂ h2, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
    have hsub_ua : S₁ ∪ {a} ⊆ S₂ ∪ {a} := Finset.union_subset_union_left hsub
    rw [show (homOfLE _ ≫ homOfLE (P.openW_anti_S hsub {a, b})) =
        homOfLE (P.openS_anti hsub_ua) ≫
          homOfLE (hUeq S₁ ▸ le_sup_left : P.openS (S₁ ∪ {a}) ≤ P.openW S₁ {a, b}) from
        Subsingleton.elim _ _,
      op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    refine (congrArg _ (he0 S₁ h1 x)).trans ?_
    refine (P.h0_nat (hna S₁) (hna S₂) hsub_ua _).trans (congrArg _ ?_)
    rw [inclFinsupp_comp, inclFinsupp_comp]
  · rcases Finset.mem_insert.mp hu with rfl | hub
    · exact he0 S hST x
    · obtain rfl := Finset.mem_singleton.mp hub
      exact he0b S hST x
  · intro S _ i hi hne
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = m + 2 := ⟨i - 2, by omega⟩
    rw [hUeq S]
    exact F.subsingleton_succ (P.openS (S ∪ {a})) (P.openS (S ∪ {b})) (m + 1)
      ((hIeq S).symm ▸ P.acyclic (S ∪ {a, b}) (hnab S) m)
      (P.acyclic (S ∪ {a}) (hna S) (m + 1))
      (P.acyclic (S ∪ {b}) (hnb S) (m + 1))
  · have hsub_neg : ∀ S : Finset (Fin 5), negExpSet S {a, b} d ⊆ expSet (S ∪ {a, b}) d :=
      fun S e ⟨h1, _, h3⟩ => ⟨h1, h3⟩
    have mk_e1 : ∀ (S : Finset (Fin 5)), Disjoint S {a, b} →
        ∃ e1 : (negExpSet S {a, b} d →₀ K) ≃+ F.H' 1 (P.openW S {a, b}),
          ∀ y : expSet (S ∪ {a, b}) d →₀ K,
            e1 (projFinsupp K y) =
              (F.cp 1).map (eqToHom (hUeq S)).op
                (F.del (P.openS (S ∪ {a})) (P.openS (S ∪ {b})) 0
                  ((F.cp 0).map (eqToHom (hIeq S)).op
                    (P.h0Equiv (S ∪ {a, b}) (hnab S) y))) := by
      intro S hST
      let U := P.openS (S ∪ {a})
      let V := P.openS (S ∪ {b})
      let isoI : (expSet (S ∪ {a, b}) d →₀ K) ≃+ F.H' 0 (U ⊓ V) :=
        (P.h0Equiv (S ∪ {a, b}) (hnab S)).trans
          ((F.cp 0).mapIso (eqToIso (hIeq S)).op).addCommGroupIsoToAddEquiv
      let isoW : F.H' 1 (U ⊔ V) ≃+ F.H' 1 (P.openW S {a, b}) :=
        ((F.cp 1).mapIso (eqToIso (hUeq S)).op).addCommGroupIsoToAddEquiv
      have hex1 := (F.ex_fd U V 0)
      have hex2 := (F.ex_dt U V 0)
      have hδ_surj : Function.Surjective (F.del U V 0) := fun c =>
        (hex2 c).mp (by
          apply (AddCommGrpCat.biprodIsoProd _ _).addCommGroupIsoToAddEquiv.injective
          rw [map_zero]
          exact Prod.ext ((P.acyclic _ (hna S) 0).elim _ _) ((P.acyclic _ (hnb S) 0).elim _ _))
      let pr : F.H' 0 (U ⊓ V) →+ (negExpSet S {a, b} d →₀ K) :=
        (projFinsupp K).comp isoI.symm.toAddMonoidHom
      have hpr_surj : Function.Surjective pr :=
        (projFinsupp_surjective K (hsub_neg S)).comp isoI.symm.surjective
      have hker : ∀ z : F.H' 0 (U ⊓ V), pr z = 0 ↔ ∃ p, F.fromB U V 0 p = z := by
        intro z
        obtain ⟨y, rfl⟩ := isoI.surjective z
        have hpry : pr (isoI y) = projFinsupp K (C := negExpSet S {a, b} d) y := by
          change projFinsupp K (isoI.symm (isoI y)) = _; rw [AddEquiv.symm_apply_apply]
        rw [hpry]
        have hfb : ∀ (ya : expSet (S ∪ {a}) d →₀ K) (yb : expSet (S ∪ {b}) d →₀ K),
            F.fromB U V 0 ((AddCommGrpCat.biprodIsoProd _ _).inv
              ⟨P.h0Equiv _ (hna S) ya, P.h0Equiv _ (hnb S) yb⟩) =
            isoI (inclFinsupp K (expSet_mono (hsub_ab1 S) d) ya -
              inclFinsupp K (expSet_mono (hsub_ab2 S) d) yb) := fun ya yb => by
          refine (F.fromB_pair U V 0 _ _).trans ?_
          rw [
            map_sub]
          congr 1
          · change _ = (F.cp 0).map (eqToHom (hIeq S)).op
              (P.h0Equiv _ (hnab S) (inclFinsupp K (expSet_mono (hsub_ab1 S) d) ya))
            rw [← P.h0_nat (hna S) (hnab S) (hsub_ab1 S) ya]
            exact (cohom_map_comp F 0 (eqToHom (hIeq S)) (homOfLE (P.openS_anti (hsub_ab1 S)))
              (homOfLE inf_le_left) _).symm
          · change _ = (F.cp 0).map (eqToHom (hIeq S)).op
              (P.h0Equiv _ (hnab S) (inclFinsupp K (expSet_mono (hsub_ab2 S) d) yb))
            rw [← P.h0_nat (hnb S) (hnab S) (hsub_ab2 S) yb]
            exact (cohom_map_comp F 0 (eqToHom (hIeq S)) (homOfLE (P.openS_anti (hsub_ab2 S)))
              (homOfLE inf_le_right) _).symm
        have hproj_apply : ∀ (w : expSet (S ∪ {a, b}) d →₀ K) (e : negExpSet S {a, b} d),
          (projFinsupp K w) e = w ⟨e.1, hsub_neg S e.2⟩ :=
        projFinsupp_apply_of_subset K (hsub_neg S)
        constructor
        · intro h0
          have hmem_or : ∀ u : expSet (S ∪ {a, b}) d, y u ≠ 0 →
              u.1 ∈ expSet (S ∪ {a}) d ∨ u.1 ∈ expSet (S ∪ {b}) d := fun u hyu => by
            by_contra hnor
            have huneg : u.1 ∈ negExpSet S {a, b} d := by
              refine ⟨u.2.1, fun t ht => ?_, u.2.2⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with hta | htb
              · rw [hta]; apply lt_of_not_ge; intro hgea
                exact hnor (Or.inr ⟨u.2.1, fun j hj => by
                  by_cases hja : j = a
                  · exact hja.symm ▸ hgea
                  · exact u.2.2 j (fun hmem => by
                      rcases Finset.mem_union.mp hmem with hjS | hjab
                      · exact hj (Finset.mem_union_left _ hjS)
                      · rcases Finset.mem_insert.mp hjab with h1 | h2
                        · exact hja h1
                        · exact hj (Finset.mem_union_right _ h2))⟩)
              · rw [htb]; apply lt_of_not_ge; intro hgeb
                exact hnor (Or.inl ⟨u.2.1, fun j hj => by
                  by_cases hjb : j = b
                  · exact hjb.symm ▸ hgeb
                  · exact u.2.2 j (fun hmem => by
                      rcases Finset.mem_union.mp hmem with hjS | hjab
                      · exact hj (Finset.mem_union_left _ hjS)
                      · rcases Finset.mem_insert.mp hjab with h1 | h2
                        · exact hj (Finset.mem_union_right _ (Finset.mem_singleton.mpr h1))
                        · exact hjb (Finset.mem_singleton.mp h2))⟩)
            have := hproj_apply y ⟨u.1, huneg⟩
            rw [h0, Finsupp.coe_zero, Pi.zero_apply] at this
            exact hyu this.symm
          let ya : expSet (S ∪ {a}) d →₀ K :=
            y.support.sum fun u =>
              if hu : u.1 ∈ expSet (S ∪ {a}) d then Finsupp.single ⟨u.1, hu⟩ (y u) else 0
          let yb : expSet (S ∪ {b}) d →₀ K :=
            y.support.sum fun u =>
              if _ : u.1 ∈ expSet (S ∪ {a}) d then 0
              else if hb : u.1 ∈ expSet (S ∪ {b}) d then Finsupp.single ⟨u.1, hb⟩ (-y u)
              else 0
          refine ⟨(AddCommGrpCat.biprodIsoProd _ _).inv
            ⟨P.h0Equiv _ (hna S) ya, P.h0Equiv _ (hnb S) yb⟩, ?_⟩
          rw [hfb ya yb]
          congr 1
          have hsum_eq : inclFinsupp K (expSet_mono (hsub_ab1 S) d) ya -
              inclFinsupp K (expSet_mono (hsub_ab2 S) d) yb =
              y.sum fun u c => Finsupp.single u c := by
            change inclFinsupp K (expSet_mono (hsub_ab1 S) d) ya -
                inclFinsupp K (expSet_mono (hsub_ab2 S) d) yb =
              ∑ u ∈ y.support, Finsupp.single u (y u)
            simp only [ya, yb, map_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun u hu => ?_
            by_cases hua : u.1 ∈ expSet (S ∪ {a}) d
            · rw [dif_pos hua, dif_pos hua, map_zero, sub_zero,
                inclFinsupp, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
            · have hub := (hmem_or u (Finsupp.mem_support_iff.mp hu)).resolve_left hua
              rw [dif_neg hua, dif_neg hua, dif_pos hub, map_zero, zero_sub,
                inclFinsupp, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single,
                Finsupp.single_neg, neg_neg]
          rw [hsum_eq, Finsupp.sum_single]
        · rintro ⟨p, hp⟩
          obtain ⟨⟨za, zb⟩, rfl⟩ :=
            (AddCommGrpCat.biprodIsoProd (F.H' 0 U) (F.H' 0 V)).addCommGroupIsoToAddEquiv.symm.surjective p
          obtain ⟨ya, rfl⟩ := (P.h0Equiv _ (hna S)).surjective za
          obtain ⟨yb, rfl⟩ := (P.h0Equiv _ (hnb S)).surjective zb
          have hy := isoI.injective ((hfb ya yb).symm.trans hp)
          ext e
          rw [hproj_apply, ← hy, Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply]
          have ha0 : (inclFinsupp K (expSet_mono (hsub_ab1 S) d) ya) ⟨e.1, hsub_neg S e.2⟩ = 0 :=
            Finsupp.mapDomain_of_notMem_range ya _ fun ⟨⟨e', he'⟩, h⟩ =>
              not_lt.mpr (he'.2 b (by
                have hbS : b ∉ S := fun hs => Finset.disjoint_left.mp hST hs (by simp)
                simp [hbS, hab.symm]))
                (by have he : e' = e.1 := congrArg Subtype.val h; exact he ▸ e.2.2.1 b (by simp))
          have hb0 : (inclFinsupp K (expSet_mono (hsub_ab2 S) d) yb) ⟨e.1, hsub_neg S e.2⟩ = 0 :=
            Finsupp.mapDomain_of_notMem_range yb _ fun ⟨⟨e', he'⟩, h⟩ =>
              not_lt.mpr (he'.2 a (by
                have haS : a ∉ S := fun hs => Finset.disjoint_left.mp hST hs (by simp)
                simp [haS, hab]))
                (by have he : e' = e.1 := congrArg Subtype.val h; exact he ▸ e.2.2.1 a (by simp))
          rw [ha0, hb0, sub_self]
      let e1UV : (negExpSet S {a, b} d →₀ K) ≃+ F.H' 1 (U ⊔ V) :=
        cokerAddEquiv (F.fromB U V 0).hom (F.del U V 0).hom pr
          hex1 hδ_surj hpr_surj hker
      refine ⟨e1UV.trans isoW, fun y => ?_⟩
      have hpry : pr (isoI y) = projFinsupp K y := by
        change projFinsupp K (isoI.symm (isoI y)) = _; rw [AddEquiv.symm_apply_apply]
      rw [← hpry]
      exact congrArg isoW (cokerAddEquiv_apply (F.fromB U V 0).hom (F.del U V 0).hom
        pr hex1 hδ_surj hpr_surj hker (isoI y))
    choose e1 he1 using mk_e1
    refine ⟨e1, fun {S₁ S₂} h1 h2 hsub x => ?_⟩
    let y₁ : expSet (S₁ ∪ {a, b}) d →₀ K := inclFinsupp K (hsub_neg S₁) x
    have hpy₁ : projFinsupp K y₁ = x := projFinsupp_inclFinsupp_self K (hsub_neg S₁) x
    have hsub_uab : S₁ ∪ {a, b} ⊆ S₂ ∪ {a, b} := Finset.union_subset_union_left hsub
    have hpy₂ : projFinsupp K (inclFinsupp K (expSet_mono hsub_uab d) y₁) =
        inclFinsupp K (negExpSet_mono hsub d) x := by
      have hc : inclFinsupp K (expSet_mono hsub_uab d) y₁ =
          inclFinsupp K (le_trans (hsub_neg S₁) (expSet_mono hsub_uab d)) x := by
        exact Finsupp.mapDomain_comp.symm
      rw [hc]; exact projFinsupp_inclFinsupp K _ (negExpSet_mono hsub d) x
    conv_lhs => rw [← hpy₁]
    conv_rhs => rw [← hpy₂]
    rw [he1 S₁ h1, he1 S₂ h2]
    have hUle : P.openS (S₂ ∪ {a}) ≤ P.openS (S₁ ∪ {a}) :=
      P.openS_anti (Finset.union_subset_union_left hsub)
    have hVle : P.openS (S₂ ∪ {b}) ≤ P.openS (S₁ ∪ {b}) :=
      P.openS_anti (Finset.union_subset_union_left hsub)
    have hnat := ConcreteCategory.congr_hom (F.del_nat hUle hVle 0)
      ((F.cp 0).map (eqToHom (hIeq S₁)).op
        (P.h0Equiv (S₁ ∪ {a, b}) (hnab S₁) y₁))
    refine (cohom_map_comp F 1 (homOfLE (P.openW_anti_S hsub {a, b})) (eqToHom (hUeq S₁))
      (homOfLE (le_trans (P.openW_anti_S hsub {a, b}) (hUeq S₁).le)) _).trans ?_
    refine (cohom_map_comp F 1 (eqToHom (hUeq S₂)) (homOfLE (sup_le_sup hUle hVle))
      (homOfLE (le_trans (P.openW_anti_S hsub {a, b}) (hUeq S₁).le)) _).symm.trans ?_
    refine (congrArg ((F.cp 1).map (eqToHom (hUeq S₂)).op) hnat).trans ?_
    apply congrArg ((F.cp 1).map (eqToHom (hUeq S₂)).op)
    apply congrArg
      (F.del (P.openS (S₂ ∪ {a})) (P.openS (S₂ ∪ {b})) 0)
    refine (cohom_map_comp F 0 (homOfLE (inf_le_inf hUle hVle)) (eqToHom (hIeq S₁))
      (homOfLE (le_trans (inf_le_inf hUle hVle) (hIeq S₁).le)) _).trans ?_
    refine (cohom_map_comp F 0 (eqToHom (hIeq S₂))
      (homOfLE (P.openS_anti hsub_uab))
      (homOfLE (le_trans (inf_le_inf hUle hVle) (hIeq S₁).le)) _).symm.trans ?_
    exact congrArg ((F.cp 0).map (eqToHom (hIeq S₂)).op)
      (P.h0_nat (hnab S₁) (hnab S₂) hsub_uab y₁)

lemma mv_step_top {K : Type} [Field K] {X : TopCat.{0}} {d : ℤ}
    {F : MVTheory X}
    (P : ChartPackage K X d F) (m : ℕ)
    (T : Finset (Fin 5)) (t : Fin 5) (htT : t ∈ T)
    (hzero' : ∀ S : Finset (Fin 5), Disjoint S (T.erase t) → ∀ i : ℕ, 1 ≤ i → i ≠ m + 1 →
      Subsingleton (F.H' i (P.openW S (T.erase t))))
    (em' : ∀ S : Finset (Fin 5), Disjoint S (T.erase t) →
      (negExpSet S (T.erase t) d →₀ K) ≃+ F.H' (m + 1) (P.openW S (T.erase t)))
    (hem' : ∀ {S₁ S₂ : Finset (Fin 5)} (h1 : Disjoint S₁ (T.erase t))
      (h2 : Disjoint S₂ (T.erase t)) (hsub : S₁ ⊆ S₂) (x : negExpSet S₁ (T.erase t) d →₀ K),
      (F.cp (m + 1)).map
        (homOfLE (P.openW_anti_S hsub (T.erase t))).op (em' S₁ h1 x) =
      em' S₂ h2 (inclFinsupp K (negExpSet_mono hsub d) x))
    (hUeq : ∀ S : Finset (Fin 5), P.openW S T = P.openW S (T.erase t) ⊔ P.openS (S ∪ {t}))
    (hIeq : ∀ S : Finset (Fin 5),
      P.openW S (T.erase t) ⊓ P.openS (S ∪ {t}) = P.openW (S ∪ {t}) (T.erase t))
    (hfb_m : ∀ (S : Finset (Fin 5)) (hST : Disjoint S T)
      (x : negExpSet S (T.erase t) d →₀ K) (y : F.H' (m + 1) (P.openS (S ∪ {t}))),
      F.fromB (P.openW S (T.erase t)) (P.openS (S ∪ {t})) (m + 1) ((AddCommGrpCat.biprodIsoProd _ _).inv
          ⟨em' S (Finset.disjoint_of_subset_right (Finset.erase_subset t T) hST) x, y⟩) =
      (F.cp (m + 1)).map (eqToHom (hIeq S)).op
        (em' (S ∪ {t}) (by
          rw [Finset.disjoint_union_left]
          exact ⟨Finset.disjoint_of_subset_right (Finset.erase_subset t T) hST,
            Finset.disjoint_singleton_left.mpr (Finset.notMem_erase t T)⟩)
          (inclFinsupp K (negExpSet_mono Finset.subset_union_left d) x))) :
    ∃ (ek : ∀ S : Finset (Fin 5), Disjoint S T →
        (negExpSet S T d →₀ K) ≃+ F.H' (m + 2) (P.openW S T)),
      ∀ {S₁ S₂ : Finset (Fin 5)} (h1 : Disjoint S₁ T) (h2 : Disjoint S₂ T)
        (hsub : S₁ ⊆ S₂) (x : negExpSet S₁ T d →₀ K),
        (F.cp (m + 2)).map (homOfLE (P.openW_anti_S hsub T)).op (ek S₁ h1 x) =
          ek S₂ h2 (inclFinsupp K (negExpSet_mono hsub d) x) := by
  classical
  let T' : Finset (Fin 5) := T.erase t
  have hnt : ∀ S : Finset (Fin 5), (S ∪ {t}).Nonempty :=
    fun _ => ⟨t, Finset.mem_union_right _ (Finset.mem_singleton_self t)⟩
  have hdisj' : ∀ {S : Finset (Fin 5)}, Disjoint S T → Disjoint S T' :=
    fun h => Finset.disjoint_of_subset_right (Finset.erase_subset t T) h
  have hdisj_t : ∀ {S : Finset (Fin 5)}, Disjoint S T → Disjoint (S ∪ {t}) T' := fun h => by
    rw [Finset.disjoint_union_left]
    exact ⟨hdisj' h, Finset.disjoint_singleton_left.mpr (Finset.notMem_erase t T)⟩
  have hsub_t : ∀ S : Finset (Fin 5), S ⊆ S ∪ {t} := fun _ => Finset.subset_union_left
  have hsub_neg : ∀ S : Finset (Fin 5), negExpSet S T d ⊆ negExpSet (S ∪ {t}) T' d :=
    fun S e ⟨h1, h2, h3⟩ =>
      ⟨h1, fun u hu => h2 u (Finset.erase_subset t T hu), fun j hj => h3 j (by
        intro hjST
        apply hj
        rcases Finset.mem_union.mp hjST with hjS | hjT
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hjS)
        · by_cases hjt : j = t
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [hjt]))
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hjt, hjT⟩))⟩
  have mk_ek : ∀ (S : Finset (Fin 5)) (hST : Disjoint S T),
      ∃ ek : (negExpSet S T d →₀ K) ≃+ F.H' (m + 2) (P.openW S T),
        ∀ y : negExpSet (S ∪ {t}) T' d →₀ K,
          ek (projFinsupp K y) =
            (F.cp (m + 2)).map (eqToHom (hUeq S)).op
              (F.del (P.openW S T') (P.openS (S ∪ {t})) (m + 1)
                ((F.cp (m + 1)).map (eqToHom (hIeq S)).op
                  (em' (S ∪ {t}) (hdisj_t hST) y))) := by
    intro S hST
    have htS : t ∉ S := fun hs => Finset.disjoint_left.mp hST hs htT
    let U := P.openW S T'
    let V := P.openS (S ∪ {t})
    let isoI : (negExpSet (S ∪ {t}) T' d →₀ K) ≃+ F.H' (m + 1) (U ⊓ V) :=
      (em' (S ∪ {t}) (hdisj_t hST)).trans
        ((F.cp (m + 1)).mapIso (eqToIso (hIeq S)).op).addCommGroupIsoToAddEquiv
    let isoW : F.H' (m + 2) (U ⊔ V) ≃+ F.H' (m + 2) (P.openW S T) :=
      ((F.cp (m + 2)).mapIso (eqToIso (hUeq S)).op).addCommGroupIsoToAddEquiv
    have hex1 := (F.ex_fd U V (m + 1))
    have hex2 := (F.ex_dt U V (m + 1))
    have hU2 : Subsingleton (F.H' (m + 2) U) :=
      hzero' S (hdisj' hST) (m + 2) (by omega) (by omega)
    have hV2 : Subsingleton (F.H' (m + 2) V) := P.acyclic (S ∪ {t}) (hnt S) (m + 1)
    have hδ_surj : Function.Surjective (F.del U V (m + 1)) := fun z =>
      (hex2 z).mp (by apply (AddCommGrpCat.biprodIsoProd _ _).addCommGroupIsoToAddEquiv.injective; exact Prod.ext (hU2.elim _ _) (hV2.elim _ _))
    let pr : F.H' (m + 1) (U ⊓ V) →+ (negExpSet S T d →₀ K) :=
      ((projFinsupp K : (negExpSet (S ∪ {t}) T' d →₀ K) →+ (negExpSet S T d →₀ K))).comp isoI.symm.toAddMonoidHom
    have hpr_surj : Function.Surjective pr := fun x =>
      ⟨isoI (inclFinsupp K (hsub_neg S) x), by
        exact (congrArg (projFinsupp K) (isoI.symm_apply_apply _)).trans (projFinsupp_inclFinsupp_self K (hsub_neg S) x)⟩
    have hproj_apply : ∀ (w : negExpSet (S ∪ {t}) T' d →₀ K) (e : negExpSet S T d),
        (projFinsupp K : (negExpSet (S ∪ {t}) T' d →₀ K) →+ (negExpSet S T d →₀ K)) w e = w ⟨e.1, hsub_neg S e.2⟩ :=
      fun w e => projFinsupp_apply_of_subset K (hsub_neg S) w e
    have hpart : ∀ e, e ∈ negExpSet (S ∪ {t}) T' d →
        (e ∈ negExpSet S T d ↔ e ∉ negExpSet S T' d) := fun e ⟨he1, he2, he3⟩ => by
      constructor
      · intro ⟨_, hT, _⟩ ⟨_, _, h3'⟩
        exact not_lt.mpr (h3' t (fun h => (Finset.mem_union.mp h).elim (fun hs => htS hs) (Finset.notMem_erase t T))) (hT t htT)
      · intro hnot
        have het : e t < 0 := by
          by_contra hge
          apply hnot
          refine ⟨he1, he2, fun j hj => ?_⟩
          by_cases hjt : j = t
          · subst hjt; omega
          · exact he3 j fun h => hj (by
              rcases Finset.mem_union.mp h with hs | ht'
              · exact Finset.mem_union_left _ (by
                  rcases Finset.mem_union.mp hs with hs | hjt'
                  · exact hs
                  · exact absurd (Finset.mem_singleton.mp hjt') hjt)
              · exact Finset.mem_union_right _ ht')
        refine ⟨he1, fun u hu => ?_, fun j hj => he3 j fun h => hj (by
          rcases Finset.mem_union.mp h with hs | ht'
          · rcases Finset.mem_union.mp hs with hs | hjt
            · exact Finset.mem_union_left _ hs
            · exact Finset.mem_union_right _ ((Finset.mem_singleton.mp hjt) ▸ htT)
          · exact Finset.mem_union_right _ (Finset.erase_subset t T ht'))⟩
        by_cases hut : u = t
        · exact hut ▸ het
        · exact he2 u (Finset.mem_erase.mpr ⟨hut, hu⟩)
    have hker : ∀ z : F.H' (m + 1) (U ⊓ V),
        pr z = 0 ↔ z ∈ Set.range (F.fromB U V (m + 1)) := fun z => by
      obtain ⟨y, rfl⟩ := isoI.surjective z
      have hpry : pr (isoI y) = (projFinsupp K : (negExpSet (S ∪ {t}) T' d →₀ K) →+ (negExpSet S T d →₀ K)) y :=
        congrArg (projFinsupp K) (isoI.symm_apply_apply y)
      rw [hpry]
      constructor
      · intro h0
        let x : negExpSet S T' d →₀ K := projFinsupp K y
        refine ⟨(AddCommGrpCat.biprodIsoProd _ _).inv ⟨em' S (hdisj' hST) x, 0⟩,
          (hfb_m S hST x 0).trans ?_⟩
        change isoI (inclFinsupp K (negExpSet_mono (hsub_t S) d) x) = isoI y
        congr 1
        have hx_eq : inclFinsupp K (negExpSet_mono (hsub_t S) d) x =
            y.sum fun u c => Finsupp.single u c := by
          have hy_sum : y = y.support.sum fun u => Finsupp.single u (y u) :=
            (Finsupp.sum_single y).symm
          change inclFinsupp K _ (projFinsupp K y) =
            y.support.sum fun u => Finsupp.single u (y u)
          conv_lhs => rw [hy_sum]
          simp only [map_sum]
          refine Finset.sum_congr rfl fun u hu => ?_
          by_cases hu' : u.1 ∈ negExpSet S T' d
          · simp [projFinsupp, dif_pos hu', inclFinsupp]
          · have huT : u.1 ∈ negExpSet S T d := (hpart u.1 u.2).mpr hu'
            have := hproj_apply y ⟨u.1, huT⟩
            rw [h0, Finsupp.coe_zero, Pi.zero_apply] at this
            exact absurd this.symm (Finsupp.mem_support_iff.mp hu)
        exact hx_eq.trans (Finsupp.sum_single y)
      · rintro ⟨p, hp⟩
        obtain ⟨⟨zu, zv⟩, rfl⟩ :=
          (AddCommGrpCat.biprodIsoProd _ _).addCommGroupIsoToAddEquiv.symm.surjective p
        obtain ⟨x, rfl⟩ := (em' S (hdisj' hST)).surjective zu
        have hy := isoI.injective ((hfb_m S hST x zv).symm.trans hp)
        ext e
        rw [hproj_apply, ← hy, Finsupp.coe_zero, Pi.zero_apply]
        exact Finsupp.mapDomain_of_notMem_range x _
          fun ⟨⟨e', he'⟩, h⟩ =>
            ((hpart e.1 (hsub_neg S e.2)).mp e.2) (by have he : e' = e.1 := congrArg Subtype.val h; exact he ▸ he')
    let ekUV : (negExpSet S T d →₀ K) ≃+ F.H' (m + 2) (U ⊔ V) :=
      cokerAddEquiv (F.fromB U V (m + 1)).hom (F.del U V (m + 1)).hom
        pr hex1 hδ_surj hpr_surj hker
    refine ⟨ekUV.trans isoW, fun y => ?_⟩
    have hpry : pr (isoI y) = projFinsupp K y :=
      congrArg (projFinsupp K) (isoI.symm_apply_apply y)
    exact congrArg isoW ((congrArg ekUV hpry.symm).trans
      (cokerAddEquiv_apply (F.fromB U V (m + 1)).hom
        (F.del U V (m + 1)).hom pr hex1 hδ_surj hpr_surj hker (isoI y)))
  choose ek hek using mk_ek
  refine ⟨ek, fun {S₁ S₂} h1 h2 hsub x => ?_⟩
  let y₁ : negExpSet (S₁ ∪ {t}) T' d →₀ K := inclFinsupp K (hsub_neg S₁) x
  have hpy₁ : projFinsupp K y₁ = x := projFinsupp_inclFinsupp_self K (hsub_neg S₁) x
  have hsub_ut : S₁ ∪ {t} ⊆ S₂ ∪ {t} := Finset.union_subset_union_left hsub
  have hpy₂ : projFinsupp K (inclFinsupp K (negExpSet_mono hsub_ut d) y₁) =
      inclFinsupp K (negExpSet_mono hsub d) x := by
    have hc : inclFinsupp K (negExpSet_mono hsub_ut d) y₁ =
        inclFinsupp K (le_trans (hsub_neg S₁) (negExpSet_mono hsub_ut d)) x :=
      inclFinsupp_comp K (hsub_neg S₁) (negExpSet_mono hsub_ut d) x
    rw [hc]; exact projFinsupp_inclFinsupp K _ (negExpSet_mono hsub d) x
  conv_lhs => rw [← hpy₁]
  conv_rhs => rw [← hpy₂]
  rw [hek S₁ h1, hek S₂ h2]
  have hUle : P.openW S₂ T' ≤ P.openW S₁ T' := P.openW_anti_S hsub T'
  have hVle : P.openS (S₂ ∪ {t}) ≤ P.openS (S₁ ∪ {t}) := P.openS_anti hsub_ut
  have hnat := ConcreteCategory.congr_hom (F.del_nat hUle hVle (m + 1))
    ((F.cp (m + 1)).map (eqToHom (hIeq S₁)).op
      (em' (S₁ ∪ {t}) (hdisj_t h1) y₁))
  refine (cohom_map_comp F (m + 2) (homOfLE (P.openW_anti_S hsub T)) (eqToHom (hUeq S₁))
    (homOfLE (le_trans (P.openW_anti_S hsub T) (hUeq S₁).le)) _).trans ?_
  refine (cohom_map_comp F (m + 2) (eqToHom (hUeq S₂)) (homOfLE (sup_le_sup hUle hVle))
    (homOfLE (le_trans (P.openW_anti_S hsub T) (hUeq S₁).le)) _).symm.trans ?_
  refine (congrArg ((F.cp (m + 2)).map (eqToHom (hUeq S₂)).op) hnat).trans ?_
  apply congrArg ((F.cp (m + 2)).map (eqToHom (hUeq S₂)).op)
  apply congrArg
    (F.del (P.openW S₂ T') (P.openS (S₂ ∪ {t})) (m + 1))
  refine (cohom_map_comp F (m + 1) (homOfLE (inf_le_inf hUle hVle)) (eqToHom (hIeq S₁))
    (homOfLE (le_trans (inf_le_inf hUle hVle) (hIeq S₁).le)) _).trans ?_
  refine (cohom_map_comp F (m + 1) (eqToHom (hIeq S₂))
    (homOfLE (P.openW_anti_S hsub_ut T'))
    (homOfLE (le_trans (inf_le_inf hUle hVle) (hIeq S₁).le)) _).symm.trans ?_
  exact congrArg ((F.cp (m + 1)).map (eqToHom (hIeq S₂)).op)
    (hem' (hdisj_t h1) (hdisj_t h2) hsub_ut y₁)

lemma mv_step {K : Type} [Field K] {X : TopCat.{0}} {d : ℤ}
    {F : MVTheory X}
    (P : ChartPackage K X d F) (m : ℕ)
    (ih : ∀ T' : Finset (Fin 5), T'.card = m + 2 → MVProp P m T')
    (T : Finset (Fin 5)) (hTcard : T.card = m + 3) :
    MVProp P (m + 1) T := by
  classical
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨t, htT⟩ := hTne
  let T' : Finset (Fin 5) := T.erase t
  have htT' : t ∉ T' := Finset.notMem_erase t T
  have hTins : insert t T' = T := Finset.insert_erase htT
  have hT'card : T'.card = m + 2 := by
    have hce : T'.card = T.card - 1 := Finset.card_erase_of_mem htT
    omega
  obtain ⟨⟨e0', he0', he0'_res⟩, hzero', ⟨em', hem'⟩⟩ := ih T' hT'card
  have hUeq : ∀ S, P.openW S T = P.openW S T' ⊔ P.openS (S ∪ {t}) := fun S => by
    rw [← hTins, P.openW_insert]
  have hIeq : ∀ S, P.openW S T' ⊓ P.openS (S ∪ {t}) = P.openW (S ∪ {t}) T' :=
    fun S => P.openW_inf_openS S T' t
  have hnt : ∀ S : Finset (Fin 5), (S ∪ {t}).Nonempty := fun S => ⟨t, by simp⟩
  have hdisj' : ∀ {S}, Disjoint S T → Disjoint S T' := fun h =>
    Finset.disjoint_of_subset_right (Finset.erase_subset t T) h
  have hdisj_t : ∀ {S}, Disjoint S T → Disjoint (S ∪ {t}) T' := fun h => by
    rw [Finset.disjoint_union_left, Finset.disjoint_singleton_left]
    exact ⟨hdisj' h, htT'⟩
  have hsub_t : ∀ S : Finset (Fin 5), S ⊆ S ∪ {t} := fun _ => Finset.subset_union_left
  obtain ⟨u₀, hu₀T'⟩ := Finset.card_pos.mp (show 0 < T'.card by omega)
  have hfb0 : ∀ (S : Finset (Fin 5)) (hST : Disjoint S T)
      (x₁ : expSet S d →₀ K) (x₂ : expSet (S ∪ {t}) d →₀ K),
      F.fromB (P.openW S T') (P.openS (S ∪ {t})) 0
        ((AddCommGrpCat.biprodIsoProd _ _).inv
          ⟨e0' S (hdisj' hST) x₁, P.h0Equiv (S ∪ {t}) (hnt S) x₂⟩) =
      (F.cp 0).map (eqToHom (hIeq S)).op
        (e0' (S ∪ {t}) (hdisj_t hST) (inclFinsupp K (expSet_mono (hsub_t S) d) x₁ - x₂)) := by
    intro S hST x₁ x₂
    refine (F.fromB_pair (P.openW S T') (P.openS (S ∪ {t})) 0 _ _).trans ?_
    rw [map_sub, map_sub]
    refine congrArg₂ (· - ·) ?_ ?_
    · rw [← he0' (hdisj' hST) (hdisj_t hST) (hsub_t S) x₁]
      exact (cohom_map_comp F 0 (eqToHom (hIeq S)) (homOfLE (P.openW_anti_S (hsub_t S) T'))
        (homOfLE inf_le_left) _).symm
    · apply (ConcreteCategory.bijective_of_isIso ((F.cp 0).map (eqToHom (hIeq S).symm).op)).1
      change (F.cp 0).map (eqToHom (hIeq S).symm).op _ =
        (F.cp 0).map (eqToHom (hIeq S).symm).op _
      have hres_inj : Function.Injective ((F.cp 0).map
          (homOfLE (le_iSup₂ (f := fun v _ => P.openS ((S ∪ {t}) ∪ {v})) u₀ hu₀T')).op) := by
        intro z₁ z₂ hz
        obtain ⟨y₁, rfl⟩ := (e0' (S ∪ {t}) (hdisj_t hST)).surjective z₁
        obtain ⟨y₂, rfl⟩ := (e0' (S ∪ {t}) (hdisj_t hST)).surjective z₂
        rw [he0'_res _ _ u₀ hu₀T', he0'_res _ _ u₀ hu₀T'] at hz
        exact congrArg _ (inclFinsupp_injective K _ ((P.h0Equiv _ _).injective hz))
      apply hres_inj
      have hL1 := cohom_map_comp F 0
        (homOfLE (le_iSup₂ (f := fun v _ => P.openS ((S ∪ {t}) ∪ {v})) u₀ hu₀T'))
        (eqToHom (hIeq S).symm)
        (homOfLE (le_trans (le_iSup₂ (f := fun v _ => P.openS ((S ∪ {t}) ∪ {v})) u₀ hu₀T')
          (hIeq S).ge))
        ((F.cp 0).map (homOfLE inf_le_right).op (P.h0Equiv _ (hnt S) x₂))
      have hL2 := cohom_map_comp F 0
        (homOfLE (le_trans (le_iSup₂ (f := fun v _ => P.openS ((S ∪ {t}) ∪ {v})) u₀ hu₀T')
          (hIeq S).ge))
        (homOfLE inf_le_right)
        (homOfLE (P.openS_anti Finset.subset_union_left))
        (P.h0Equiv _ (hnt S) x₂)
      have hR1 := cohom_map_comp F 0
        (homOfLE (le_iSup₂ (f := fun v _ => P.openS ((S ∪ {t}) ∪ {v})) u₀ hu₀T'))
        (eqToHom (hIeq S).symm)
        (homOfLE (le_trans (le_iSup₂ (f := fun v _ => P.openS ((S ∪ {t}) ∪ {v})) u₀ hu₀T')
          (hIeq S).ge))
        ((F.cp 0).map (eqToHom (hIeq S)).op
          (e0' (S ∪ {t}) (hdisj_t hST) x₂))
      have hR2 := cohom_map_comp F 0
        (homOfLE (le_trans (le_iSup₂ (f := fun v _ => P.openS ((S ∪ {t}) ∪ {v})) u₀ hu₀T')
          (hIeq S).ge))
        (eqToHom (hIeq S))
        (homOfLE (le_iSup₂ (f := fun v _ => P.openS ((S ∪ {t}) ∪ {v})) u₀ hu₀T'))
        (e0' (S ∪ {t}) (hdisj_t hST) x₂)
      exact (hL1.trans (hL2.trans (P.h0_nat (hnt S) _ Finset.subset_union_left x₂))).trans
        (hR1.trans (hR2.trans (he0'_res (S ∪ {t}) (hdisj_t hST) u₀ hu₀T' x₂))).symm
  have hfb0_surj : ∀ (S : Finset (Fin 5)) (hST : Disjoint S T),
      Function.Surjective
        (F.fromB (P.openW S T') (P.openS (S ∪ {t})) 0) := by
    intro S hST z
    obtain ⟨y, rfl⟩ :=
      (((F.cp 0).mapIso (eqToIso (hIeq S)).op).addCommGroupIsoToAddEquiv.surjective z)
    obtain ⟨x₂, rfl⟩ := (e0' (S ∪ {t}) (hdisj_t hST)).surjective y
    refine ⟨(AddCommGrpCat.biprodIsoProd _ _).inv
      ⟨e0' S (hdisj' hST) 0, P.h0Equiv (S ∪ {t}) (hnt S) (-x₂)⟩, ?_⟩
    rw [hfb0 S hST 0 (-x₂), map_zero, zero_sub, neg_neg]
    rfl
  have hδ0_zero : ∀ (S : Finset (Fin 5)) (hST : Disjoint S T),
      F.del (P.openW S T') (P.openS (S ∪ {t})) 0 = 0 := by
    intro S hST
    ext z
    obtain ⟨p, rfl⟩ := hfb0_surj S hST z
    exact ConcreteCategory.congr_hom
      (F.fromB_del _ _ 0) p
  -- 1. Build e0 on P.openW S T
  have mk_e0 : ∀ (S : Finset (Fin 5)) (hST : Disjoint S T),
      ∃ e : (expSet S d →₀ K) ≃+ F.H' 0 (P.openW S T),
        (∀ x, (F.cp 0).map
            (homOfLE (hUeq S ▸ le_sup_left : P.openW S T' ≤ P.openW S T)).op (e x) =
          e0' S (hdisj' hST) x) ∧
        (∀ x, (F.cp 0).map
            (homOfLE (hUeq S ▸ le_sup_right : P.openS (S ∪ {t}) ≤ P.openW S T)).op (e x) =
          P.h0Equiv (S ∪ {t}) (hnt S) (inclFinsupp K (expSet_mono (hsub_t S) d) x)) := by
    intro S hST
    let U := P.openW S T'
    let V := P.openS (S ∪ {t})
    have hto_inj : Function.Injective (F.toB U V 0) := F.toB_zero_inj U V
    have hex0 := (F.ex_tf U V 0)
    have hlift : ∀ x : expSet S d →₀ K, ∃ z : F.H' 0 (U ⊔ V),
        (F.cp 0).map (homOfLE le_sup_left).op z = e0' S (hdisj' hST) x ∧
        (F.cp 0).map (homOfLE le_sup_right).op z =
          P.h0Equiv (S ∪ {t}) (hnt S) (inclFinsupp K (expSet_mono (hsub_t S) d) x) := fun x => by
      let p := (AddCommGrpCat.biprodIsoProd (F.H' 0 U) (F.H' 0 V)).inv
        ⟨e0' S (hdisj' hST) x,
          P.h0Equiv (S ∪ {t}) (hnt S) (inclFinsupp K (expSet_mono (hsub_t S) d) x)⟩
      have hp0 : F.fromB U V 0 p = 0 := by
        refine (hfb0 S hST x (inclFinsupp K (expSet_mono (hsub_t S) d) x)).trans ?_
        rw [sub_self, map_zero]; exact map_zero ((F.cp 0).map (eqToHom (hIeq S)).op).hom
      obtain ⟨z, hz⟩ := (hex0 p).mp hp0
      exact ⟨z, (F.toB_eq_iff U V 0 z _ _).mp hz⟩
    choose g hg1 hg2 using hlift
    have hg_inj : Function.Injective g := fun a b h =>
      (e0' S (hdisj' hST)).injective ((hg1 a).symm.trans ((congrArg _ h).trans (hg1 b)))
    have hg_add : ∀ a b, g (a + b) = g a + g b := fun a b => hto_inj (by
      have hL : (F.cp 0).map (homOfLE le_sup_left).op (g a + g b) =
          e0' S (hdisj' hST) (a + b) := by rw [map_add, hg1, hg1, map_add]
      have hR : (F.cp 0).map (homOfLE le_sup_right).op (g a + g b) =
          P.h0Equiv _ (hnt S) (inclFinsupp K (expSet_mono (hsub_t S) d) (a + b)) :=
        (map_add _ _ _).trans ((congrArg₂ (· + ·) (hg2 a) (hg2 b)).trans
          (((P.h0Equiv _ (hnt S)).map_add _ _).symm.trans
            (congrArg (P.h0Equiv _ (hnt S)) (Finsupp.mapDomain_add).symm)))
      exact ((F.toB_eq_iff U V 0 (g (a + b)) _ _).mpr ⟨hg1 _, hg2 _⟩).trans
        ((F.toB_eq_iff U V 0 (g a + g b) _ _).mpr ⟨hL, hR⟩).symm)
    have hg_surj : Function.Surjective g := fun z => by
      obtain ⟨x₁, hx₁⟩ := (e0' S (hdisj' hST)).surjective
        ((F.cp 0).map (homOfLE le_sup_left).op z)
      obtain ⟨x₂, hx₂⟩ := (P.h0Equiv (S ∪ {t}) (hnt S)).surjective
        ((F.cp 0).map (homOfLE le_sup_right).op z)
      have h0 : F.fromB U V 0 (F.toB U V 0 z) = 0 :=
        ConcreteCategory.congr_hom (F.toB_fromB U V 0) z
      have hto_z : F.toB U V 0 z =
          (AddCommGrpCat.biprodIsoProd (F.H' 0 U) (F.H' 0 V)).inv
            ⟨e0' S (hdisj' hST) x₁, P.h0Equiv (S ∪ {t}) (hnt S) x₂⟩ :=
        (F.toB_eq_iff U V 0 z _ _).mpr ⟨hx₁.symm, hx₂.symm⟩
      have h0' := (hfb0 S hST x₁ x₂).symm.trans (hto_z ▸ h0)
      clear h0; rename' h0' => h0
      have h0I := (ConcreteCategory.bijective_of_isIso
        ((F.cp 0).map (eqToHom (hIeq S)).op)).1
          (h0.trans (map_zero ((F.cp 0).map (eqToHom (hIeq S)).op).hom).symm)
      have hsub0 : inclFinsupp K (expSet_mono (hsub_t S) d) x₁ - x₂ = 0 :=
        (e0' _ (hdisj_t hST)).injective (h0I.trans (map_zero _).symm)
      refine ⟨x₁, hto_inj ?_⟩
      exact (AddCommGrpCat.biprodIsoProd (F.H' 0 U) (F.H' 0 V)).addCommGroupIsoToAddEquiv.injective <|
        Prod.ext
          ((F.toB_fst U V 0 _).trans ((hg1 x₁).trans (hx₁.trans (F.toB_fst U V 0 z).symm)))
          ((F.toB_snd U V 0 _).trans ((hg2 x₁).trans
            ((congrArg _ (sub_eq_zero.mp hsub0)).trans (hx₂.trans (F.toB_snd U V 0 z).symm))))
    let eUV : (_ →₀ K) ≃+ F.H' 0 (U ⊔ V) := AddEquiv.ofBijective (AddMonoidHom.mk' g hg_add) ⟨hg_inj, hg_surj⟩
    let isoW : F.H' 0 (U ⊔ V) ≃+ F.H' 0 (P.openW S T) :=
      ((F.cp 0).mapIso (eqToIso (hUeq S)).op).addCommGroupIsoToAddEquiv
    refine ⟨eUV.trans isoW, fun x => ?_, fun x => ?_⟩
    · change (F.cp 0).map _ ((F.cp 0).map (eqToHom (hUeq S)).op (g x)) = _
      rw [← Functor.map_comp_apply, ← op_comp,
        Subsingleton.elim (_ ≫ _) (homOfLE (le_sup_left : U ≤ U ⊔ V)), hg1]
    · change (F.cp 0).map _ ((F.cp 0).map (eqToHom (hUeq S)).op (g x)) = _
      rw [← Functor.map_comp_apply, ← op_comp,
        Subsingleton.elim (_ ≫ _) (homOfLE (le_sup_right : V ≤ U ⊔ V)), hg2]
  choose e0 he0L he0R using mk_e0
  -- Injectivity of fromBiprod at degree m + 1
  have hfb_m : ∀ (S : Finset (Fin 5)) (hST : Disjoint S T)
      (x : negExpSet S T' d →₀ K) (y : F.H' (m + 1) (P.openS (S ∪ {t}))),
      F.fromB (P.openW S T') (P.openS (S ∪ {t})) (m + 1)
        ((AddCommGrpCat.biprodIsoProd _ _).inv ⟨em' S (hdisj' hST) x, y⟩) =
      (F.cp (m + 1)).map (eqToHom (hIeq S)).op
        (em' (S ∪ {t}) (hdisj_t hST) (inclFinsupp K (negExpSet_mono (hsub_t S) d) x)) := by
    intro S hST x y
    refine (F.fromB_pair (P.openW S T') (P.openS (S ∪ {t})) (m + 1) _ y).trans ?_
    have hleR : P.openW S T' ⊓ P.openS (S ∪ {t}) ≤ P.openS (S ∪ {t}) := inf_le_right
    have hy0 : (F.cp (m + 1)).map (homOfLE hleR).op y = 0 := by
      rw [(P.acyclic (S ∪ {t}) (hnt S) m).elim y 0]
      exact map_zero ((F.cp (m + 1)).map (homOfLE hleR).op).hom
    rw [hy0]
    refine (sub_zero ((F.cp (m + 1)).map
      (homOfLE (inf_le_left : P.openW S T' ⊓ P.openS (S ∪ {t}) ≤ P.openW S T')).op
      (em' S (hdisj' hST) x))).trans ?_
    refine (cohom_map_comp F (m + 1) (eqToHom (hIeq S))
      (homOfLE (P.openW_anti_S (hsub_t S) T'))
      (homOfLE (inf_le_left : P.openW S T' ⊓ P.openS (S ∪ {t}) ≤ P.openW S T')) _).symm.trans ?_
    exact congrArg ((F.cp (m + 1)).map (eqToHom (hIeq S)).op)
      (hem' (hdisj' hST) (hdisj_t hST) (hsub_t S) x)
  have hfb_m_inj : ∀ (S : Finset (Fin 5)) (hST : Disjoint S T),
      Function.Injective
        (F.fromB (P.openW S T') (P.openS (S ∪ {t})) (m + 1)) := by
    intro S hST
    rw [injective_iff_map_eq_zero]
    intro p hp
    obtain ⟨⟨z, y⟩, rfl⟩ := (AddCommGrpCat.biprodIsoProd _ _).addCommGroupIsoToAddEquiv.symm.surjective p
    obtain ⟨x, rfl⟩ := (em' S (hdisj' hST)).surjective z
    change _ = 0 at hp
    have hp' := (hfb_m S hST x y).symm.trans hp
    have h0I := (ConcreteCategory.bijective_of_isIso
      ((F.cp (m + 1)).map (eqToHom (hIeq S)).op)).1
        (hp'.trans (map_zero ((F.cp (m + 1)).map (eqToHom (hIeq S)).op).hom).symm)
    have hx0 : x = 0 := inclFinsupp_injective K (negExpSet_mono (hsub_t S) d)
      ((em' _ (hdisj_t hST)).injective (h0I.trans (map_zero _).symm))
    have hy0 : y = 0 := (P.acyclic (S ∪ {t}) (hnt S) m).elim y 0
    subst hx0; subst hy0
    rw [map_zero]; exact map_zero _
  refine ⟨⟨e0, ?_, ?_⟩, ?_, ?_⟩
  · intro S₁ S₂ h1 h2 hsub x
    have hinj : Function.Injective ((F.cp 0).map
        (homOfLE (hUeq S₂ ▸ le_sup_left : P.openW S₂ T' ≤ P.openW S₂ T)).op) := fun a b h => by
      obtain ⟨ya, rfl⟩ := (e0 S₂ h2).surjective a
      obtain ⟨yb, rfl⟩ := (e0 S₂ h2).surjective b
      rw [he0L S₂ h2, he0L S₂ h2] at h
      exact congrArg _ ((e0' S₂ (hdisj' h2)).injective h)
    apply hinj
    rw [he0L S₂ h2, ← he0' (hdisj' h1) (hdisj' h2) hsub, ← he0L S₁ h1]
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]; rfl
  · intro S hST u hu x
    by_cases hut : u = t
    · subst hut; exact he0R S hST x
    · have huT' : u ∈ T' := Finset.mem_erase.mpr ⟨hut, hu⟩
      rw [← he0'_res S (hdisj' hST) u huT' x, ← he0L S hST x]
      exact (cohom_map_comp F 0
        (homOfLE (le_iSup₂ (f := fun v _ => P.openS (S ∪ {v})) u huT'))
        (homOfLE (hUeq S ▸ le_sup_left : P.openW S T' ≤ P.openW S T))
        (homOfLE (le_iSup₂ (f := fun v _ => P.openS (S ∪ {v})) u hu)) (e0 S hST x)).symm
  · intro S hST i hi hne
    let U := P.openW S T'
    let V := P.openS (S ∪ {t})
    by_cases him : i = m + 1
    · subst him
      rw [hUeq S]
      refine Subsingleton.intro fun a b => sub_eq_zero.mp ?_
      have hto0 : F.toB U V (m + 1) (a - b) = 0 :=
        hfb_m_inj S hST ((ConcreteCategory.congr_hom (F.toB_fromB U V (m + 1)) (a - b)).trans
          (map_zero (F.fromB U V (m + 1)).hom).symm)
      have hex := (F.ex_dt U V m)
      obtain ⟨w, hw⟩ := (hex (a - b)).mp hto0
      cases m with
      | zero =>
        exact hw.symm.trans (ConcreteCategory.congr_hom (hδ0_zero S hST) w)
      | succ m' =>
        have hsubI : Subsingleton (F.H' (m' + 1) (U ⊓ V)) :=
          (hIeq S).symm ▸ hzero' (S ∪ {t}) (hdisj_t hST) (m' + 1) (by omega) (by omega)
        rw [← hw, hsubI.elim w 0]; exact map_zero (F.del U V (m' + 1)).hom
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [hUeq S]
      cases j with
      | zero =>
        have hU0 : Subsingleton (F.H' 1 U) := hzero' S (hdisj' hST) 1 le_rfl (by omega)
        have hV0 : Subsingleton (F.H' 1 V) := P.acyclic (S ∪ {t}) (hnt S) 0
        refine Subsingleton.intro fun a b => sub_eq_zero.mp ?_
        have hto0 : F.toB U V 1 (a - b) = 0 := by
          apply (AddCommGrpCat.biprodIsoProd _ _).addCommGroupIsoToAddEquiv.injective
          rw [map_zero]; exact Prod.ext (hU0.elim _ _) (hV0.elim _ _)
        obtain ⟨w, hw⟩ :=
          (((F.ex_dt U V 0)) (a - b)).mp hto0
        exact hw.symm.trans (ConcreteCategory.congr_hom (hδ0_zero S hST) w)
      | succ j' =>
        exact F.subsingleton_succ U V (j' + 1)
          ((hIeq S).symm ▸ hzero' (S ∪ {t}) (hdisj_t hST) (j' + 1) (by omega) (by omega))
          (hzero' S (hdisj' hST) (j' + 2) (by omega) (by omega))
          (P.acyclic (S ∪ {t}) (hnt S) (j' + 1))
  · exact mv_step_top P m T t htT hzero' em' hem' hUeq hIeq hfb_m

theorem mv_induction {K : Type} [Field K] {X : TopCat.{0}} {d : ℤ}
    {F : MVTheory X}
    (P : ChartPackage K X d F) :
    ∀ (k : ℕ) (T : Finset (Fin 5)), T.card = k + 2 → MVProp P k T
  | 0, T, hT => mv_base P T hT
  | m + 1, T, hT => mv_step P m (mv_induction P m) T hT

theorem chart_H'_zero_of_ne_four {K : Type} [Field K] {X : TopCat.{0}} {d : ℤ}
    {F : MVTheory X}
    (P : ChartPackage K X d F) (i : ℕ) (hi : 1 ≤ i) (hne : i ≠ 4) :
    Subsingleton (F.H' i ⊤) := by
  have hcard : (Finset.univ : Finset (Fin 5)).card = 3 + 2 := rfl
  have h := (mv_induction P 3 Finset.univ hcard).2.1 ∅ (Finset.disjoint_empty_left _) i hi hne
  rwa [P.openW_empty_univ] at h

theorem chart_H'_four_zero_of_ge {K : Type} [Field K] {X : TopCat.{0}} {d : ℤ}
    {F : MVTheory X}
    (P : ChartPackage K X d F) (hd : -4 ≤ d) :
    Subsingleton (F.H' 4 ⊤) := by
  have hcard : (Finset.univ : Finset (Fin 5)).card = 3 + 2 := rfl
  obtain ⟨e4, _⟩ := (mv_induction P 3 Finset.univ hcard).2.2
  have heq := e4 ∅ (Finset.disjoint_empty_left _)
  rw [P.openW_empty_univ] at heq
  have hempty : IsEmpty (negExpSet ∅ Finset.univ d) := ⟨fun ⟨e, hsum, hneg, _⟩ => by
    have h0 := hneg 0 (Finset.mem_univ 0)
    have h1 := hneg 1 (Finset.mem_univ 1)
    have h2 := hneg 2 (Finset.mem_univ 2)
    have h3 := hneg 3 (Finset.mem_univ 3)
    have h4 := hneg 4 (Finset.mem_univ 4)
    have hs : e 0 + e 1 + e 2 + e 3 + e 4 = d := by
      rw [← hsum, Fin.sum_univ_five]
    omega⟩
  exact heq.symm.injective.subsingleton

theorem chart_H'_four_neg5_nontrivial {K : Type} [Field K] {X : TopCat.{0}}
    {F : MVTheory X}
    (P : ChartPackage K X (-5) F) :
    Nontrivial (F.H' 4 ⊤) := by
  classical
  have hcard : (Finset.univ : Finset (Fin 5)).card = 3 + 2 := rfl
  obtain ⟨e4, _⟩ := (mv_induction P 3 Finset.univ hcard).2.2
  have heq := e4 ∅ (Finset.disjoint_empty_left _)
  rw [P.openW_empty_univ] at heq
  let e₀ : negExpSet ∅ Finset.univ (-5) :=
    ⟨fun _ => -1, by simp, fun _ _ => by norm_num,
      fun j hj => absurd (Finset.mem_univ j) (by simp at hj)⟩
  refine ⟨⟨heq (Finsupp.single e₀ 1), heq 0, fun h => ?_⟩⟩
  have h1 := DFunLike.congr_fun (heq.injective h) e₀
  simp at h1

lemma exists_coord_notMem {K : Type} [Field K] {n : ℕ}
    (x : ProjectiveSpectrum.top (polyGrading K n)) :
    ∃ t : Fin (n + 1), MvPolynomial.X t ∉ x.asHomogeneousIdeal.toIdeal := by
  by_contra h
  have h : ∀ t, MvPolynomial.X t ∈ x.asHomogeneousIdeal.toIdeal := fun t => Classical.not_not.mp (not_exists.mp h t)
  refine x.not_irrelevant_le fun p hp => ?_
  have hp0 : MvPolynomial.coeff 0 p = 0 := by
    have hproj : MvPolynomial.homogeneousComponent 0 p = 0 :=
      (MvPolynomial.decomposition.decompose'_apply p 0).symm.trans
        ((HomogeneousIdeal.mem_irrelevant_iff (polyGrading K n) p).mp hp)
    have hc := congrArg (MvPolynomial.coeff 0) hproj
    have h0 : (0 : Fin (n + 1) →₀ ℕ).degree = 0 := rfl
    rwa [MvPolynomial.coeff_homogeneousComponent, if_pos h0, MvPolynomial.coeff_zero] at hc
  rw [p.as_sum]
  refine Submodule.sum_mem _ fun d _ => ?_
  by_cases hd0 : d = 0
  · subst hd0; simp [hp0]
  · obtain ⟨t, ht⟩ : ∃ t, d t ≠ 0 := by
      by_contra ha; exact hd0 (Finsupp.ext fun s => Classical.not_not.mp (not_exists.mp ha s))
    have hmul : MvPolynomial.X t * MvPolynomial.monomial (d - Finsupp.single t 1)
        (MvPolynomial.coeff d p) = MvPolynomial.monomial d (MvPolynomial.coeff d p) := by
      change MvPolynomial.monomial (Finsupp.single t 1) (1 : K) * _ = _
      rw [MvPolynomial.monomial_mul, one_mul]
      exact congrArg (fun u => MvPolynomial.monomial u (MvPolynomial.coeff d p))
        (Finsupp.ext fun s =>
          Nat.add_sub_cancel' (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr ht) s))
    rw [← hmul]
    exact Ideal.mul_mem_right _ _ (h t)

lemma X_pow_mem_grading (K : Type) [Field K] (n : ℕ) (t : Fin (n + 1)) (k : ℕ) :
    MvPolynomial.X t ^ k ∈ polyGrading K n k := by
  rw [MvPolynomial.mem_homogeneousSubmodule]
  simpa using (MvPolynomial.isHomogeneous_X K t).pow k

/-! ### Actual Section C1 proofs (for `n = 4`) -/

noncomputable def twistAbSheaf (K : Type) [Field K] (d : ℤ) :
    Sheaf (Opens.grothendieckTopology (projSpace K 4).toTopCat) AddCommGrpCat.{0} where
  obj :=
    { obj := fun U => AddCommGrpCat.of (twistedSectionAddSubgroup K 4 d U.unop)
      map := fun inc => AddCommGrpCat.ofHom
        { toFun := fun f => ⟨fun x => f.1 (inc.unop x),
            (isLocallyTwistedFraction K 4 d).toPrelocalPredicate.res inc.unop f.1 f.2⟩
          map_zero' := rfl
          map_add' := fun _ _ => rfl } }
  property :=
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (X := (projSpace K 4).toTopCat)
      (forget AddCommGrpCat) _).mpr
      (TopCat.subpresheafToTypes.isSheaf (isLocallyTwistedFraction K 4 d))

noncomputable def chartOpen (K : Type) [Field K] (m : Fin 5) :
    Opens (projSpace K 4).toTopCat :=
  ProjectiveSpectrum.basicOpen (polyGrading K 4) (MvPolynomial.X m)

lemma chart_cover_top (K : Type) [Field K] :
    (⨆ m : Fin 5, chartOpen K m) = ⊤ :=
  top_unique fun x _ => Opens.mem_iSup.mpr (exists_coord_notMem x)

noncomputable def openS (K : Type) [Field K] (S : Finset (Fin 5)) :
    Opens (projSpace K 4).toTopCat :=
  ⨅ m ∈ S, chartOpen K m

noncomputable def prodX (K : Type) [Field K] (S : Finset (Fin 5)) :
    MvPolynomial (Fin 5) K :=
  ∏ m ∈ S, MvPolynomial.X m

lemma prodX_isHomogeneous (K : Type) [Field K] (S : Finset (Fin 5)) :
    (prodX K S).IsHomogeneous S.card := by
  classical
  unfold prodX
  induction S using Finset.induction_on with
  | empty => simpa using MvPolynomial.isHomogeneous_one (Fin 5) K
  | insert a B ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact (MvPolynomial.isHomogeneous_X K a).mul ih

lemma prodX_mem_grading (K : Type) [Field K] (S : Finset (Fin 5)) :
    prodX K S ∈ polyGrading K 4 S.card :=
  (MvPolynomial.mem_homogeneousSubmodule S.card _).mpr (prodX_isHomogeneous K S)

lemma prodX_ne_zero (K : Type) [Field K] (S : Finset (Fin 5)) :
    prodX K S ≠ 0 := by
  classical
  unfold prodX
  refine Finset.prod_ne_zero_iff.mpr fun m _ => MvPolynomial.X_ne_zero m

lemma prodX_notMem_iff (K : Type) [Field K] (S : Finset (Fin 5))
    (x : ProjectiveSpectrum.top (polyGrading K 4)) :
    prodX K S ∉ x.asHomogeneousIdeal.toIdeal ↔
      ∀ m ∈ S, MvPolynomial.X m ∉ x.asHomogeneousIdeal.toIdeal := by
  classical
  unfold prodX
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, iff_true]; exact x.isPrime.one_notMem
  | insert a B ha ih =>
    rw [Finset.prod_insert ha, Finset.forall_mem_insert]
    exact ⟨fun h => ⟨fun ha' => h (Ideal.mul_mem_right _ _ ha'),
        ih.mp fun hB' => h (Ideal.mul_mem_left _ _ hB')⟩,
      fun ⟨ha', hB'⟩ h => (x.isPrime.mem_or_mem h).elim ha' (ih.mpr hB')⟩

lemma openS_eq_basicOpen (K : Type) [Field K] (S : Finset (Fin 5)) :
    openS K S = ProjectiveSpectrum.basicOpen (polyGrading K 4) (prodX K S) := by
  classical
  refine Opens.ext (Set.ext fun x => ?_)
  have hmem : x ∈ openS K S ↔ ∀ m ∈ S, x ∈ chartOpen K m := by
    unfold openS
    induction S using Finset.induction_on with
    | empty => simp
    | insert a B ha ih =>
      rw [Finset.iInf_insert]
      change (x ∈ chartOpen K a ∧ x ∈ ⨅ m ∈ B, chartOpen K m) ↔ _
      rw [ih, Finset.forall_mem_insert]
  exact hmem.trans (prodX_notMem_iff K S x).symm

lemma deg_of_pow_prodX (K : Type) [Field K] {S : Finset (Fin 5)} {d k : ℕ}
    (hmem : prodX K S ^ k ∈ polyGrading K 4 d) : d = k * S.card := by
  have h1 : (prodX K S ^ k).IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d _).mp hmem
  have h2 : (prodX K S ^ k).IsHomogeneous (k * S.card) := by
    simpa [mul_comm] using (prodX_isHomogeneous K S).pow k
  have hne : prodX K S ^ k ≠ 0 := pow_ne_zero k (prodX_ne_zero K S)
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hne
  have he' : MvPolynomial.coeff e (prodX K S ^ k) ≠ 0 := MvPolynomial.mem_support_iff.mp he
  exact (h1 he').symm.trans (h2 he')

/-- Noetherianness of the homogeneous localization `Away (polyGrading K 4) (prodX K S)` for
nonempty `S`, proved via finite `K`-algebra generation and Hilbert's basis theorem. -/
lemma away_prodX_isNoetherian (K : Type) [Field K] (S : Finset (Fin 5)) (hS : S.Nonempty) :
    IsNoetherianRing (HomogeneousLocalization.Away (polyGrading K 4) (prodX K S)) := by
  classical
  let m₀ : Fin 5 := hS.choose
  have hm₀ : m₀ ∈ S := hS.choose_spec
  let A := HomogeneousLocalization.Away (polyGrading K 4) (prodX K S)
  let cHom : K →+* A :=
    { toFun := fun c => HomogeneousLocalization.mk
        { deg := 0
          num := ⟨MvPolynomial.C c,
            (MvPolynomial.mem_homogeneousSubmodule 0 _).mpr (MvPolynomial.isHomogeneous_C _ c)⟩
          den := ⟨1, (MvPolynomial.mem_homogeneousSubmodule 0 _).mpr
            (MvPolynomial.isHomogeneous_one _ _)⟩
          den_mem := ⟨0, pow_zero _⟩ }
      map_one' := HomogeneousLocalization.val_injective _ (by
        rw [HomogeneousLocalization.val_one]
        change Localization.mk (MvPolynomial.C (1 : K)) 1 = 1
        rw [map_one, Localization.mk_one])
      map_mul' := fun a b => HomogeneousLocalization.val_injective _ (by
        change Localization.mk (MvPolynomial.C (a * b)) 1 = Localization.mk (MvPolynomial.C a) 1 * Localization.mk (MvPolynomial.C b) 1
        rw [Localization.mk_mul, mul_one, map_mul])
      map_zero' := HomogeneousLocalization.val_injective _ (by
        rw [HomogeneousLocalization.val_zero]
        change Localization.mk (MvPolynomial.C (0 : K)) 1 = 0
        rw [map_zero, Localization.mk_zero])
      map_add' := fun a b => HomogeneousLocalization.val_injective _ (by
        rw [HomogeneousLocalization.val_add]
        change Localization.mk (MvPolynomial.C (a + b)) 1 = Localization.mk (MvPolynomial.C a) 1 + Localization.mk (MvPolynomial.C b) 1
        rw [Localization.add_mk_self, map_add]) }
  have hgen_deg : ∀ (a : Fin 5) {b : Fin 5} (hb : b ∈ S),
      MvPolynomial.X a * prodX K (S.erase b) ∈ polyGrading K 4 S.card := fun a {b} hb => by
    rw [MvPolynomial.mem_homogeneousSubmodule]
    have hcard : 1 + (S.erase b).card = S.card := by
      have := Finset.card_erase_add_one hb; omega
    exact hcard ▸ (MvPolynomial.isHomogeneous_X K a).mul (prodX_isHomogeneous K (S.erase b))
  have hprod_erase : ∀ {b : Fin 5} (hb : b ∈ S),
      MvPolynomial.X b * prodX K (S.erase b) = prodX K S := fun {b} hb =>
    Finset.mul_prod_erase S (fun m => MvPolynomial.X (R := K) m) hb
  let mkRatio : ∀ (a : Fin 5) {b : Fin 5}, b ∈ S → A := fun a {b} hb =>
    HomogeneousLocalization.mk
      { deg := S.card
        num := ⟨MvPolynomial.X a * prodX K (S.erase b), hgen_deg a hb⟩
        den := ⟨prodX K S, prodX_mem_grading K S⟩
        den_mem := ⟨1, pow_one _⟩ }
  have hmkRatio_val : ∀ (a : Fin 5) {b : Fin 5} (hb : b ∈ S),
      (mkRatio a hb).val =
        Localization.mk (MvPolynomial.X a * prodX K (S.erase b))
          (⟨prodX K S, ⟨1, pow_one _⟩⟩ : Submonoid.powers (prodX K S)) := fun _ {_} _ => rfl
  let vars : Fin 5 × Bool → A := fun p =>
    match p.2 with
    | false => mkRatio p.1 hm₀
    | true => if hj : p.1 ∈ S then mkRatio m₀ hj else 0
  let φ : MvPolynomial (Fin 5 × Bool) K →+* A := MvPolynomial.eval₂Hom cHom vars
  have hsurj : Function.Surjective φ := by
    intro z
    obtain ⟨v, rfl⟩ := Quotient.exists_rep z
    obtain ⟨k, hk⟩ := v.den_mem
    have hkd : (prodX K S) ^ k = v.den.1 := hk
    have hdeg : v.deg = k * S.card := deg_of_pow_prodX K (hkd.symm ▸ v.den.2)
    have hnum_hom : v.num.1.IsHomogeneous (k * S.card) :=
      hdeg ▸ (MvPolynomial.mem_homogeneousSubmodule v.deg _).mp v.num.2
    let P : MvPolynomial (Fin 5 × Bool) K :=
      ∑ e ∈ v.num.1.support,
        MvPolynomial.C (MvPolynomial.coeff e v.num.1) *
          (∏ j : Fin 5, MvPolynomial.X (j, false) ^ e j) *
          (∏ j ∈ S, MvPolynomial.X (j, true) ^ k)
    refine ⟨P, HomogeneousLocalization.val_injective _ ?_⟩
    have hval_sum : ∀ {ι : Type} (B : Finset ι) (g : ι → A),
        (∑ i ∈ B, g i).val = ∑ i ∈ B, (g i).val := fun B g => by
      induction B using Finset.induction_on with
      | empty => exact HomogeneousLocalization.val_zero
      | insert a B ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, HomogeneousLocalization.val_add, ih]
    have hval_prod : ∀ {ι : Type} (B : Finset ι) (g : ι → A),
        (∏ i ∈ B, g i).val = ∏ i ∈ B, (g i).val := fun B g => by
      induction B using Finset.induction_on with
      | empty => exact HomogeneousLocalization.val_one
      | insert a B ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, HomogeneousLocalization.val_mul, ih]
    have hval_pow : ∀ (u : A) (r : ℕ), (u ^ r).val = u.val ^ r := fun u r => by
      induction r with
      | zero => simp [HomogeneousLocalization.val_one]
      | succ r ih => rw [pow_succ, pow_succ, HomogeneousLocalization.val_mul, ih]
    have hterm : ∀ e ∈ v.num.1.support,
        (φ (MvPolynomial.C (MvPolynomial.coeff e v.num.1) *
            (∏ j : Fin 5, MvPolynomial.X (j, false) ^ e j) *
            (∏ j ∈ S, MvPolynomial.X (j, true) ^ k))).val =
          Localization.mk (MvPolynomial.monomial e (MvPolynomial.coeff e v.num.1))
            (⟨prodX K S ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (prodX K S)) := fun e he => by
      have hedeg : ∑ j : Fin 5, e j = k * S.card := by
        have h1 : Finsupp.weight 1 e = k * S.card := hnum_hom (MvPolynomial.mem_support_iff.mp he)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h1
        simpa using h1
      simp only [φ, map_mul, map_prod, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
      rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_mul, hval_prod, hval_prod]
      have h1 : ∀ j : Fin 5, (vars (j, false) ^ e j).val =
          Localization.mk ((MvPolynomial.X j * prodX K (S.erase m₀)) ^ e j)
            (⟨prodX K S ^ e j, ⟨e j, rfl⟩⟩ : Submonoid.powers (prodX K S)) := fun j => by
        rw [hval_pow]
        change (mkRatio j hm₀).val ^ e j = _
        rw [hmkRatio_val j hm₀, Localization.mk_pow]; rfl
      have h2 : ∀ j ∈ S, (vars (j, true) ^ k).val =
          Localization.mk ((MvPolynomial.X m₀ * prodX K (S.erase j)) ^ k)
            (⟨prodX K S ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (prodX K S)) := fun j hj => by
        rw [hval_pow]; dsimp only [vars]; rw [dif_pos hj, hmkRatio_val m₀ hj, Localization.mk_pow]
        rfl
      have hprod_mk : ∀ {ι : Type} (B : Finset ι) (nr : ι → MvPolynomial (Fin 5) K)
          (dr : ι → Submonoid.powers (prodX K S)),
          ∏ i ∈ B, (Localization.mk (nr i) (dr i) :
            Localization.Away (prodX K S)) =
          Localization.mk (∏ i ∈ B, nr i) (∏ i ∈ B, dr i) := fun B nr dr => by
        induction B using Finset.induction_on with
        | empty => simp [Localization.mk_one]
        | insert a B ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha,
            Finset.prod_insert ha, ih, Localization.mk_mul]
      have hp1 : ∏ j : Fin 5, (vars (j, false) ^ e j).val =
          Localization.mk (∏ j : Fin 5, (MvPolynomial.X j * prodX K (S.erase m₀)) ^ e j)
            (∏ j : Fin 5, (⟨prodX K S ^ e j, ⟨e j, rfl⟩⟩ : Submonoid.powers (prodX K S))) := by
        rw [← hprod_mk]; exact Finset.prod_congr rfl fun j _ => h1 j
      have hp2 : ∏ j ∈ S, (vars (j, true) ^ k).val =
          Localization.mk (∏ j ∈ S, (MvPolynomial.X m₀ * prodX K (S.erase j)) ^ k)
            (∏ j ∈ S, (⟨prodX K S ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (prodX K S))) := by
        rw [← hprod_mk]; exact Finset.prod_congr rfl h2
      rw [hp1, hp2]
      change Localization.mk (MvPolynomial.C (MvPolynomial.coeff e v.num.1)) 1 * _ * _ = _
      rw [Localization.mk_mul, Localization.mk_mul, Localization.mk_eq_mk_iff,
        Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_finsetProd]
      have hmon : MvPolynomial.monomial e (MvPolynomial.coeff e v.num.1) =
          MvPolynomial.C (MvPolynomial.coeff e v.num.1) *
            ∏ j : Fin 5, MvPolynomial.X j ^ e j := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_of_support_subset e (Finset.subset_univ _)
          _ (fun _ _ => pow_zero _)]
      have hpow_sum : ∀ (p : MvPolynomial (Fin 5) K),
          (∏ j : Fin 5, p ^ e j) = p ^ (k * S.card) := fun p => by
        rw [← hedeg]
        have : ∀ B : Finset (Fin 5), (∏ j ∈ B, p ^ e j) = p ^ (∑ j ∈ B, e j) := fun B => by
          induction B using Finset.induction_on with
          | empty => simp
          | insert a B ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add]
        exact this Finset.univ
      have hpr1 : (∏ j : Fin 5, (MvPolynomial.X j * prodX K (S.erase m₀)) ^ e j) =
          (∏ j : Fin 5, MvPolynomial.X j ^ e j) *
            prodX K (S.erase m₀) ^ (k * S.card) := by
        rw [Finset.prod_congr rfl (fun j _ => mul_pow _ _ (e j)), Finset.prod_mul_distrib,
          hpow_sum]
      have hpr2 : (∏ j ∈ S, (MvPolynomial.X m₀ * prodX K (S.erase j)) ^ k) =
          MvPolynomial.X m₀ ^ (k * S.card) * ∏ j ∈ S, prodX K (S.erase j) ^ k := by
        rw [Finset.prod_congr rfl (fun j _ => mul_pow _ _ k), Finset.prod_mul_distrib,
          Finset.prod_const, ← pow_mul]
      have hcomb1 : MvPolynomial.X m₀ ^ (k * S.card) * prodX K (S.erase m₀) ^ (k * S.card) =
          prodX K S ^ (k * S.card) := by
        rw [← mul_pow, hprod_erase hm₀]
      have hcomb2 : prodX K S ^ k * (∏ j ∈ S, prodX K (S.erase j) ^ k) =
          prodX K S ^ (k * S.card) := by
        rw [show prodX K S ^ k = ∏ j ∈ S, MvPolynomial.X (R := K) j ^ k by
            unfold prodX; rw [← Finset.prod_pow],
          ← Finset.prod_mul_distrib,
          Finset.prod_congr rfl (fun j hj => by rw [← mul_pow, hprod_erase hj]),
          Finset.prod_const, ← pow_mul]
      have hd1 : (∏ j : Fin 5, prodX K S ^ e j) = prodX K S ^ (k * S.card) := hpow_sum _
      have hd2 : (∏ j ∈ S, prodX K S ^ k) = prodX K S ^ (k * S.card) := by
        rw [Finset.prod_const, ← pow_mul]
      rw [hmon, hpr1, hpr2, hd1, hd2]
      calc prodX K S ^ k * (MvPolynomial.C (MvPolynomial.coeff e v.num.1) *
            ((∏ j : Fin 5, MvPolynomial.X j ^ e j) * prodX K (S.erase m₀) ^ (k * S.card)) *
            (MvPolynomial.X m₀ ^ (k * S.card) * ∏ j ∈ S, prodX K (S.erase j) ^ k))
          = MvPolynomial.C (MvPolynomial.coeff e v.num.1) *
              (∏ j : Fin 5, MvPolynomial.X j ^ e j) *
              (MvPolynomial.X m₀ ^ (k * S.card) * prodX K (S.erase m₀) ^ (k * S.card)) *
              (prodX K S ^ k * ∏ j ∈ S, prodX K (S.erase j) ^ k) := by ring
        _ = (prodX K S ^ (k * S.card) * prodX K S ^ (k * S.card)) *
              (MvPolynomial.C (MvPolynomial.coeff e v.num.1) *
                ∏ j : Fin 5, MvPolynomial.X j ^ e j) := by
            rw [hcomb1, hcomb2]; ring
    simp only [P, map_sum, hval_sum]
    rw [Finset.sum_congr rfl hterm]
    have hsum_mk : ∀ (B : Finset (Fin 5 →₀ ℕ)),
        (∑ e ∈ B, (Localization.mk (MvPolynomial.monomial e (MvPolynomial.coeff e v.num.1))
          (⟨prodX K S ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (prodX K S)) : Localization.Away (prodX K S))) =
        Localization.mk (∑ e ∈ B, MvPolynomial.monomial e (MvPolynomial.coeff e v.num.1))
          (⟨prodX K S ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers (prodX K S)) := fun B => by
      induction B using Finset.induction_on with
      | empty => simp [Localization.mk_zero]
      | insert a B ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Localization.add_mk_self]
    rw [hsum_mk, ← MvPolynomial.support_sum_monomial_coeff v.num.1]
    change _ = Localization.mk v.num.1 ⟨v.den.1, v.den_mem⟩
    exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp [hkd]))
  exact isNoetherianRing_of_surjective (MvPolynomial (Fin 5 × Bool) K) A φ hsurj

/-- Trivialization isomorphism `(twistAbSheaf K d)(V) ≃+ Γ(projSpace K 4, V)` on any open
`V ≤ chartOpen K m₀`, given by multiplying by `X_{m₀}^{-d}`, natural in `V`. -/
lemma exists_twistChartVal (K : Type) [Field K] (d : ℤ) (m₀ : Fin 5)
    {V : Opens (projSpace K 4).toTopCat} (hV : V ≤ chartOpen K m₀)
    (f : (twistAbSheaf K d).obj.obj (op V)) (x : V) :
    let pt : ProjectiveSpectrum (polyGrading K 4) := x.1
    ∃ z : HomogeneousLocalization.AtPrime (polyGrading K 4) pt.asHomogeneousIdeal.toIdeal,
      z.val = Localization.mk (MvPolynomial.X m₀ ^ (-d).toNat)
        ⟨MvPolynomial.X m₀ ^ d.toNat,
          pt.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV x.2) _⟩ * f.1 x := by
  intro pt
  obtain ⟨W, hxW, incW, i, j, _, a, b, ha, hb, hn, hv⟩ := f.2 x
  have hdeg : (-d).toNat + i = d.toNat + j := by omega
  refine ⟨HomogeneousLocalization.mk
    { deg := d.toNat + j
      num := ⟨MvPolynomial.X m₀ ^ (-d).toNat * a,
        hdeg ▸ SetLike.mul_mem_graded (X_pow_mem_grading K 4 m₀ _) ha⟩
      den := ⟨MvPolynomial.X m₀ ^ d.toNat * b,
        SetLike.mul_mem_graded (X_pow_mem_grading K 4 m₀ _) hb⟩
      den_mem := Submonoid.mul_mem _
        (pt.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV x.2) _) (hn ⟨x.1, hxW⟩) },
    ?_⟩
  change Localization.mk _ _ = _
  rw [show f.1 x = f.1 ⟨x.1, incW.le hxW⟩ from rfl,
    show f.1 ⟨x.1, incW.le hxW⟩ = _ from hv ⟨x.1, hxW⟩, Localization.mk_mul]; rfl

lemma twistChart_prop (K : Type) [Field K] (d : ℤ) (m₀ : Fin 5)
    {V : Opens (projSpace K 4).toTopCat} (hV : V ≤ chartOpen K m₀)
    (f : (twistAbSheaf K d).obj.obj (op V)) :
    (ProjectiveSpectrum.StructureSheaf.isLocallyFraction (polyGrading K 4)).pred
      (fun x : V => Classical.choose (exists_twistChartVal K d m₀ hV f x)) := fun x => by
  obtain ⟨W, hxW, incW, i, j, _, a, b, ha, hb, hn, hv⟩ := f.2 x
  have hdeg : (-d).toNat + i = d.toNat + j := by omega
  refine ⟨W, hxW, incW, d.toNat + j,
    ⟨MvPolynomial.X m₀ ^ (-d).toNat * a,
      hdeg ▸ SetLike.mul_mem_graded (X_pow_mem_grading K 4 m₀ _) ha⟩,
    ⟨MvPolynomial.X m₀ ^ d.toNat * b,
      SetLike.mul_mem_graded (X_pow_mem_grading K 4 m₀ _) hb⟩,
    fun y => Submonoid.mul_mem _
      (y.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV (incW.le y.2)) _) (hn y),
    fun y => HomogeneousLocalization.val_injective _ <|
      (Classical.choose_spec (exists_twistChartVal K d m₀ hV f ⟨y.1, incW.le y.2⟩)).trans
        (by
          have hfy : f.1 ⟨y.1, incW.le y.2⟩ = Localization.mk a ⟨b, hn y⟩ := hv y
          exact (congrArg _ hfy).trans (Localization.mk_mul _ _ _ _))⟩

noncomputable def twistChartEquiv (K : Type) [Field K] (d : ℤ) (m₀ : Fin 5)
    {V : Opens (projSpace K 4).toTopCat} (hV : V ≤ chartOpen K m₀) :
    (twistAbSheaf K d).obj.obj (op V) ≃+
      ((projSpace K 4).presheaf.obj (op V)) where
  toFun f := ⟨fun x => Classical.choose (exists_twistChartVal K d m₀ hV f x),
    twistChart_prop K d m₀ hV f⟩
  invFun s :=
    { val := fun x =>
        Localization.mk (MvPolynomial.X m₀ ^ d.toNat)
          ⟨MvPolynomial.X m₀ ^ (-d).toNat,
            x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV x.2) _⟩ * (s.1 x).val
      property := fun x => by
        obtain ⟨W, hxW, incW, k, a, b, hn, hv⟩ := s.2 x
        refine ⟨W, hxW, incW, d.toNat + k, (-d).toNat + k, by omega,
          MvPolynomial.X m₀ ^ d.toNat * a.1, MvPolynomial.X m₀ ^ (-d).toNat * b.1,
          SetLike.mul_mem_graded (X_pow_mem_grading K 4 m₀ _) a.2,
          SetLike.mul_mem_graded (X_pow_mem_grading K 4 m₀ _) b.2,
          fun y => Submonoid.mul_mem _
            (y.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV (incW.le y.2)) _) (hn y),
          fun y => ?_⟩
        have hsy : (s.1 ⟨y.1, incW.le y.2⟩).val = Localization.mk a.1 ⟨b.1, hn y⟩ := by
          rw [show s.1 ⟨y.1, incW.le y.2⟩ = _ from hv y]; rfl
        exact (congrArg _ hsy).trans (Localization.mk_mul _ _ _ _) }
  left_inv f := Subtype.ext (funext fun x => by
    let pt : ProjectiveSpectrum (polyGrading K 4) := x.1
    have hs := Classical.choose_spec (exists_twistChartVal K d m₀ hV f x)
    have hmul : (Localization.mk (MvPolynomial.X m₀ ^ d.toNat)
          ⟨MvPolynomial.X m₀ ^ (-d).toNat,
            pt.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV x.2) _⟩ *
        Localization.mk (MvPolynomial.X m₀ ^ (-d).toNat)
          ⟨MvPolynomial.X m₀ ^ d.toNat,
            pt.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV x.2) _⟩ :
        Localization.AtPrime pt.asHomogeneousIdeal.toIdeal) = 1 := by
      let u₁ : pt.asHomogeneousIdeal.toIdeal.primeCompl :=
        ⟨MvPolynomial.X m₀ ^ (-d).toNat, pt.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV x.2) _⟩
      let u₂ : pt.asHomogeneousIdeal.toIdeal.primeCompl :=
        ⟨MvPolynomial.X m₀ ^ d.toNat, pt.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV x.2) _⟩
      change Localization.mk u₂.1 u₁ * Localization.mk u₁.1 u₂ = 1
      rw [Localization.mk_mul, mul_comm u₂.1 u₁.1]
      exact Localization.mk_self (u₁ * u₂)
    exact (congrArg _ hs).trans ((mul_assoc _ _ _).symm.trans ((congrArg (· * f.1 x) hmul).trans
      (one_mul _))))
  right_inv s := Subtype.ext (funext fun x => HomogeneousLocalization.val_injective _ (by
    let pt : ProjectiveSpectrum (polyGrading K 4) := x.1
    refine (Classical.choose_spec (exists_twistChartVal K d m₀ hV _ x)).trans ?_
    have hmul : (Localization.mk (MvPolynomial.X m₀ ^ (-d).toNat)
          ⟨MvPolynomial.X m₀ ^ d.toNat,
            pt.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV x.2) _⟩ *
        Localization.mk (MvPolynomial.X m₀ ^ d.toNat)
          ⟨MvPolynomial.X m₀ ^ (-d).toNat,
            pt.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV x.2) _⟩ :
        Localization.AtPrime pt.asHomogeneousIdeal.toIdeal) = 1 := by
      let u₁ : pt.asHomogeneousIdeal.toIdeal.primeCompl :=
        ⟨MvPolynomial.X m₀ ^ d.toNat, pt.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV x.2) _⟩
      let u₂ : pt.asHomogeneousIdeal.toIdeal.primeCompl :=
        ⟨MvPolynomial.X m₀ ^ (-d).toNat, pt.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV x.2) _⟩
      change Localization.mk u₂.1 u₁ * Localization.mk u₁.1 u₂ = 1
      rw [Localization.mk_mul, mul_comm u₂.1 u₁.1]
      exact Localization.mk_self (u₁ * u₂)
    exact (mul_assoc _ _ _).symm.trans ((congrArg (· * (s.1 x).val) hmul).trans (one_mul _))))
  map_add' f₁ f₂ := Subtype.ext (funext fun x => HomogeneousLocalization.val_injective _ (by
    have h12 := Classical.choose_spec (exists_twistChartVal K d m₀ hV (f₁ + f₂) x)
    have h1 := Classical.choose_spec (exists_twistChartVal K d m₀ hV f₁ x)
    have h2 := Classical.choose_spec (exists_twistChartVal K d m₀ hV f₂ x)
    refine h12.trans ((mul_add _ (f₁.1 x) (f₂.1 x)).trans ?_)
    exact (congrArg₂ (· + ·) h1.symm h2.symm).trans (HomogeneousLocalization.val_add _ _).symm))

lemma twistChartEquiv_natural (K : Type) [Field K] (d : ℤ) (m₀ : Fin 5)
    {W V : Opens (projSpace K 4).toTopCat} (inc : W ⟶ V) (hV : V ≤ chartOpen K m₀)
    (f : (twistAbSheaf K d).obj.obj (op V)) :
    (projSpace K 4).presheaf.map inc.op (twistChartEquiv K d m₀ hV f) =
      twistChartEquiv K d m₀ (le_trans inc.le hV) ((twistAbSheaf K d).obj.map inc.op f) :=
  Subtype.ext (funext fun x => HomogeneousLocalization.val_injective _ (by
    have hL := Classical.choose_spec (exists_twistChartVal K d m₀ hV f ⟨x.1, inc.le x.2⟩)
    have hR := Classical.choose_spec (exists_twistChartVal K d m₀ (le_trans inc.le hV)
      ((twistAbSheaf K d).obj.map inc.op f) x)
    exact hL.trans hR.symm))

/-- Pullback along `Proj.awayι (prodX K S)` identifies `twistAbSheaf K d` with `tilde (A⁰_{f_S})`. -/
noncomputable def openPullbackTwistIsoTilde (K : Type) [Field K] (d : ℤ)
    (S : Finset (Fin 5)) (hS : S.Nonempty) :
    let g := AlgebraicGeometry.Proj.awayι (polyGrading K 4) (prodX K S)
      (prodX_mem_grading K S) (Finset.card_pos.mpr hS)
    let hf : Topology.IsOpenEmbedding g.base := g.isOpenEmbedding
    (⟨hf.isOpenMap.functor.op ⋙ (twistAbSheaf K d).obj,
      TopCat.Presheaf.isSheaf_of_isOpenEmbedding hf (twistAbSheaf K d).property⟩ :
      Sheaf (Opens.grothendieckTopology
        (Spec (CommRingCat.of (HomogeneousLocalization.Away (polyGrading K 4) (prodX K S)))).toTopCat)
        AddCommGrpCat.{0}) ≅
    (SheafOfModules.toSheaf _).obj (AlgebraicGeometry.tilde
      (ModuleCat.of (CommRingCat.of (HomogeneousLocalization.Away (polyGrading K 4) (prodX K S)))
        (HomogeneousLocalization.Away (polyGrading K 4) (prodX K S)))) := by
  let R := CommRingCat.of (HomogeneousLocalization.Away (polyGrading K 4) (prodX K S))
  let g : Spec R ⟶ projSpace K 4 := AlgebraicGeometry.Proj.awayι (polyGrading K 4) (prodX K S)
    (prodX_mem_grading K S) (Finset.card_pos.mpr hS)
  let m₀ : Fin 5 := hS.choose
  have hm₀ : m₀ ∈ S := hS.choose_spec
  have hrange : ∀ U : (Spec R).Opens, g.isOpenEmbedding.isOpenMap.functor.obj U ≤ chartOpen K m₀ :=
    fun U x ⟨y, _, hy⟩ => by
      have hmem : x ∈ g.opensRange := ⟨y, hy⟩
      rw [AlgebraicGeometry.Proj.opensRange_awayι] at hmem
      exact ((prodX_notMem_iff K S x).mp hmem) m₀ hm₀
  let compIso : ∀ U : (Spec R).Opensᵒᵖ,
      (twistAbSheaf K d).obj.obj (op (g.isOpenEmbedding.isOpenMap.functor.obj U.unop)) ≅
      ((SheafOfModules.toSheaf (Spec R).ringCatSheaf).obj
        (AlgebraicGeometry.tilde (ModuleCat.of R R))).obj.obj U := fun U =>
    ((twistChartEquiv K d m₀ (hrange U.unop)).trans
      (g.appIso U.unop).commRingCatIsoToRingEquiv.toAddEquiv).toAddCommGrpIso
  exact (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents compIso fun {U V} inc => AddCommGrpCat.ext fun f => by

      have hnat1 := twistChartEquiv_natural K d m₀
        (g.isOpenEmbedding.isOpenMap.functor.map inc.unop) (hrange U.unop) f
      have hnat2 := ConcreteCategory.congr_hom (g.appIso_hom_naturality inc)
        (twistChartEquiv K d m₀ (hrange U.unop) f)
      change (g.appIso V.unop).hom (twistChartEquiv K d m₀ (hrange V.unop) _) =
        (Spec R).presheaf.map inc ((g.appIso U.unop).hom (twistChartEquiv K d m₀ (hrange U.unop) f))
      refine Eq.trans ?_ hnat2
      exact congrArg (g.appIso V.unop).hom hnat1.symm)

/-! ### Explicit Laurent monomial basis on `openS K S` -/

noncomputable def laurentNum (K : Type) [Field K] (e : Fin 5 → ℤ) (c : K) :
    MvPolynomial (Fin 5) K :=
  MvPolynomial.C c * ∏ j : Fin 5, MvPolynomial.X j ^ (e j).toNat

noncomputable def laurentDen (K : Type) [Field K] (e : Fin 5 → ℤ) :
    MvPolynomial (Fin 5) K :=
  ∏ j : Fin 5, MvPolynomial.X j ^ (-e j).toNat

lemma prod_X_pow_mem_grading (K : Type) [Field K] (a : Fin 5 → ℕ) :
    (∏ j : Fin 5, MvPolynomial.X j ^ a j) ∈ polyGrading K 4 (∑ j : Fin 5, a j) := by
  rw [MvPolynomial.mem_homogeneousSubmodule]
  have h : ∀ B : Finset (Fin 5),
      (∏ j ∈ B, MvPolynomial.X (R := K) j ^ a j).IsHomogeneous (∑ j ∈ B, a j) := fun B => by
    induction B using Finset.induction_on with
    | empty => simpa using MvPolynomial.isHomogeneous_one (Fin 5) K
    | insert j B hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      exact ((by simpa using (MvPolynomial.isHomogeneous_X K j).pow (a j) :
        (MvPolynomial.X (R := K) j ^ a j).IsHomogeneous (a j))).mul ih
  exact h Finset.univ

lemma laurentNum_mem_grading (K : Type) [Field K] (e : Fin 5 → ℤ) (c : K) :
    laurentNum K e c ∈ polyGrading K 4 (∑ j : Fin 5, (e j).toNat) := by
  rw [MvPolynomial.mem_homogeneousSubmodule]
  simpa [laurentNum] using (MvPolynomial.isHomogeneous_C (Fin 5) c).mul
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mp
      (prod_X_pow_mem_grading K fun j => (e j).toNat))

lemma laurentDen_notMem (K : Type) [Field K] {S : Finset (Fin 5)} {d : ℤ}
    (e : expSet S d) (x : openS K S) :
    laurentDen K e.1 ∉ x.1.asHomogeneousIdeal.toIdeal := by
  have hxS : ∀ m ∈ S, MvPolynomial.X m ∉ x.1.asHomogeneousIdeal.toIdeal := by
    have hx' : x.1 ∈ ProjectiveSpectrum.basicOpen (polyGrading K 4) (prodX K S) :=
      openS_eq_basicOpen K S ▸ x.2
    exact (prodX_notMem_iff K S x.1).mp hx'
  have h : ∀ B : Finset (Fin 5),
      (∏ j ∈ B, MvPolynomial.X (R := K) j ^ (-e.1 j).toNat) ∉
        x.1.asHomogeneousIdeal.toIdeal := fun B => by
    induction B using Finset.induction_on with
    | empty => simpa using x.1.isPrime.one_notMem
    | insert j B hj ih =>
      rw [Finset.prod_insert hj]
      refine fun hmem => (x.1.isPrime.mem_or_mem hmem).elim ?_ ih
      by_cases hjS : j ∈ S
      · have : x.1.asHomogeneousIdeal.toIdeal.IsPrime := x.1.isPrime
        exact Submonoid.pow_mem x.1.asHomogeneousIdeal.toIdeal.primeCompl (hxS j hjS) _
      · have h0 : (-e.1 j).toNat = 0 := by have := e.2.2 j hjS; omega
        rw [h0, pow_zero]; exact x.1.isPrime.one_notMem
  exact h Finset.univ

lemma laurent_deg_eq {S : Finset (Fin 5)} {d : ℤ} (e : expSet S d) :
    ((∑ j : Fin 5, (e.1 j).toNat : ℕ) : ℤ) =
      ((∑ j : Fin 5, (-e.1 j).toNat : ℕ) : ℤ) + d := by
  have hsub : ∀ j : Fin 5, ((e.1 j).toNat : ℤ) - ((-e.1 j).toNat : ℤ) = e.1 j :=
    fun j => by omega
  have hsum : ∑ j : Fin 5, (((e.1 j).toNat : ℤ) - ((-e.1 j).toNat : ℤ)) = d := by
    simp only [hsub]; exact e.2.1
  rw [Finset.sum_sub_distrib] at hsum
  push_cast
  omega

noncomputable def laurentSingle (K : Type) [Field K] (S : Finset (Fin 5)) (d : ℤ)
    (e : expSet S d) : K →+ (twistAbSheaf K d).obj.obj (op (openS K S)) where
  toFun c :=
    { val := fun x => Localization.mk (laurentNum K e.1 c) ⟨laurentDen K e.1, laurentDen_notMem K e x⟩
      property := fun x =>
        ⟨openS K S, x.2, 𝟙 _, _, _, laurent_deg_eq e, laurentNum K e.1 c, laurentDen K e.1,
          laurentNum_mem_grading K e.1 c, prod_X_pow_mem_grading K (fun j => (-e.1 j).toNat),
          fun y => laurentDen_notMem K e y, fun _ => rfl⟩ }
  map_zero' := Subtype.ext (funext fun x => by
    change Localization.mk (laurentNum K e.1 0) _ = 0
    simp [laurentNum, Localization.mk_zero])
  map_add' c₁ c₂ := Subtype.ext (funext fun x => by
    change Localization.mk (laurentNum K e.1 (c₁ + c₂)) _ =
      Localization.mk (laurentNum K e.1 c₁) _ + Localization.mk (laurentNum K e.1 c₂) _
    rw [Localization.add_mk_self]
    congr 1; simp [laurentNum, add_mul])

noncomputable def laurentHom (K : Type) [Field K] (S : Finset (Fin 5)) (d : ℤ) :
    (expSet S d →₀ K) →+ (twistAbSheaf K d).obj.obj (op (openS K S)) :=
  Finsupp.liftAddHom (laurentSingle K S d)

lemma laurentHom_natural (K : Type) [Field K] {S₁ S₂ : Finset (Fin 5)} (hsub : S₁ ⊆ S₂)
    (hle : openS K S₂ ≤ openS K S₁) (d : ℤ) (w : expSet S₁ d →₀ K) :
    (twistAbSheaf K d).obj.map (homOfLE hle).op (laurentHom K S₁ d w) =
      laurentHom K S₂ d (Finsupp.mapDomain
        (fun e : expSet S₁ d => (⟨e.1, e.2.1, fun j hj => e.2.2 j fun h => hj (hsub h)⟩ :
          expSet S₂ d)) w) := by
  classical
  let inc : expSet S₁ d → expSet S₂ d :=
    fun e => ⟨e.1, e.2.1, fun j hj => e.2.2 j fun h => hj (hsub h)⟩
  let lhs : (expSet S₁ d →₀ K) →+ (twistAbSheaf K d).obj.obj (op (openS K S₂)) :=
    ((twistAbSheaf K d).obj.map (homOfLE hle).op).hom.comp (laurentHom K S₁ d)
  let rhs : (expSet S₁ d →₀ K) →+ (twistAbSheaf K d).obj.obj (op (openS K S₂)) :=
    (laurentHom K S₂ d).comp (Finsupp.mapDomain.addMonoidHom inc)
  have heq : lhs = rhs := Finsupp.addHom_ext' fun e => AddMonoidHom.ext fun c =>
    Subtype.ext (funext fun x => by
      change (laurentHom K S₁ d (Finsupp.single e c)).1 ⟨x.1, hle x.2⟩ =
        (laurentHom K S₂ d (Finsupp.mapDomain inc (Finsupp.single e c))).1 x
      have h1 : laurentHom K S₁ d (Finsupp.single e c) = laurentSingle K S₁ d e c :=
        Finsupp.liftAddHom_apply_single _ e c
      have h2 : laurentHom K S₂ d (Finsupp.mapDomain inc (Finsupp.single e c)) =
          laurentSingle K S₂ d (inc e) c := by
        rw [Finsupp.mapDomain_single]; exact Finsupp.liftAddHom_apply_single _ (inc e) c
      rw [h1, h2]; rfl)
  exact DFunLike.congr_fun heq w

lemma laurentHom_injective (K : Type) [Field K] (S : Finset (Fin 5)) (d : ℤ) :
    Function.Injective (laurentHom K S d) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro w hw
  let pGen : ProjectiveSpectrum.top (polyGrading K 4) :=
    { asHomogeneousIdeal := ⊥
      isPrime := Ideal.isPrime_bot
      not_irrelevant_le := fun hle => MvPolynomial.X_ne_zero (R := K) (0 : Fin 5) <| by
        have hmem : MvPolynomial.X (R := K) (0 : Fin 5) ∈
            HomogeneousIdeal.irrelevant (polyGrading K 4) := by
          rw [HomogeneousIdeal.mem_irrelevant_iff]
          refine (MvPolynomial.decomposition.decompose'_apply
            (MvPolynomial.X (R := K) (0 : Fin 5)) 0).trans (MvPolynomial.ext _ _ fun e => by
            rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
            split_ifs with he
            · have : e = 0 := Finsupp.support_eq_empty.mp
                (Finset.eq_empty_of_forall_notMem fun j hj => by
                  have hpos : 0 < e j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
                  have hle' : e j ≤ e.degree := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
                  omega)
              subst this; simp [MvPolynomial.coeff_X]
            · rfl)
        exact hle hmem }
  have hpS : pGen ∈ openS K S := by
    rw [openS_eq_basicOpen]
    exact prodX_ne_zero K S
  have hval0 : (laurentHom K S d w).1 ⟨pGen, hpS⟩ = 0 := by rw [hw]; rfl
  let M : ℕ := w.support.sup fun e => Finset.univ.sup fun j : Fin 5 => (-e.1 j).toNat
  have hM : ∀ e ∈ w.support, ∀ j : Fin 5, (-e.1 j).toNat ≤ M := fun e he j =>
    le_trans (Finset.le_sup (f := fun j : Fin 5 => (-e.1 j).toNat) (Finset.mem_univ j))
      (Finset.le_sup (f := fun e : expSet S d => Finset.univ.sup fun j => (-e.1 j).toNat) he)
  let D : MvPolynomial (Fin 5) K := ∏ j : Fin 5, MvPolynomial.X j ^ M
  have : pGen.asHomogeneousIdeal.toIdeal.IsPrime := pGen.isPrime
  have hDne : D ∈ pGen.asHomogeneousIdeal.toIdeal.primeCompl :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero M (MvPolynomial.X_ne_zero j)
  have hsum_val : (laurentHom K S d w).1 ⟨pGen, hpS⟩ =
      ∑ e ∈ w.support, Localization.mk (laurentNum K e.1 (w e))
        ⟨laurentDen K e.1, laurentDen_notMem K e ⟨pGen, hpS⟩⟩ := by
    conv_lhs => rw [← Finsupp.sum_single w]
    unfold Finsupp.sum
    rw [map_sum]
    have hpt : ∀ B : Finset (expSet S d),
        (∑ e ∈ B, laurentHom K S d (Finsupp.single e (w e))).1 ⟨pGen, hpS⟩ =
        ∑ e ∈ B, (laurentHom K S d (Finsupp.single e (w e))).1 ⟨pGen, hpS⟩ := fun B => by
      induction B using Finset.induction_on with
      | empty => rfl
      | insert a B ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact congrArg (_ + ·) ih
    rw [hpt]
    exact Finset.sum_congr rfl fun e _ => by
      simp only [laurentHom, Finsupp.liftAddHom_apply_single]; rfl
  let shiftExp : expSet S d → (Fin 5 →₀ ℕ) := fun e =>
    Finsupp.equivFunOnFinite.symm fun j => (e.1 j + (M : ℤ)).toNat
  have hterm_eq : ∀ e ∈ w.support,
      (Localization.mk (laurentNum K e.1 (w e))
        ⟨laurentDen K e.1, laurentDen_notMem K e ⟨pGen, hpS⟩⟩ :
        Localization.AtPrime pGen.asHomogeneousIdeal.toIdeal) =
      Localization.mk (MvPolynomial.monomial (shiftExp e) (w e)) ⟨D, hDne⟩ := fun e he => by
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, laurentNum, laurentDen, D]
    have hmon : MvPolynomial.monomial (shiftExp e) (w e) =
        MvPolynomial.C (w e) * ∏ j : Fin 5, MvPolynomial.X j ^ (e.1 j + (M : ℤ)).toNat := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _)
        _ (fun _ _ => pow_zero _)]
      rfl
    rw [hmon, mul_left_comm (∏ j : Fin 5, MvPolynomial.X j ^ M),
      mul_left_comm (∏ j : Fin 5, MvPolynomial.X j ^ (-e.1 j).toNat),
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_add, ← pow_add]
    congr 1
    have := hM e he j
    omega
  rw [hsum_val, Finset.sum_congr rfl hterm_eq] at hval0
  have hsum_mk : ∀ B : Finset (expSet S d),
      (∑ e ∈ B, (Localization.mk (MvPolynomial.monomial (shiftExp e) (w e)) ⟨D, hDne⟩ :
        Localization.AtPrime pGen.asHomogeneousIdeal.toIdeal)) =
      Localization.mk (∑ e ∈ B, MvPolynomial.monomial (shiftExp e) (w e)) ⟨D, hDne⟩ := fun B => by
    induction B using Finset.induction_on with
    | empty => simp [Localization.mk_zero]
    | insert a B ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Localization.add_mk_self]
  rw [hsum_mk, ← Localization.mk_zero (S := pGen.asHomogeneousIdeal.toIdeal.primeCompl)
    ⟨D, hDne⟩, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval0
  obtain ⟨u, hu⟩ := hval0
  have hu_ne : (u : MvPolynomial (Fin 5) K) ≠ 0 := u.2
  have hD_ne : D ≠ 0 := hDne
  simp only [mul_zero] at hu
  have hpoly0 : ∑ e ∈ w.support, MvPolynomial.monomial (shiftExp e) (w e) = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hu_ne)).resolve_left hD_ne
  ext e
  by_cases he : e ∈ w.support
  · have hc := congrArg (MvPolynomial.coeff (shiftExp e)) hpoly0
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero, Finset.sum_eq_single e] at hc
    · simpa [MvPolynomial.coeff_monomial] using hc
    · intro e' he' hne
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro hse
      apply hne; apply Subtype.ext; ext j
      have hj : (e'.1 j + (M : ℤ)).toNat = (e.1 j + (M : ℤ)).toNat :=
        congrFun (congrArg Finsupp.equivFunOnFinite hse) j
      have h1 := hM e he j
      have h2 := hM e' he' j
      omega
    · intro h; exact absurd he h
  · exact Finsupp.notMem_support_iff.mp he

lemma laurentHom_surjective (K : Type) [Field K] (S : Finset (Fin 5)) (hS : S.Nonempty) (d : ℤ) :
    Function.Surjective (laurentHom K S d) := by
  classical
  let m₀ : Fin 5 := hS.choose
  have hm₀ : m₀ ∈ S := hS.choose_spec
  have hle : openS K S ≤ chartOpen K m₀ := fun x hx => by
    rw [openS_eq_basicOpen] at hx
    exact (prodX_notMem_iff K S x).mp hx m₀ hm₀
  intro f
  let s₀ := twistChartEquiv K d m₀ hle f
  let s₁ : Γ(projSpace K 4, AlgebraicGeometry.Proj.basicOpen (polyGrading K 4) (prodX K S)) :=
    (projSpace K 4).presheaf.map (eqToHom (openS_eq_basicOpen K S).symm).op s₀
  let isoAway := AlgebraicGeometry.Proj.basicOpenIsoAway (polyGrading K 4) (prodX K S)
    (prodX_mem_grading K S) (Finset.card_pos.mpr hS)
  obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso isoAway.hom).2 s₁
  obtain ⟨v, rfl⟩ := Quotient.exists_rep z
  obtain ⟨k, hk⟩ := v.den_mem
  have hkd : prodX K S ^ k = v.den.1 := hk
  have hdeg : v.deg = k * S.card := deg_of_pow_prodX K (hkd.symm ▸ v.den.2)
  have hnum_hom : v.num.1.IsHomogeneous (k * S.card) :=
    hdeg ▸ (MvPolynomial.mem_homogeneousSubmodule v.deg _).mp v.num.2
  let mkExp : ∀ a ∈ v.num.1.support, expSet S d := fun a ha =>
    ⟨fun j => (a j : ℤ) - (if j ∈ S then (k : ℤ) else 0) + (if j = m₀ then d else 0), by
      have hadeg : ∑ j : Fin 5, a j = k * S.card := by
        have h1 := hnum_hom (MvPolynomial.mem_support_iff.mp ha)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h1
        simpa using h1
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_mem,
        Finset.univ_inter, Finset.sum_const, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have hcast : ∑ j : Fin 5, (a j : ℤ) = (k : ℤ) * (S.card : ℤ) := by
        rw [← Nat.cast_sum, hadeg, Nat.cast_mul]
      rw [hcast]; ring,
     fun j hj => by
      have hjm : j ≠ m₀ := fun h => hj (h ▸ hm₀)
      simp [hj, hjm]⟩
  let w : expSet S d →₀ K :=
    ∑ a ∈ v.num.1.support.attach, Finsupp.single (mkExp a.1 a.2) (MvPolynomial.coeff a.1 v.num.1)
  refine ⟨w, ?_⟩
  have hf_eq : f = (twistChartEquiv K d m₀ hle).symm s₀ :=
    ((twistChartEquiv K d m₀ hle).symm_apply_apply f).symm
  rw [hf_eq]
  refine Subtype.ext (funext fun x => ?_)
  have hxS : ∀ m ∈ S, MvPolynomial.X m ∉ x.1.asHomogeneousIdeal.toIdeal :=
    (prodX_notMem_iff K S x.1).mp (SetLike.ext_iff.mp (openS_eq_basicOpen K S) x.1 |>.mp x.2)
  have hpx : prodX K S ∉ x.1.asHomogeneousIdeal.toIdeal :=
    (prodX_notMem_iff K S x.1).mpr hxS
  have hs₀_val : (s₀.1 x).val =
      Localization.mk v.num.1 ⟨prodX K S ^ k, x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem hpx _⟩ := by
    have hx' : x.1 ∈ AlgebraicGeometry.Proj.basicOpen (polyGrading K 4) (prodX K S) := hpx
    have h1 : (s₀.1 x).val = (s₁.1 ⟨x.1, hx'⟩).val := rfl
    rw [h1, ← hz]
    change Localization.mk v.num.1 ⟨v.den.1, _⟩ = _
    have hkeq : v.den.1 = prodX K S ^ k := hk.symm
    exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp [hkeq]))
  have hpt : ∀ (B : Finset {a // a ∈ v.num.1.support}),
      (laurentHom K S d (∑ a ∈ B,
        Finsupp.single (mkExp a.1 a.2) (MvPolynomial.coeff a.1 v.num.1))).1 x =
      ∑ a ∈ B, (laurentSingle K S d (mkExp a.1 a.2) (MvPolynomial.coeff a.1 v.num.1)).1 x :=
    fun B => by
      induction B using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty, map_zero]; rfl
      | insert a B ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add]
        change (laurentHom K S d (Finsupp.single _ _)).1 x + _ = _
        rw [ih]; simp only [laurentHom, Finsupp.liftAddHom_apply_single]
  change (laurentHom K S d w).1 x =
    Localization.mk (MvPolynomial.X m₀ ^ d.toNat)
      ⟨MvPolynomial.X m₀ ^ (-d).toNat, x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hle x.2) _⟩ *
      (s₀.1 x).val
  rw [hpt, hs₀_val, Localization.mk_mul]
  have hterm : ∀ a : {a // a ∈ v.num.1.support},
      (laurentSingle K S d (mkExp a.1 a.2) (MvPolynomial.coeff a.1 v.num.1)).1 x =
      Localization.mk
        (MvPolynomial.X m₀ ^ d.toNat * MvPolynomial.monomial a.1 (MvPolynomial.coeff a.1 v.num.1))
        ⟨MvPolynomial.X m₀ ^ (-d).toNat * prodX K S ^ k,
          Submonoid.mul_mem _ (x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hle x.2) _)
            (x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem hpx _)⟩ := fun a => by
    change Localization.mk (laurentNum K (mkExp a.1 a.2).1 _) _ = Localization.mk _ _
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, laurentNum, laurentDen]
    have hmon : MvPolynomial.monomial a.1 (MvPolynomial.coeff a.1 v.num.1) =
        MvPolynomial.C (MvPolynomial.coeff a.1 v.num.1) *
          ∏ j : Fin 5, MvPolynomial.X j ^ a.1 j := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _)
        _ (fun _ _ => pow_zero _)]
    have hpk : prodX K S ^ k = ∏ j : Fin 5, MvPolynomial.X j ^ (if j ∈ S then k else 0) := by
      unfold prodX
      rw [← Finset.prod_pow]
      symm
      calc (∏ j : Fin 5, MvPolynomial.X (R := K) j ^ (if j ∈ S then k else 0))
          = ∏ j : Fin 5, (if j ∈ S then MvPolynomial.X (R := K) j ^ k else 1) :=
            Finset.prod_congr rfl fun j _ => by split_ifs <;> simp
        _ = ∏ j ∈ Finset.univ.filter (· ∈ S), MvPolynomial.X (R := K) j ^ k :=
            (Finset.prod_filter _ _).symm
        _ = ∏ j ∈ S, MvPolynomial.X (R := K) j ^ k := by
            congr 1; ext j; simp
    have hxm : ∀ r : ℕ, MvPolynomial.X (R := K) m₀ ^ r =
        ∏ j : Fin 5, MvPolynomial.X j ^ (if j = m₀ then r else 0) := fun r => by
      rw [Finset.prod_eq_single m₀ (fun j _ hj => by simp [hj])
        (fun h => absurd (Finset.mem_univ m₀) h), if_pos rfl]
    rw [hmon, hpk, hxm d.toNat, hxm (-d).toNat]
    have hL : (∏ j : Fin 5, MvPolynomial.X j ^ (if j = m₀ then (-d).toNat else 0)) *
        (∏ j : Fin 5, MvPolynomial.X j ^ (if j ∈ S then k else 0)) *
        (MvPolynomial.C (MvPolynomial.coeff a.1 v.num.1) *
          ∏ j : Fin 5, MvPolynomial.X j ^ ((mkExp a.1 a.2).1 j).toNat) =
        MvPolynomial.C (MvPolynomial.coeff a.1 v.num.1) *
          ∏ j : Fin 5, MvPolynomial.X j ^
            ((if j = m₀ then (-d).toNat else 0) + (if j ∈ S then k else 0) +
              ((mkExp a.1 a.2).1 j).toNat) := by
      calc _ = MvPolynomial.C (MvPolynomial.coeff a.1 v.num.1) *
              (((∏ j : Fin 5, MvPolynomial.X j ^ (if j = m₀ then (-d).toNat else 0)) *
                (∏ j : Fin 5, MvPolynomial.X j ^ (if j ∈ S then k else 0))) *
                (∏ j : Fin 5, MvPolynomial.X j ^ ((mkExp a.1 a.2).1 j).toNat)) := by ring
        _ = _ := by
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            simp only [pow_add]
    have hR : (∏ j : Fin 5, MvPolynomial.X j ^ (-(mkExp a.1 a.2).1 j).toNat) *
        ((∏ j : Fin 5, MvPolynomial.X j ^ (if j = m₀ then d.toNat else 0)) *
          (MvPolynomial.C (MvPolynomial.coeff a.1 v.num.1) *
            ∏ j : Fin 5, MvPolynomial.X j ^ a.1 j)) =
        MvPolynomial.C (MvPolynomial.coeff a.1 v.num.1) *
          ∏ j : Fin 5, MvPolynomial.X j ^
            ((-(mkExp a.1 a.2).1 j).toNat + (if j = m₀ then d.toNat else 0) + a.1 j) := by
      calc _ = MvPolynomial.C (MvPolynomial.coeff a.1 v.num.1) *
              (((∏ j : Fin 5, MvPolynomial.X j ^ (-(mkExp a.1 a.2).1 j).toNat) *
                (∏ j : Fin 5, MvPolynomial.X j ^ (if j = m₀ then d.toNat else 0))) *
                (∏ j : Fin 5, MvPolynomial.X j ^ a.1 j)) := by ring
        _ = _ := by
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            simp only [pow_add]
    have hexp : ∀ j : Fin 5,
        (if j = m₀ then (-d).toNat else 0) + (if j ∈ S then k else 0) +
          ((mkExp a.1 a.2).1 j).toNat =
        (-(mkExp a.1 a.2).1 j).toNat + (if j = m₀ then d.toNat else 0) + a.1 j := fun j => by
      have hm : (mkExp a.1 a.2).1 j =
        (a.1 j : ℤ) - (if j ∈ S then (k : ℤ) else 0) + (if j = m₀ then d else 0) := rfl
      rw [hm]
      by_cases hjm : j = m₀
      · subst hjm; simp only [hm₀, if_true]; omega
      · by_cases hjS : j ∈ S <;> simp only [hjS, hjm, if_true, if_false] <;> omega
    exact hL.trans ((congrArg (MvPolynomial.C _ * ·)
      (Finset.prod_congr rfl fun j _ => congrArg (MvPolynomial.X j ^ ·) (hexp j))).trans hR.symm)
  rw [Finset.sum_congr rfl fun a _ => hterm a]
  let denSub : x.1.asHomogeneousIdeal.toIdeal.primeCompl :=
    ⟨MvPolynomial.X m₀ ^ (-d).toNat * prodX K S ^ k,
      Submonoid.mul_mem _ (x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hle x.2) _)
        (x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem hpx _)⟩
  have hsum_mk : ∀ B : Finset {a // a ∈ v.num.1.support},
      (∑ a ∈ B, (Localization.mk
        (MvPolynomial.X m₀ ^ d.toNat * MvPolynomial.monomial a.1 (MvPolynomial.coeff a.1 v.num.1))
        denSub : Localization.AtPrime x.1.asHomogeneousIdeal.toIdeal)) =
      Localization.mk
        (MvPolynomial.X m₀ ^ d.toNat *
          ∑ a ∈ B, MvPolynomial.monomial a.1 (MvPolynomial.coeff a.1 v.num.1))
        denSub := fun B => by
    induction B using Finset.induction_on with
    | empty => simp [Localization.mk_zero]
    | insert a B ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Localization.add_mk_self, mul_add]
  rw [hsum_mk, Finset.sum_attach v.num.1.support
    (fun a => MvPolynomial.monomial a (MvPolynomial.coeff a v.num.1)),
    MvPolynomial.support_sum_monomial_coeff v.num.1]
  rfl

/-!
### Section C2: Cover-local sheafification iso, twisting iso, and local-splitting exactness
-/

lemma chartOpen_cover (K : Type) [Field K] (W : (projSpace K 4).Opens) :
    W ≤ ⨆ m : Fin 5, W ⊓ chartOpen K m :=
  fun x hx => Opens.mem_iSup.mpr <|
    let ⟨m, hm⟩ := exists_coord_notMem x; ⟨m, hx, hm⟩

lemma mod_res_comp {X : Scheme.{0}}
    (M : PresheafOfModules X.ringCatSheaf.obj)
    {V U₁ U₂ W : X.Opens} (i₁ : V ≤ U₁) (j₁ : U₁ ≤ W)
    (i₂ : V ≤ U₂) (j₂ : U₂ ≤ W) (x : M.obj (op W)) :
    M.map (homOfLE i₁).op (M.map (homOfLE j₁).op x) =
      M.map (homOfLE i₂).op (M.map (homOfLE j₂).op x) := by
  have h : (homOfLE j₁).op ≫ (homOfLE i₁).op = (homOfLE j₂).op ≫ (homOfLE i₂).op :=
    Quiver.Hom.unop_inj rfl
  rw [← M.map_comp_apply, h, M.map_comp_apply]

lemma mod_res_comm {X : Scheme.{0}}
    (M : PresheafOfModules X.ringCatSheaf.obj)
    {V₂ V₁ U₂ U₁ : X.Opens} (a : V₂ ⟶ U₂) (b : U₂ ⟶ U₁)
    (c : V₂ ⟶ V₁) (d : V₁ ⟶ U₁) (x : M.obj (op U₁)) :
    M.map a.op (M.map b.op x) = M.map c.op (M.map d.op x) := by
  have h : b.op ≫ a.op = d.op ≫ c.op := Quiver.Hom.unop_inj rfl
  rw [← M.map_comp_apply, h, M.map_comp_apply]

lemma ab_res_comp {X : Scheme.{0}}
    (Z : X.Opensᵒᵖ ⥤ AddCommGrpCat.{0})
    {V U₁ U₂ W : X.Opens} (i₁ : V ≤ U₁) (j₁ : U₁ ≤ W)
    (i₂ : V ≤ U₂) (j₂ : U₂ ≤ W) (x : Z.obj (op W)) :
    Z.map (homOfLE i₁).op (Z.map (homOfLE j₁).op x) =
      Z.map (homOfLE i₂).op (Z.map (homOfLE j₂).op x) := by
  have h : (homOfLE j₁).op ≫ (homOfLE i₁).op = (homOfLE j₂).op ≫ (homOfLE i₂).op :=
    Quiver.Hom.unop_inj rfl
  exact (Functor.map_comp_apply Z (homOfLE j₁).op (homOfLE i₁).op x).symm.trans
    ((congrArg (fun k => Z.map k x) h).trans
      (Functor.map_comp_apply Z (homOfLE j₂).op (homOfLE i₂).op x))

lemma sheafifyIso_glue {X : Scheme.{0}} {ch : Fin 5 → X.Opens}
    (hcov : ∀ W : X.Opens, W ≤ ⨆ m : Fin 5, W ⊓ ch m)
    (P : PresheafOfModules X.ringCatSheaf.obj)
    (Q : X.Modules) (φ : P ⟶ Q.val)
    (hbij : ∀ (m : Fin 5) (V : X.Opens), V ≤ ch m → Function.Bijective (φ.app (op V)))
    (W : X.Opens) (q : Q.val.obj (op W)) :
    let SP : X.Modules := (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj P
    let η : P ⟶ SP.val :=
      (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app P
    ∃! s : SP.val.obj (op W), ∀ m : Fin 5,
      SP.val.map (homOfLE (inf_le_left : W ⊓ ch m ≤ W)).op s =
        η.app (op (W ⊓ ch m))
          ((Equiv.ofBijective _ (hbij m (W ⊓ ch m) inf_le_right)).symm
            (Q.val.map (homOfLE inf_le_left).op q)) := by
  intro SP η
  let U : Fin 5 → X.Opens := fun m => W ⊓ ch m
  let sf : ∀ m : Fin 5, SP.val.obj (op (U m)) := fun m =>
    η.app (op (U m)) ((Equiv.ofBijective _ (hbij m (U m) inf_le_right)).symm
      (Q.val.map (homOfLE inf_le_left).op q))
  have hcomp : TopCat.Presheaf.IsCompatible SP.val.presheaf U sf := fun m₁ m₂ => by
    let V : X.Opens := U m₁ ⊓ U m₂
    let p₁ := (Equiv.ofBijective _ (hbij m₁ (U m₁) inf_le_right)).symm
      (Q.val.map (homOfLE inf_le_left).op q)
    let p₂ := (Equiv.ofBijective _ (hbij m₂ (U m₂) inf_le_right)).symm
      (Q.val.map (homOfLE inf_le_left).op q)
    have hp12 : P.map (homOfLE (inf_le_left : V ≤ U m₁)).op p₁ =
        P.map (homOfLE (inf_le_right : V ≤ U m₂)).op p₂ := by
      apply (hbij m₁ V (le_trans inf_le_left inf_le_right)).1
      have hn1 := PresheafOfModules.naturality_apply φ (homOfLE (inf_le_left : V ≤ U m₁)).op p₁
      have hn2 := PresheafOfModules.naturality_apply φ (homOfLE (inf_le_right : V ≤ U m₂)).op p₂
      have he1 : φ.app (op (U m₁)) p₁ = Q.val.map (homOfLE inf_le_left).op q :=
        (Equiv.ofBijective _ (hbij m₁ (U m₁) inf_le_right)).apply_symm_apply _
      have he2 : φ.app (op (U m₂)) p₂ = Q.val.map (homOfLE inf_le_left).op q :=
        (Equiv.ofBijective _ (hbij m₂ (U m₂) inf_le_right)).apply_symm_apply _
      rw [hn1, hn2, he1, he2]
      exact mod_res_comp Q.val inf_le_left inf_le_left inf_le_right inf_le_left q
    exact (PresheafOfModules.naturality_apply η (homOfLE (inf_le_left : V ≤ U m₁)).op p₁).symm.trans
      ((congrArg (η.app (op V)) hp12).trans
        (PresheafOfModules.naturality_apply η (homOfLE (inf_le_right : V ≤ U m₂)).op p₂))
  exact TopCat.Sheaf.existsUnique_gluing' ⟨SP.val.presheaf, SP.isSheaf⟩ U W
    (fun _ => homOfLE inf_le_left) (hcov W) sf hcomp

noncomputable def sheafifyIsoInv {X : Scheme.{0}} {ch : Fin 5 → X.Opens}
    (hcov : ∀ W : X.Opens, W ≤ ⨆ m : Fin 5, W ⊓ ch m)
    (P : PresheafOfModules X.ringCatSheaf.obj)
    (Q : X.Modules) (φ : P ⟶ Q.val)
    (hbij : ∀ (m : Fin 5) (V : X.Opens), V ≤ ch m → Function.Bijective (φ.app (op V))) :
    Q ⟶ (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj P where
  val :=
    let SP : X.Modules := (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj P
    let η : P ⟶ SP.val :=
      (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app P
    let hg := sheafifyIso_glue hcov P Q φ hbij
    { app := fun W => ModuleCat.ofHom (X := Q.val.obj W) (Y := SP.val.obj W)
        { toFun := fun q : Q.val.obj W => (hg W.unop q).choose
          map_add' := fun q₁ q₂ =>
            (hg W.unop (q₁ + q₂)).unique (hg W.unop (q₁ + q₂)).choose_spec.1 fun m => by
              refine (map_add _ _ _).trans ((congrArg₂ (· + ·) ((hg W.unop q₁).choose_spec.1 m)
                ((hg W.unop q₂).choose_spec.1 m)).trans
                ((map_add (η.app (op (W.unop ⊓ ch m))).hom _ _).symm.trans
                  (congrArg (η.app (op (W.unop ⊓ ch m))) ?_)))
              apply (hbij m (W.unop ⊓ ch m) inf_le_right).1
              let eφ := Equiv.ofBijective _ (hbij m (W.unop ⊓ ch m) inf_le_right)
              exact (map_add _ _ _).trans ((congrArg₂ (· + ·)
                (eφ.apply_symm_apply (Q.val.map (homOfLE inf_le_left).op q₁))
                (eφ.apply_symm_apply (Q.val.map (homOfLE inf_le_left).op q₂))).trans
                ((map_add (Q.val.map (homOfLE inf_le_left).op).hom q₁ q₂).symm.trans
                  (eφ.apply_symm_apply (Q.val.map (homOfLE inf_le_left).op (q₁ + q₂))).symm))
          map_smul' := fun r q =>
            (hg W.unop (r • q)).unique (hg W.unop (r • q)).choose_spec.1 fun m => by
              let inc : W.unop ⊓ ch m ⟶ W.unop := homOfLE inf_le_left
              let r' := X.ringCatSheaf.obj.map inc.op r
              refine (PresheafOfModules.map_smul SP.val inc.op r _).trans
                ((congrArg (r' • ·) ((hg W.unop q).choose_spec.1 m)).trans
                  (((η.app (op (W.unop ⊓ ch m))).hom.map_smul r' _).symm.trans
                    (congrArg (η.app (op (W.unop ⊓ ch m))) ?_)))
              apply (hbij m (W.unop ⊓ ch m) inf_le_right).1
              let eφ := Equiv.ofBijective _ (hbij m (W.unop ⊓ ch m) inf_le_right)
              exact ((φ.app (op (W.unop ⊓ ch m))).hom.map_smul r' _).trans
                ((congrArg (r' • ·) (eφ.apply_symm_apply (Q.val.map inc.op q))).trans
                  ((PresheafOfModules.map_smul Q.val inc.op r q).symm.trans
                    (eφ.apply_symm_apply (Q.val.map inc.op (r • q))).symm)) }
      naturality := fun {W₁ W₂} inc => ModuleCat.hom_ext (LinearMap.ext fun q => by
        refine ((hg W₂.unop (Q.val.map inc q)).unique
          (fun m => ?_) (hg W₂.unop (Q.val.map inc q)).choose_spec.1).symm
        let i₁ : W₂.unop ⊓ ch m ⟶ W₁.unop ⊓ ch m :=
          homOfLE (inf_le_inf_right _ inc.unop.le)
        refine (mod_res_comm SP.val (homOfLE inf_le_left) inc.unop i₁ (homOfLE inf_le_left)
          (hg W₁.unop q).choose).trans
          ((congrArg _ ((hg W₁.unop q).choose_spec.1 m)).trans
            ((PresheafOfModules.naturality_apply η i₁.op _).symm.trans (congrArg (η.app _) ?_)))
        apply (hbij m (W₂.unop ⊓ ch m) inf_le_right).1
        let e1 := Equiv.ofBijective _ (hbij m (W₁.unop ⊓ ch m) inf_le_right)
        let e2 := Equiv.ofBijective _ (hbij m (W₂.unop ⊓ ch m) inf_le_right)
        exact (PresheafOfModules.naturality_apply φ i₁.op _).trans
          ((congrArg _ (e1.apply_symm_apply _)).trans
            ((mod_res_comm Q.val i₁ (homOfLE inf_le_left) (homOfLE inf_le_left) inc.unop q).trans
              (e2.apply_symm_apply _).symm))) }

/-- If `φ : P ⟶ Q.val` is bijective on every `V ≤ ch m`, its sheafification adjunct
`sheafify P ⟶ Q` is an isomorphism in `X.Modules`. -/
noncomputable def sheafifyIsoOfChartBij {X : Scheme.{0}} {ch : Fin 5 → X.Opens}
    (hcov : ∀ W : X.Opens, W ≤ ⨆ m : Fin 5, W ⊓ ch m)
    (P : PresheafOfModules X.ringCatSheaf.obj)
    (Q : X.Modules) (φ : P ⟶ Q.val)
    (hbij : ∀ (m : Fin 5) (V : X.Opens), V ≤ ch m → Function.Bijective (φ.app (op V))) :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj P ≅ Q where
  hom := ((PresheafOfModules.sheafificationAdjunction
    (𝟙 X.ringCatSheaf.obj)).homEquiv P Q).symm φ
  inv := sheafifyIsoInv hcov P Q φ hbij
  hom_inv_id := by
    let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
    let SP : X.Modules := (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj P
    let η : P ⟶ SP.val := adj.unit.app P
    let fwd : SP ⟶ Q := (adj.homEquiv P Q).symm φ
    let bwd : Q ⟶ SP := sheafifyIsoInv hcov P Q φ hbij
    have hηfwd : η ≫ (SheafOfModules.forget _).map fwd = φ :=
      (adj.homEquiv P Q).apply_symm_apply φ
    have hφ_bwd : φ ≫ bwd.val = η := PresheafOfModules.hom_ext fun W =>
      ModuleCat.hom_ext (LinearMap.ext fun p =>
        (sheafifyIso_glue hcov P Q φ hbij W.unop (φ.app W p)).unique
          (sheafifyIso_glue hcov P Q φ hbij W.unop (φ.app W p)).choose_spec.1 fun m => by
            refine (PresheafOfModules.naturality_apply η
              (homOfLE (inf_le_left : W.unop ⊓ ch m ≤ W.unop)).op p).symm.trans
              (congrArg (η.app _) ?_)
            apply (hbij m (W.unop ⊓ ch m) inf_le_right).1
            exact (PresheafOfModules.naturality_apply φ (homOfLE inf_le_left).op p).trans
              ((Equiv.ofBijective _ (hbij m _ inf_le_right)).apply_symm_apply _).symm)
    apply (adj.homEquiv P SP).injective
    have hL : adj.homEquiv P SP (fwd ≫ bwd) = φ ≫ bwd.val := by
      change η ≫ (fwd.val ≫ bwd.val) = φ ≫ bwd.val
      rw [← Category.assoc]; exact congrArg (· ≫ bwd.val) hηfwd
    exact hL.trans (hφ_bwd.trans (Category.comp_id η).symm)
  inv_hom_id := by
    let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
    let fwd := (adj.homEquiv P Q).symm φ
    have hηfwd : adj.unit.app P ≫ (SheafOfModules.forget _).map fwd = φ :=
      (adj.homEquiv P Q).apply_symm_apply φ
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W =>
      ModuleCat.hom_ext (LinearMap.ext fun q => ?_))
    refine (TopCat.Sheaf.existsUnique_gluing' ⟨Q.val.presheaf, Q.isSheaf⟩
      (fun m : Fin 5 => W.unop ⊓ ch m) W.unop
      (fun _ => homOfLE inf_le_left) (hcov W.unop)
      (fun _ => Q.val.map (homOfLE inf_le_left).op q)
      (fun _ _ => mod_res_comp Q.val inf_le_left inf_le_left inf_le_right inf_le_left q)).unique
      (fun m => ?_) (fun _ => rfl)
    refine (PresheafOfModules.naturality_apply fwd.val
      (homOfLE (inf_le_left : W.unop ⊓ ch m ≤ W.unop)).op _).symm.trans ?_
    refine (congrArg (fwd.val.app (op (W.unop ⊓ ch m)))
      ((sheafifyIso_glue hcov P Q φ hbij W.unop q).choose_spec.1 m)).trans ?_
    let eφ := Equiv.ofBijective _ (hbij m (W.unop ⊓ ch m) inf_le_right)
    exact (ConcreteCategory.congr_hom
      (congrArg (fun k => k.app (op (W.unop ⊓ ch m))) hηfwd)
      (eφ.symm (Q.val.map (homOfLE inf_le_left).op q))).trans
      (eφ.apply_symm_apply (Q.val.map (homOfLE inf_le_left).op q))

lemma sheaf_shortExact_of_chart_exact {X : Scheme.{0}} {ch : Fin 5 → X.Opens}
    (hcov : ∀ W : X.Opens, W ≤ ⨆ m : Fin 5, W ⊓ ch m)
    {A B C : X.Modules} (f : A ⟶ B) (g : B ⟶ C) (hfg : f ≫ g = 0)
    (hinj : ∀ (m : Fin 5) (V : X.Opens), V ≤ ch m → Function.Injective (f.val.app (op V)))
    (hsurj : ∀ (m : Fin 5) (V : X.Opens), V ≤ ch m → Function.Surjective (g.val.app (op V)))
    (hex : ∀ (m : Fin 5) (V : X.Opens), V ≤ ch m →
      ∀ b : B.val.obj (op V), g.val.app (op V) b = 0 →
        ∃ a : A.val.obj (op V), f.val.app (op V) a = b) :
    (ShortComplex.mk
      ((SheafOfModules.toSheaf X.ringCatSheaf).map f)
      ((SheafOfModules.toSheaf X.ringCatSheaf).map g)
      ((Functor.map_comp (SheafOfModules.toSheaf X.ringCatSheaf) f g).symm.trans
        ((congrArg _ hfg).trans
          ((SheafOfModules.toSheaf X.ringCatSheaf).map_zero _ _)))).ShortExact := by
  let F := SheafOfModules.toSheaf X.ringCatSheaf
  have hmono_app : ∀ W : X.Opens, Function.Injective (f.val.app (op W)) :=
    fun W a₁ a₂ h =>
      (TopCat.Sheaf.existsUnique_gluing' ⟨A.val.presheaf, A.isSheaf⟩
        (fun m : Fin 5 => W ⊓ ch m) W (fun _ => homOfLE inf_le_left)
        (hcov W) (fun _ => A.val.map (homOfLE inf_le_left).op a₁)
        (fun _ _ =>
          mod_res_comp A.val inf_le_left inf_le_left inf_le_right inf_le_left a₁)).unique
        (fun _ => rfl) fun m => hinj m _ inf_le_right <|
          (PresheafOfModules.naturality_apply f.val (homOfLE inf_le_left).op a₂).trans
            ((congrArg _ h.symm).trans
              (PresheafOfModules.naturality_apply f.val (homOfLE inf_le_left).op a₁).symm)
  have hmono : Mono (F.map f) :=
    ⟨fun {_} u v huv => Sheaf.hom_ext (NatTrans.ext (funext fun W => AddCommGrpCat.ext fun z =>
      hmono_app W.unop (ConcreteCategory.congr_hom (congrArg (fun h => h.hom.app W) huv) z)))⟩
  have hepi : Epi (F.map g) :=
    ⟨fun {Z} u v huv => Sheaf.hom_ext (NatTrans.ext (funext fun W => AddCommGrpCat.ext fun c =>
      (TopCat.Sheaf.existsUnique_gluing' Z (fun m : Fin 5 => W.unop ⊓ ch m) W.unop
        (fun _ => homOfLE inf_le_left) (hcov W.unop)
        (fun _ => Z.obj.map (homOfLE inf_le_left).op (u.hom.app W c))
        (fun _ _ => ab_res_comp Z.obj inf_le_left inf_le_left inf_le_right inf_le_left
          (u.hom.app W c))).unique
        (fun _ => rfl) fun m => by
          let Um : X.Opens := W.unop ⊓ ch m
          let inc : Um ⟶ W.unop := homOfLE inf_le_left
          obtain ⟨b, hb⟩ := hsurj m Um inf_le_right (C.val.map inc.op c)
          have hu := ConcreteCategory.congr_hom (u.hom.naturality inc.op) c
          have hv := ConcreteCategory.congr_hom (v.hom.naturality inc.op) c
          have hguv : v.hom.app (op Um) ((F.map g).hom.app (op Um) b) =
              u.hom.app (op Um) ((F.map g).hom.app (op Um) b) :=
            (ConcreteCategory.congr_hom
              (congrArg (fun h : F.obj B ⟶ Z => h.hom.app (op Um)) huv) b).symm
          have hmid : v.hom.app (op Um) ((F.obj C).obj.map inc.op c) =
              u.hom.app (op Um) ((F.obj C).obj.map inc.op c) := by
            change v.hom.app (op Um) (C.val.map inc.op c) =
              u.hom.app (op Um) (C.val.map inc.op c)
            rw [← hb]; exact hguv
          exact hv.symm.trans (hmid.trans hu)))⟩
  have hex_sec : ∀ (W : X.Opens) (b : B.val.obj (op W)),
      g.val.app (op W) b = 0 → ∃ a : A.val.obj (op W), f.val.app (op W) a = b := fun W b hb => by
    let U : Fin 5 → X.Opens := fun m => W ⊓ ch m
    have hloc : ∀ m : Fin 5, ∃ a : A.val.obj (op (U m)),
        f.val.app (op (U m)) a = B.val.map (homOfLE inf_le_left).op b := fun m =>
      hex m (U m) inf_le_right _
        ((PresheafOfModules.naturality_apply g.val (homOfLE inf_le_left).op b).trans
          ((congrArg (C.val.map (homOfLE inf_le_left).op) hb).trans
            (map_zero (C.val.map (homOfLE inf_le_left).op).hom)))
    choose a ha using hloc
    have hcomp : TopCat.Presheaf.IsCompatible A.val.presheaf U a := fun m₁ m₂ => by
      let V : X.Opens := U m₁ ⊓ U m₂
      have i₁ : V ≤ U m₁ := inf_le_left
      have i₂ : V ≤ U m₂ := inf_le_right
      apply hinj m₁ V (le_trans i₁ inf_le_right)
      have h1 := PresheafOfModules.naturality_apply f.val (homOfLE i₁).op (a m₁)
      have h2 := PresheafOfModules.naturality_apply f.val (homOfLE i₂).op (a m₂)
      exact h1.trans ((congrArg (B.val.map (homOfLE i₁).op) (ha m₁)).trans
        ((mod_res_comp B.val i₁ inf_le_left i₂ inf_le_left b).trans
          ((congrArg (B.val.map (homOfLE i₂).op) (ha m₂).symm).trans h2.symm)))
    obtain ⟨t, ht, _⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨A.val.presheaf, A.isSheaf⟩ U W
      (fun _ => homOfLE inf_le_left) (hcov W) a hcomp
    refine ⟨t, (TopCat.Sheaf.existsUnique_gluing' ⟨B.val.presheaf, B.isSheaf⟩ U W
      (fun _ => homOfLE inf_le_left) (hcov W)
      (fun _ => B.val.map (homOfLE inf_le_left).op b)
      (fun _ _ => mod_res_comp B.val inf_le_left inf_le_left inf_le_right inf_le_left b)).unique
      (fun m => (PresheafOfModules.naturality_apply f.val (homOfLE inf_le_left).op t).symm.trans
        ((congrArg (f.val.app (op (U m))) (ht m)).trans (ha m))) (fun _ => rfl)⟩
  let S := ShortComplex.mk (F.map f) (F.map g)
    ((Functor.map_comp (SheafOfModules.toSheaf X.ringCatSheaf) f g).symm.trans
      ((congrArg _ hfg).trans ((SheafOfModules.toSheaf X.ringCatSheaf).map_zero _ _)))
  have hlift : ∀ {Z : Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{0}}
      (fι : Z ⟶ S.X₂), fι ≫ S.g = 0 → ∃ l : Z ⟶ S.X₁, l ≫ S.f = fι := fun {Z} fι hcond => by
    have hsec : ∀ (W : X.Opensᵒᵖ) (z : Z.obj.obj W),
        ∃ a : A.val.obj W, f.val.app W a = fι.hom.app W z := fun W z =>
      hex_sec W.unop (fι.hom.app W z)
        (ConcreteCategory.congr_hom (congrArg (fun h => h.hom.app W) hcond) z)
    refine ⟨{ hom :=
      { app := fun W => AddCommGrpCat.ofHom
          { toFun := fun z => Classical.choose (hsec W z)
            map_zero' := hmono_app W.unop ((Classical.choose_spec (hsec W 0)).trans
              ((map_zero _).trans (map_zero _).symm))
            map_add' := fun z₁ z₂ => hmono_app W.unop
              ((Classical.choose_spec (hsec W (z₁ + z₂))).trans
                ((map_add _ z₁ z₂).trans
                  ((congrArg₂ (· + ·) (Classical.choose_spec (hsec W z₁)).symm
                    (Classical.choose_spec (hsec W z₂)).symm).trans (map_add _ _ _).symm))) }
        naturality := fun {W₁ W₂} inc => AddCommGrpCat.ext fun z => hmono_app W₂.unop <|
          (Classical.choose_spec (hsec W₂ (Z.obj.map inc z))).trans <|
            (ConcreteCategory.congr_hom (fι.hom.naturality inc) z).trans <|
              (congrArg (B.val.map inc) (Classical.choose_spec (hsec W₁ z)).symm).trans <|
                (PresheafOfModules.naturality_apply f.val inc
                  (Classical.choose (hsec W₁ z))).symm } },
      Sheaf.hom_ext (NatTrans.ext (funext fun W => AddCommGrpCat.ext fun z =>
        Classical.choose_spec (hsec W z)))⟩
  have hexS : S.Exact := ShortComplex.exact_of_f_is_kernel S
    (KernelFork.IsLimit.ofι S.f S.zero
      (fun fι hc => Classical.choose (hlift fι hc))
      (fun fι hc => Classical.choose_spec (hlift fι hc))
      (fun fι hc m hm => hmono.right_cancellation _ _
        (hm.trans (Classical.choose_spec (hlift fι hc)).symm)))
  exact { mono_f := hmono, epi_g := hepi, exact := hexS }

/-- Module-level trivialization `(serreTwist K 4 d)(V) ≃ₗ[O_X(V)] O_X(V)` on `V ≤ chartOpen K m`. -/
lemma exists_twistChartVal2 (K : Type) [Field K] (d : ℤ) (m : Fin 5)
    {V : (projSpace K 4).Opens} (hV : V ≤ chartOpen K m)
    (f : (serreTwist K 4 d).val.obj (op V)) (x : V) :
    let pt : ProjectiveSpectrum (polyGrading K 4) := x.1
    ∃ z : HomogeneousLocalization.AtPrime (polyGrading K 4) pt.asHomogeneousIdeal.toIdeal,
      z.val = Localization.mk (MvPolynomial.X m ^ (-d).toNat)
        ⟨MvPolynomial.X m ^ d.toNat,
          pt.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV x.2) _⟩ * f.1 x := by
  intro pt
  obtain ⟨W, hxW, _, i, j, _, a, b, ha, hb, hn, hv⟩ := f.2 x
  have hdeg : (-d).toNat + i = d.toNat + j := by omega
  refine ⟨HomogeneousLocalization.mk
    { deg := d.toNat + j
      num := ⟨MvPolynomial.X m ^ (-d).toNat * a,
        hdeg ▸ SetLike.mul_mem_graded (X_pow_mem_grading K 4 m _) ha⟩
      den := ⟨MvPolynomial.X m ^ d.toNat * b,
        SetLike.mul_mem_graded (X_pow_mem_grading K 4 m _) hb⟩
      den_mem := Submonoid.mul_mem _
        (pt.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV x.2) _) (hn ⟨x.1, hxW⟩) }, ?_⟩
  change Localization.mk _ _ = _
  have hfx : f.1 x = Localization.mk a ⟨b, hn ⟨x.1, hxW⟩⟩ := hv ⟨x.1, hxW⟩
  rw [hfx, Localization.mk_mul]; rfl

lemma twistChart_prop2 (K : Type) [Field K] (d : ℤ) (m : Fin 5)
    {V : (projSpace K 4).Opens} (hV : V ≤ chartOpen K m)
    (f : (serreTwist K 4 d).val.obj (op V)) :
    (ProjectiveSpectrum.StructureSheaf.isLocallyFraction (polyGrading K 4)).pred
      (fun x : V => Classical.choose (exists_twistChartVal2 K d m hV f x)) := fun x => by
  obtain ⟨W, hxW, incW, i, j, _, a, b, ha, hb, hn, hv⟩ := f.2 x
  have hdeg : (-d).toNat + i = d.toNat + j := by omega
  exact ⟨W, hxW, incW, d.toNat + j,
    ⟨MvPolynomial.X m ^ (-d).toNat * a,
      hdeg ▸ SetLike.mul_mem_graded (X_pow_mem_grading K 4 m _) ha⟩,
    ⟨MvPolynomial.X m ^ d.toNat * b,
      SetLike.mul_mem_graded (X_pow_mem_grading K 4 m _) hb⟩,
    fun y => Submonoid.mul_mem _
      (y.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV (incW.le y.2)) _) (hn y),
    fun y => HomogeneousLocalization.val_injective _ <|
      (Classical.choose_spec (exists_twistChartVal2 K d m hV f ⟨y.1, incW.le y.2⟩)).trans
        ((congrArg _ (hv y)).trans (Localization.mk_mul _ _ _ _))⟩

noncomputable def twistChartLinearEquiv (K : Type) [Field K] (d : ℤ) (m : Fin 5)
    {V : (projSpace K 4).Opens} (hV : V ≤ chartOpen K m) :
    ((serreTwist K 4 d).val.obj (op V) : Type) ≃ₗ[(projSpace K 4).ringCatSheaf.obj.obj (op V)]
      ((projSpace K 4).ringCatSheaf.obj.obj (op V) : Type) where
  toFun f := ⟨fun x => Classical.choose (exists_twistChartVal2 K d m hV f x),
    twistChart_prop2 K d m hV f⟩
  map_add' f₁ f₂ := Subtype.ext (funext fun x => HomogeneousLocalization.val_injective _ <|
    (Classical.choose_spec (exists_twistChartVal2 K d m hV (f₁ + f₂) x)).trans <|
      (mul_add _ (f₁.1 x) (f₂.1 x)).trans <|
        (congrArg₂ (· + ·) (Classical.choose_spec (exists_twistChartVal2 K d m hV f₁ x)).symm
          (Classical.choose_spec (exists_twistChartVal2 K d m hV f₂ x)).symm).trans
          (HomogeneousLocalization.val_add _ _).symm)
  map_smul' r f := Subtype.ext (funext fun x => HomogeneousLocalization.val_injective _ <|
    (Classical.choose_spec (exists_twistChartVal2 K d m hV (r • f) x)).trans <|
      (mul_left_comm _ (r.1 x).val (f.1 x)).trans <|
        (congrArg ((r.1 x).val * ·)
          (Classical.choose_spec (exists_twistChartVal2 K d m hV f x)).symm).trans
          (HomogeneousLocalization.val_mul _ _).symm)
  invFun s :=
    { val := fun x => Localization.mk (MvPolynomial.X m ^ d.toNat)
        ⟨MvPolynomial.X m ^ (-d).toNat,
          x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV x.2) _⟩ * (s.1 x).val
      property := fun x => by
        obtain ⟨W, hxW, incW, k, a, b, hn, hv⟩ := s.2 x
        exact ⟨W, hxW, incW, d.toNat + k, (-d).toNat + k, by omega,
          MvPolynomial.X m ^ d.toNat * a.1, MvPolynomial.X m ^ (-d).toNat * b.1,
          SetLike.mul_mem_graded (X_pow_mem_grading K 4 m _) a.2,
          SetLike.mul_mem_graded (X_pow_mem_grading K 4 m _) b.2,
          fun y => Submonoid.mul_mem _
            (y.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV (incW.le y.2)) _) (hn y),
          fun y => by
            have hsy : (s.1 ⟨y.1, incW.le y.2⟩).val = Localization.mk a.1 ⟨b.1, hn y⟩ := by
              rw [show s.1 ⟨y.1, incW.le y.2⟩ = _ from hv y]; rfl
            exact (congrArg _ hsy).trans (Localization.mk_mul _ _ _ _)⟩ }
  left_inv f := Subtype.ext (funext fun x => by
    let pt : ProjectiveSpectrum (polyGrading K 4) := x.1
    let u₁ : pt.asHomogeneousIdeal.toIdeal.primeCompl :=
      ⟨MvPolynomial.X m ^ (-d).toNat, pt.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV x.2) _⟩
    let u₂ : pt.asHomogeneousIdeal.toIdeal.primeCompl :=
      ⟨MvPolynomial.X m ^ d.toNat, pt.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV x.2) _⟩
    have hmul : (Localization.mk u₂.1 u₁ * Localization.mk u₁.1 u₂ :
        Localization.AtPrime pt.asHomogeneousIdeal.toIdeal) = 1 := by
      rw [Localization.mk_mul, mul_comm u₂.1 u₁.1]; exact Localization.mk_self (u₁ * u₂)
    exact (congrArg _ (Classical.choose_spec (exists_twistChartVal2 K d m hV f x))).trans
      ((mul_assoc _ _ _).symm.trans ((congrArg (· * f.1 x) hmul).trans (one_mul _))))
  right_inv s := Subtype.ext (funext fun x => HomogeneousLocalization.val_injective _ (by
    let pt : ProjectiveSpectrum (polyGrading K 4) := x.1
    let u₁ : pt.asHomogeneousIdeal.toIdeal.primeCompl :=
      ⟨MvPolynomial.X m ^ d.toNat, pt.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV x.2) _⟩
    let u₂ : pt.asHomogeneousIdeal.toIdeal.primeCompl :=
      ⟨MvPolynomial.X m ^ (-d).toNat, pt.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV x.2) _⟩
    have hmul : (Localization.mk u₂.1 u₁ * Localization.mk u₁.1 u₂ :
        Localization.AtPrime pt.asHomogeneousIdeal.toIdeal) = 1 := by
      rw [Localization.mk_mul, mul_comm u₂.1 u₁.1]; exact Localization.mk_self (u₁ * u₂)
    exact (Classical.choose_spec (exists_twistChartVal2 K d m hV _ x)).trans
      ((mul_assoc _ _ _).symm.trans ((congrArg (· * (s.1 x).val) hmul).trans (one_mul _)))))

/-- Multiplication map `(serreTwist K 4 a).val ⊗ (serreTwist K 4 b).val ⟶ (serreTwist K 4 (a + b)).val`. -/
noncomputable abbrev commRingPre (X : Scheme.{0}) : X.Opensᵒᵖ ⥤ RingCat.{0} :=
  X.presheaf ⋙ forget₂ CommRingCat.{0} RingCat.{0}

noncomputable local instance instMonPre (X : Scheme.{0}) :
    MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
  inferInstanceAs (MonoidalCategory (PresheafOfModules (commRingPre X)))

noncomputable def presheafTensor (X : Scheme.{0})
    (P Q : PresheafOfModules X.ringCatSheaf.obj) :
    PresheafOfModules X.ringCatSheaf.obj :=
  P ⊗ Q

noncomputable def preTmul {X : Scheme.{0}}
    {P Q : PresheafOfModules X.ringCatSheaf.obj}
    {U : X.Opensᵒᵖ} (p : P.obj U) (q : Q.obj U) : (P ⊗ Q).obj U :=
  let P' : PresheafOfModules (commRingPre X) := P
  let Q' : PresheafOfModules (commRingPre X) := Q
  let p' : P'.obj U := p
  let q' : Q'.obj U := q
  (p' ⊗ₜ[(commRingPre X).obj U] q' : (P' ⊗ Q').obj U)

lemma preTmul_add {X : Scheme.{0}}
    {P Q : PresheafOfModules X.ringCatSheaf.obj}
    {U : X.Opensᵒᵖ} (p : P.obj U) (q₁ q₂ : Q.obj U) :
    preTmul p (q₁ + q₂) = preTmul p q₁ + preTmul p q₂ :=
  let P' : PresheafOfModules (commRingPre X) := P
  let Q' : PresheafOfModules (commRingPre X) := Q
  let p' : P'.obj U := p
  let q₁' : Q'.obj U := q₁
  let q₂' : Q'.obj U := q₂
  TensorProduct.tmul_add p' q₁' q₂'

lemma preAdd_tmul {X : Scheme.{0}}
    {P Q : PresheafOfModules X.ringCatSheaf.obj}
    {U : X.Opensᵒᵖ} (p₁ p₂ : P.obj U) (q : Q.obj U) :
    preTmul (p₁ + p₂) q = preTmul p₁ q + preTmul p₂ q :=
  let P' : PresheafOfModules (commRingPre X) := P
  let Q' : PresheafOfModules (commRingPre X) := Q
  let p₁' : P'.obj U := p₁
  let p₂' : P'.obj U := p₂
  let q' : Q'.obj U := q
  TensorProduct.add_tmul p₁' p₂' q'

lemma preTmul_smul {X : Scheme.{0}}
    {P Q : PresheafOfModules X.ringCatSheaf.obj}
    {U : X.Opensᵒᵖ} (r : X.ringCatSheaf.obj.obj U)
    (p : P.obj U) (q : Q.obj U) :
    preTmul p (r • q) = r • preTmul p q :=
  let P' : PresheafOfModules (commRingPre X) := P
  let Q' : PresheafOfModules (commRingPre X) := Q
  let r' : (commRingPre X).obj U := r
  let p' : P'.obj U := p
  let q' : Q'.obj U := q
  TensorProduct.tmul_smul r' p' q'

lemma preSmul_tmul {X : Scheme.{0}}
    {P Q : PresheafOfModules X.ringCatSheaf.obj}
    {U : X.Opensᵒᵖ} (r : X.ringCatSheaf.obj.obj U)
    (p : P.obj U) (q : Q.obj U) :
    preTmul (r • p) q = r • preTmul p q :=
  let P' : PresheafOfModules (commRingPre X) := P
  let Q' : PresheafOfModules (commRingPre X) := Q
  let r' : (commRingPre X).obj U := r
  let p' : P'.obj U := p
  let q' : Q'.obj U := q
  TensorProduct.smul_tmul' r' p' q'

noncomputable def preTensorLift {X : Scheme.{0}}
    {P Q Z : PresheafOfModules X.ringCatSheaf.obj}
    {U : X.Opensᵒᵖ}
    (b : (P.obj U : Type) →ₗ[X.ringCatSheaf.obj.obj U]
      (Q.obj U : Type) →ₗ[X.ringCatSheaf.obj.obj U] (Z.obj U : Type)) :
    (P ⊗ Q).obj U ⟶ Z.obj U :=
  let P' : PresheafOfModules (commRingPre X) := P
  let Q' : PresheafOfModules (commRingPre X) := Q
  let Z' : PresheafOfModules (commRingPre X) := Z
  let b' : (P'.obj U : Type) →ₗ[(commRingPre X).obj U]
    (Q'.obj U : Type) →ₗ[(commRingPre X).obj U] (Z'.obj U : Type) := b
  (ModuleCat.ofHom (TensorProduct.lift b') : (P' ⊗ Q').obj U ⟶ Z'.obj U)

noncomputable def preTensorMkHom {X : Scheme.{0}}
    {P Q Z : PresheafOfModules X.ringCatSheaf.obj}
    (b : ∀ U : X.Opensᵒᵖ,
      (P.obj U : Type) →ₗ[X.ringCatSheaf.obj.obj U]
        (Q.obj U : Type) →ₗ[X.ringCatSheaf.obj.obj U] (Z.obj U : Type))
    (hnat : ∀ {U₁ U₂ : X.Opensᵒᵖ} (inc : U₁ ⟶ U₂) (p : P.obj U₁) (q : Q.obj U₁),
      b U₂ (P.map inc p) (Q.map inc q) = Z.map inc (b U₁ p q)) :
    (P ⊗ Q) ⟶ Z :=
  let P' : PresheafOfModules (commRingPre X) := P
  let Q' : PresheafOfModules (commRingPre X) := Q
  let Z' : PresheafOfModules (commRingPre X) := Z
  ({ app := fun U => preTensorLift (b U)
     naturality := fun {_ _} inc => ModuleCat.hom_ext (TensorProduct.ext' fun p q =>
       hnat inc p q) } : (P' ⊗ Q') ⟶ Z')

lemma preTensor_hom_ext {X : Scheme.{0}}
    {P Q Z : PresheafOfModules X.ringCatSheaf.obj}
    {U : X.Opensᵒᵖ} {f g : (P ⊗ Q).obj U ⟶ Z.obj U}
    (h : ∀ (p : P.obj U) (q : Q.obj U), f (preTmul p q) = g (preTmul p q)) : f = g :=
  let P' : PresheafOfModules (commRingPre X) := P
  let Q' : PresheafOfModules (commRingPre X) := Q
  let Z' : PresheafOfModules (commRingPre X) := Z
  ModuleCat.hom_ext (f := (f : (P' ⊗ Q').obj U ⟶ Z'.obj U))
    (g := (g : (P' ⊗ Q').obj U ⟶ Z'.obj U)) (TensorProduct.ext' h)

noncomputable def serreTwistMulBilin (K : Type) [Field K] (a b : ℤ)
    (U : ((projSpace K 4).Opens)ᵒᵖ) :
    ((serreTwist K 4 a).val.obj U : Type) →ₗ[(projSpace K 4).ringCatSheaf.obj.obj U]
      ((serreTwist K 4 b).val.obj U : Type) →ₗ[(projSpace K 4).ringCatSheaf.obj.obj U]
        ((serreTwist K 4 (a + b)).val.obj U : Type) where
  toFun f :=
    { toFun := fun g =>
        { val := fun x => f.1 x * g.1 x
          property := fun x => by
            obtain ⟨Vf, hxf, incf, i₁, j₁, _, a₁, b₁, ha₁, hb₁, hn₁, hv₁⟩ := f.2 x
            obtain ⟨Vg, hxg, _, i₂, j₂, _, a₂, b₂, ha₂, hb₂, hn₂, hv₂⟩ := g.2 x
            exact ⟨Vf ⊓ Vg, ⟨hxf, hxg⟩, homOfLE inf_le_left ≫ incf,
              i₁ + i₂, j₁ + j₂, by omega, a₁ * a₂, b₁ * b₂,
              SetLike.mul_mem_graded ha₁ ha₂, SetLike.mul_mem_graded hb₁ hb₂,
              fun y => Submonoid.mul_mem _ (hn₁ ⟨y.1, y.2.1⟩) (hn₂ ⟨y.1, y.2.2⟩),
              fun y => (congrArg₂ (· * ·) (hv₁ ⟨y.1, y.2.1⟩) (hv₂ ⟨y.1, y.2.2⟩)).trans
                (Localization.mk_mul _ _ _ _)⟩ }
      map_add' := fun g₁ g₂ => Subtype.ext (funext fun x => mul_add _ (g₁.1 x) (g₂.1 x))
      map_smul' := fun r g => Subtype.ext (funext fun x => mul_left_comm _ _ _) }
  map_add' f₁ f₂ := LinearMap.ext fun g =>
    Subtype.ext (funext fun x => add_mul (f₁.1 x) (f₂.1 x) (g.1 x))
  map_smul' r f := LinearMap.ext fun g =>
    Subtype.ext (funext fun x => mul_assoc (r.1 x).val (f.1 x) (g.1 x))

noncomputable def serreTwistMulPre (K : Type) [Field K] (a b : ℤ) :
    presheafTensor (projSpace K 4) (serreTwist K 4 a).val (serreTwist K 4 b).val ⟶
      (serreTwist K 4 (a + b)).val :=
  preTensorMkHom (serreTwistMulBilin K a b) fun _ _ _ => rfl

/-- The twisting endofunctor `M ↦ twist K 4 M t` preserves all colimits (composite of two
colimit-preserving functors: `tensorRight` and `sheafification`). -/
noncomputable def twistFunctor (K : Type) [Field K] (t : ℤ) :
    (projSpace K 4).Modules ⥤ (projSpace K 4).Modules :=
  SheafOfModules.forget _ ⋙
    MonoidalCategory.tensorRight (serreTwist K 4 t).val ⋙
    PresheafOfModules.sheafification (𝟙 (projSpace K 4).ringCatSheaf.obj)

noncomputable def twistSerreTwistIso (K : Type) [Field K] (a b : ℤ) :
    (twistFunctor K b).obj (serreTwist K 4 a) ≅ serreTwist K 4 (a + b) :=
  sheafifyIsoOfChartBij (chartOpen_cover K) _ _ (serreTwistMulPre K a b) fun m V hV => by
    let Pa : PresheafOfModules (commRingPre (projSpace K 4)) := (serreTwist K 4 a).val
    let Pb : PresheafOfModules (commRingPre (projSpace K 4)) := (serreTwist K 4 b).val
    let Pab : PresheafOfModules (commRingPre (projSpace K 4)) := (serreTwist K 4 (a + b)).val
    let ea : (Pa.obj (op V) : Type) ≃ₗ[(commRingPre (projSpace K 4)).obj (op V)]
        ((commRingPre (projSpace K 4)).obj (op V) : Type) := twistChartLinearEquiv K a m hV
    let eb : (Pb.obj (op V) : Type) ≃ₗ[(commRingPre (projSpace K 4)).obj (op V)]
        ((commRingPre (projSpace K 4)).obj (op V) : Type) := twistChartLinearEquiv K b m hV
    let eab : (Pab.obj (op V) : Type) ≃ₗ[(commRingPre (projSpace K 4)).obj (op V)]
        ((commRingPre (projSpace K 4)).obj (op V) : Type) := twistChartLinearEquiv K (a + b) m hV
    let eT := (TensorProduct.congr ea eb).trans
      ((TensorProduct.lid ((commRingPre (projSpace K 4)).obj (op V))
        ((commRingPre (projSpace K 4)).obj (op V) : Type)).trans eab.symm)
    let isoT : (Pa ⊗ Pb).obj (op V) ≅ Pab.obj (op V) := eT.toModuleIso
    let fwdHom : (Pa ⊗ Pb).obj (op V) ⟶ Pab.obj (op V) := (serreTwistMulPre K a b).app (op V)
    have heq : fwdHom = isoT.hom :=
      ModuleCat.hom_ext (TensorProduct.ext' fun f g => Subtype.ext (funext fun x => by
        have hfa : (ea.symm (ea f)).1 x = f.1 x :=
          congrFun (congrArg Subtype.val (ea.symm_apply_apply f)) x
        have hgb : (eb.symm (eb g)).1 x = g.1 x :=
          congrFun (congrArg Subtype.val (eb.symm_apply_apply g)) x
        have hxa : (ea.symm (ea f)).1 x =
            Localization.mk (MvPolynomial.X m ^ a.toNat)
              ⟨MvPolynomial.X m ^ (-a).toNat,
                x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV x.2) _⟩ *
              ((ea f).1 x).val := rfl
        have hxb : (eb.symm (eb g)).1 x =
            Localization.mk (MvPolynomial.X m ^ b.toNat)
              ⟨MvPolynomial.X m ^ (-b).toNat,
                x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV x.2) _⟩ *
              ((eb g).1 x).val := rfl
        have hL : (serreTwistMulBilin K a b (op V) f g).1 x = f.1 x * g.1 x := rfl
        have hR : (eab.symm (ea f * eb g)).1 x =
            Localization.mk (MvPolynomial.X m ^ (a + b).toNat)
              ⟨MvPolynomial.X m ^ (-(a + b)).toNat,
                x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV x.2) _⟩ *
              (((ea f).1 x).val * ((eb g).1 x).val) := by
          change _ * ((ea f * eb g).1 x).val = _
          exact congrArg (_ * ·) (HomogeneousLocalization.val_mul ((ea f).1 x) ((eb g).1 x))
        change (serreTwistMulBilin K a b (op V) f g).1 x = (eab.symm (ea f * eb g)).1 x
        rw [hL, hR, ← hfa, ← hgb, hxa, hxb]
        have hpow : (Localization.mk (MvPolynomial.X m ^ a.toNat)
              ⟨MvPolynomial.X m ^ (-a).toNat,
                x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV x.2) _⟩ *
            Localization.mk (MvPolynomial.X m ^ b.toNat)
              ⟨MvPolynomial.X m ^ (-b).toNat,
                x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV x.2) _⟩ :
            Localization.AtPrime x.1.asHomogeneousIdeal.toIdeal) =
          Localization.mk (MvPolynomial.X m ^ (a + b).toNat)
            ⟨MvPolynomial.X m ^ (-(a + b)).toNat,
              x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV x.2) _⟩ := by
          rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          refine ⟨1, ?_⟩
          simp only [OneMemClass.coe_one, Submonoid.coe_mul, one_mul, ← pow_add]
          have hexp : (-(a + b)).toNat + (a.toNat + b.toNat) =
              (-a).toNat + (-b).toNat + (a + b).toNat := by omega
          exact congrArg (fun k : ℕ => (MvPolynomial.X m : MvPolynomial (Fin 5) K) ^ k) hexp
        exact (@mul_mul_mul_comm (Localization.AtPrime x.1.asHomogeneousIdeal.toIdeal) _
          _ _ _ _).trans (congrArg (· * (((ea f).1 x).val * ((eb g).1 x).val)) hpow)))
    have hli : ∀ z, isoT.inv (fwdHom z) = z := fun z => by
      rw [heq]; exact ConcreteCategory.congr_hom isoT.hom_inv_id z
    have hri : ∀ w, fwdHom (isoT.inv w) = w := fun w => by
      rw [heq]; exact ConcreteCategory.congr_hom isoT.inv_hom_id w
    exact ⟨fun u v huv => (hli u).symm.trans ((congrArg isoT.inv huv).trans (hli v)),
      fun w => ⟨isoT.inv w, hri w⟩⟩

lemma sheafifyIsoOfChartBij_unit {X : Scheme.{0}} {ch : Fin 5 → X.Opens}
    (hcov : ∀ W : X.Opens, W ≤ ⨆ m : Fin 5, W ⊓ ch m)
    (P : PresheafOfModules X.ringCatSheaf.obj) (Q : X.Modules) (φ : P ⟶ Q.val)
    (hbij : ∀ (m : Fin 5) (V : X.Opens), V ≤ ch m → Function.Bijective (φ.app (op V))) :
    (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app P ≫
      (sheafifyIsoOfChartBij hcov P Q φ hbij).hom.val = φ :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv
    P Q).apply_symm_apply φ

lemma twistSerreTwistIso_unit (K : Type) [Field K] (a b : ℤ) :
    (PresheafOfModules.sheafificationAdjunction
        (𝟙 (projSpace K 4).ringCatSheaf.obj)).unit.app
        ((MonoidalCategory.tensorRight (serreTwist K 4 b).val).obj (serreTwist K 4 a).val) ≫
      (twistSerreTwistIso K a b).hom.val =
    serreTwistMulPre K a b :=
  sheafifyIsoOfChartBij_unit (chartOpen_cover K) _ _ (serreTwistMulPre K a b) _

/-- `twistFunctor K t` preserves colimits of every small shape (since `forget ⊣ sheafification`
gives: for any `c : Cocone F` that is a colimit in `X.Modules`, `F ⋙ forget ⟶ (sheafify)^⁻¹`
reflects via `sheafificationAdjunction`!). -/
noncomputable def tensorSheafFunctor {X : Scheme.{0}} (S : X.Modules) :
    X.Modules ⥤ X.Modules :=
  SheafOfModules.forget _ ⋙
    MonoidalCategory.tensorRight S.val ⋙
    PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)

noncomputable def twistHomGrp {X : Scheme.{0}} (S Z : X.Modules)
    (U : X.Opensᵒᵖ) : AddSubgroup
    (∀ (V : X.Opens) (_ : V ⟶ U.unop),
      (S.val.obj (op V) : Type) →ₗ[X.ringCatSheaf.obj.obj (op V)]
        (Z.val.obj (op V) : Type)) where
  carrier := { φ | ∀ (W V : X.Opens) (iWV : W ⟶ V) (iVU : V ⟶ U.unop) x,
    Z.val.map iWV.op (φ V iVU x) = φ W (iWV ≫ iVU) (S.val.map iWV.op x) }
  zero_mem' _ _ _ _ _ := map_zero _
  add_mem' {a b} ha hb W V iWV iVU x := by
    change Z.val.map iWV.op (a V iVU x + b V iVU x) = _
    rw [map_add, ha, hb]; rfl
  neg_mem' {a} ha W V iWV iVU x := by
    change Z.val.map iWV.op (-(a V iVU x)) = _
    rw [map_neg, ha]; rfl

noncomputable local instance twistHomMod {X : Scheme.{0}} (S Z : X.Modules) (U : X.Opensᵒᵖ) :
    Module (X.ringCatSheaf.obj.obj U) (twistHomGrp S Z U) where
  smul r φ := ⟨fun V iV => X.ringCatSheaf.obj.map iV.op r • φ.1 V iV,
    fun W V iWV iVU x => by
      change Z.val.map iWV.op (X.ringCatSheaf.obj.map iVU.op r • φ.1 V iVU x) =
        X.ringCatSheaf.obj.map (iWV ≫ iVU).op r • _
      exact (PresheafOfModules.map_smul Z.val iWV.op _ (φ.1 V iVU x)).trans
        ((congrArg _ (φ.2 W V iWV iVU x)).trans
          (congrArg (· • _) (Functor.map_comp_apply X.ringCatSheaf.obj iVU.op iWV.op r).symm))⟩
  one_smul φ := Subtype.ext (funext fun V => funext fun iV => LinearMap.ext fun x =>
    (congrArg (· • φ.1 V iV x) (X.ringCatSheaf.obj.map iV.op).hom.map_one).trans (one_smul _ _))
  mul_smul r s φ := Subtype.ext (funext fun V => funext fun iV => LinearMap.ext fun x =>
    (congrArg (· • φ.1 V iV x) ((X.ringCatSheaf.obj.map iV.op).hom.map_mul r s)).trans
      (mul_smul _ _ _))
  smul_zero _ := Subtype.ext (funext fun _ => funext fun _ => LinearMap.ext fun _ => smul_zero _)
  smul_add _ _ _ := Subtype.ext (funext fun _ => funext fun _ => LinearMap.ext fun _ =>
    smul_add _ _ _)
  add_smul r s φ := Subtype.ext (funext fun V => funext fun iV => LinearMap.ext fun x =>
    (congrArg (· • φ.1 V iV x) ((X.ringCatSheaf.obj.map iV.op).hom.map_add r s)).trans
      (add_smul _ _ _))
  zero_smul φ := Subtype.ext (funext fun V => funext fun iV => LinearMap.ext fun x =>
    (congrArg (· • φ.1 V iV x) (X.ringCatSheaf.obj.map iV.op).hom.map_zero).trans (zero_smul _ _))

noncomputable def twistHomPresheaf {X : Scheme.{0}} (S Z : X.Modules) :
    PresheafOfModules X.ringCatSheaf.obj where
  obj U := ModuleCat.of (X.ringCatSheaf.obj.obj U) (twistHomGrp S Z U)
  map {_ U₂} inc := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map inc).hom).obj
      (ModuleCat.of (X.ringCatSheaf.obj.obj U₂) (twistHomGrp S Z U₂)))
    { toFun := fun φ => ⟨fun V iV => φ.1 V (iV ≫ inc.unop),
        fun W V iWV iVU x => φ.2 W V iWV (iVU ≫ inc.unop) x⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun r φ => Subtype.ext (funext fun V => funext fun iV => LinearMap.ext
        fun x => congrArg (· • φ.1 V (iV ≫ inc.unop) x)
          (Functor.map_comp_apply X.ringCatSheaf.obj inc iV.op r)) }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun φ =>
    Subtype.ext (funext fun V => funext fun iV => congrArg (φ.1 V) (Category.comp_id iV)))
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun φ =>
    Subtype.ext (funext fun V => funext fun iV =>
      congrArg (φ.1 V) (Category.assoc iV _ _).symm))

lemma twistHomPresheaf_isSheaf {X : Scheme.{0}} (S Z : X.Modules) :
    TopCat.Presheaf.IsSheaf (twistHomPresheaf S Z).presheaf :=
  (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (CategoryTheory.forget AddCommGrpCat.{0})
    (twistHomPresheaf S Z).presheaf).mpr <|
    (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing
      ((twistHomPresheaf S Z).presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{0})).mpr
      fun ι U (sf : ∀ i : ι, twistHomGrp S Z (op (U i))) hcomp => by
        have hcompat : ∀ (i j : ι) (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j),
            (sf i).1 W (homOfLE hi) = (sf j).1 W (homOfLE hj) := fun i j W hi hj =>
          congrFun (congrFun (congrArg Subtype.val (hcomp i j)) W) (homOfLE (le_inf hi hj))
        have hgl : ∀ (V : X.Opens) (_ : V ⟶ iSup U) (x : S.val.obj (op V)),
            ∃! z : Z.val.obj (op V), ∀ i : ι,
              Z.val.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op z =
                (sf i).1 (V ⊓ U i) (homOfLE inf_le_right)
                  (S.val.map (homOfLE inf_le_left).op x) := fun V iV x => by
          obtain ⟨z, hz, hu⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨Z.val.presheaf, Z.isSheaf⟩
            (fun i => V ⊓ U i) V (fun _ => homOfLE inf_le_left)
            (fun y hy => by
              obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (iV.le hy)
              exact Opens.mem_iSup.mpr ⟨i, hy, hi⟩)
            (fun i => (sf i).1 (V ⊓ U i) (homOfLE inf_le_right)
              (S.val.map (homOfLE inf_le_left).op x))
            (fun i j => by
              let Vij : X.Opens := (V ⊓ U i) ⊓ (V ⊓ U j)
              have hc := LinearMap.congr_fun
                (hcompat i j Vij (le_trans inf_le_left inf_le_right)
                  (le_trans inf_le_right inf_le_right))
                (S.val.map (homOfLE (le_trans inf_le_left inf_le_left)).op x)
              have hL : Z.val.map (homOfLE (inf_le_left : Vij ≤ V ⊓ U i)).op
                  ((sf i).1 (V ⊓ U i) (homOfLE inf_le_right)
                    (S.val.map (homOfLE inf_le_left).op x)) =
                (sf i).1 Vij (homOfLE (le_trans inf_le_left inf_le_right))
                  (S.val.map (homOfLE (le_trans inf_le_left inf_le_left)).op x) :=
                ((sf i).2 Vij (V ⊓ U i) (homOfLE inf_le_left) (homOfLE inf_le_right) _).trans
                  (congrArg ((sf i).1 Vij (homOfLE (le_trans inf_le_left inf_le_right)))
                    (S.val.map_comp_apply (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op
                      (homOfLE (inf_le_left : Vij ≤ V ⊓ U i)).op x).symm)
              have hR : Z.val.map (homOfLE (inf_le_right : Vij ≤ V ⊓ U j)).op
                  ((sf j).1 (V ⊓ U j) (homOfLE inf_le_right)
                    (S.val.map (homOfLE inf_le_left).op x)) =
                (sf j).1 Vij (homOfLE (le_trans inf_le_right inf_le_right))
                  (S.val.map (homOfLE (le_trans inf_le_left inf_le_left)).op x) :=
                ((sf j).2 Vij (V ⊓ U j) (homOfLE inf_le_right) (homOfLE inf_le_right) _).trans
                  (congrArg ((sf j).1 Vij (homOfLE (le_trans inf_le_right inf_le_right)))
                    (S.val.map_comp_apply (homOfLE (inf_le_left : V ⊓ U j ≤ V)).op
                      (homOfLE (inf_le_right : Vij ≤ V ⊓ U j)).op x).symm)
              exact hL.trans (hc.trans hR.symm))
          exact ⟨z, fun i => hz i, fun y hy => hu y fun i => hy i⟩
        let glSec : twistHomGrp S Z (op (iSup U)) :=
          ⟨fun V iV =>
            { toFun := fun x => (hgl V iV x).choose
              map_add' := fun x₁ x₂ =>
                (hgl V iV (x₁ + x₂)).unique (hgl V iV (x₁ + x₂)).choose_spec.1 fun i =>
                  (map_add (Z.val.map (homOfLE inf_le_left).op).hom _ _).trans
                    ((congrArg₂ (· + ·) ((hgl V iV x₁).choose_spec.1 i)
                      ((hgl V iV x₂).choose_spec.1 i)).trans
                      ((((sf i).1 _ _).map_add _ _).symm.trans
                        (congrArg ((sf i).1 _ _)
                          (map_add (S.val.map (homOfLE inf_le_left).op).hom x₁ x₂).symm)))
              map_smul' := fun r x =>
                (hgl V iV (r • x)).unique (hgl V iV (r • x)).choose_spec.1 fun i =>
                  (PresheafOfModules.map_smul Z.val (homOfLE inf_le_left).op r _).trans <|
                    (congrArg _ ((hgl V iV x).choose_spec.1 i)).trans <|
                      (((sf i).1 _ _).map_smul _ _).symm.trans <|
                        congrArg ((sf i).1 _ _)
                          (PresheafOfModules.map_smul S.val (homOfLE inf_le_left).op r x).symm },
            fun V₁ V₂ i₁₂ i₂ x => (hgl V₁ (i₁₂ ≫ i₂) _).unique
              (fun i => by
                let k : V₁ ⊓ U i ⟶ V₂ ⊓ U i := homOfLE (inf_le_inf_right _ i₁₂.le)
                exact (mod_res_comm Z.val (homOfLE inf_le_left) i₁₂ k (homOfLE inf_le_left)
                  (hgl V₂ i₂ x).choose).trans <|
                  (congrArg _ ((hgl V₂ i₂ x).choose_spec.1 i)).trans <|
                    ((sf i).2 _ _ k (homOfLE inf_le_right) _).trans <|
                      congrArg ((sf i).1 _ _) <|
                        mod_res_comm S.val k (homOfLE inf_le_left) (homOfLE inf_le_left) i₁₂ x)
              (hgl V₁ (i₁₂ ≫ i₂) _).choose_spec.1⟩
        exact ⟨glSec, fun i => Subtype.ext (funext fun V => funext fun iV => LinearMap.ext fun x =>
          (hgl V (iV ≫ Opens.leSupr U i) x).unique
            (hgl V (iV ≫ Opens.leSupr U i) x).choose_spec.1 fun j =>
              ((sf i).2 (V ⊓ U j) V (homOfLE inf_le_left) iV x).trans
                (LinearMap.congr_fun (hcompat i j (V ⊓ U j)
                  (le_trans inf_le_left iV.le) inf_le_right) _)),
          fun (g : twistHomGrp S Z (op (iSup U))) hg =>
            Subtype.ext (funext fun V => funext fun iV => LinearMap.ext fun x =>
              (hgl V iV x).unique (fun i => (g.2 (V ⊓ U i) V (homOfLE inf_le_left) iV x).trans
                (LinearMap.congr_fun (congrFun (congrFun (congrArg Subtype.val (hg i)) (V ⊓ U i))
                  (homOfLE inf_le_right)) _)) (hgl V iV x).choose_spec.1)⟩

noncomputable def twistHomSheaf {X : Scheme.{0}} (S Z : X.Modules) : X.Modules where
  val := twistHomPresheaf S Z
  isSheaf := twistHomPresheaf_isSheaf S Z

noncomputable def twistUncurryBilin {X : Scheme.{0}} (S : X.Modules)
    {M Z : X.Modules} (β : M ⟶ twistHomSheaf S Z) (U : X.Opensᵒᵖ) :
    (M.val.obj U : Type) →ₗ[X.ringCatSheaf.obj.obj U]
      (S.val.obj U : Type) →ₗ[X.ringCatSheaf.obj.obj U] (Z.val.obj U : Type) where
  toFun m := (β.val.app U m).1 U.unop (𝟙 U.unop)
  map_add' m₁ m₂ := LinearMap.ext fun y =>
    congrArg (fun q : twistHomGrp S Z U => q.1 U.unop (𝟙 U.unop) y)
      (map_add (β.val.app U).hom m₁ m₂)
  map_smul' r m := LinearMap.ext fun y =>
    (congrArg (fun q : twistHomGrp S Z U => q.1 U.unop (𝟙 U.unop) y)
      ((β.val.app U).hom.map_smul r m)).trans
      (congrArg (· • (β.val.app U m).1 U.unop (𝟙 U.unop) y)
        (ConcreteCategory.congr_hom (X.ringCatSheaf.obj.map_id U) r))

noncomputable def twistPreCurryTo {X : Scheme.{0}} (S M Z : X.Modules)
    (α : presheafTensor X M.val S.val ⟶ Z.val) : M ⟶ twistHomSheaf S Z where
  val :=
    { app := fun _ => ModuleCat.ofHom
        { toFun := fun m =>
            ⟨fun V iV =>
              let mv : M.val.obj (op V) := M.val.map iV.op m
              { toFun := fun y => α.app (op V) (preTmul (P := M.val) (Q := S.val) mv y)
                map_add' := fun y₁ y₂ =>
                  (congrArg (α.app (op V)) (preTmul_add (P := M.val) (Q := S.val) mv y₁ y₂)).trans
                    (map_add (α.app (op V)).hom _ _)
                map_smul' := fun r y =>
                  (congrArg (α.app (op V)) (preTmul_smul (P := M.val) (Q := S.val) r mv y)).trans
                    ((α.app (op V)).hom.map_smul r _) },
              fun W _ iWV iVU y =>
                (PresheafOfModules.naturality_apply α iWV.op
                  (preTmul (P := M.val) (Q := S.val) (M.val.map iVU.op m) y)).symm.trans <|
                  congrArg (α.app (op W)) <|
                    congrArg (fun u : M.val.obj (op W) =>
                      preTmul (P := M.val) (Q := S.val) u (S.val.map iWV.op y))
                      (M.val.map_comp_apply iVU.op iWV.op m).symm⟩
          map_add' := fun m₁ m₂ => Subtype.ext (funext fun V => funext fun iV =>
            LinearMap.ext fun y =>
              let u₁ : M.val.obj (op V) := M.val.map iV.op m₁
              let u₂ : M.val.obj (op V) := M.val.map iV.op m₂
              (congrArg (fun u : M.val.obj (op V) =>
                α.app (op V) (preTmul (P := M.val) (Q := S.val) u y))
                (map_add (M.val.map iV.op).hom m₁ m₂)).trans <|
                (congrArg (α.app (op V)) (preAdd_tmul (P := M.val) (Q := S.val) u₁ u₂ y)).trans
                  (map_add (α.app (op V)).hom _ _))
          map_smul' := fun r m => Subtype.ext (funext fun V => funext fun iV =>
            LinearMap.ext fun y =>
              let mv : M.val.obj (op V) := M.val.map iV.op m
              (congrArg (fun u : M.val.obj (op V) =>
                α.app (op V) (preTmul (P := M.val) (Q := S.val) u y))
                (PresheafOfModules.map_smul M.val iV.op r m)).trans <|
                (congrArg (α.app (op V))
                  (preSmul_tmul (P := M.val) (Q := S.val)
                    (X.ringCatSheaf.obj.map iV.op r) mv y)).trans <|
                  (α.app (op V)).hom.map_smul _ _) }
      naturality := fun {_ _} inc => ModuleCat.hom_ext (LinearMap.ext fun m =>
        Subtype.ext (funext fun V => funext fun iV => LinearMap.ext fun y =>
          congrArg (fun u : M.val.obj (op V) =>
            α.app (op V) (preTmul (P := M.val) (Q := S.val) u y))
            (M.val.map_comp_apply inc iV.op m).symm)) }

noncomputable def twistPreCurryEquiv {X : Scheme.{0}} (S M Z : X.Modules) :
    (presheafTensor X M.val S.val ⟶ Z.val) ≃ (M ⟶ twistHomSheaf S Z) where
  toFun := twistPreCurryTo S M Z
  invFun β := preTensorMkHom (twistUncurryBilin S β) fun {U₁ U₂} inc m y => by
    have h1 := (β.val.app U₁ m).2 U₂.unop U₁.unop inc.unop (𝟙 U₁.unop) y
    have h2 := congrArg (fun q : twistHomGrp S Z U₂ =>
      (q.1 U₂.unop (𝟙 U₂.unop)) (S.val.map inc y))
      (PresheafOfModules.naturality_apply β.val inc m)
    exact h2.trans ((congrArg (fun k => ((β.val.app U₁ m).1 U₂.unop k) (S.val.map inc y))
      ((Category.id_comp inc.unop).trans (Category.comp_id inc.unop).symm)).trans h1.symm)
  left_inv α := PresheafOfModules.hom_ext fun U =>
    preTensor_hom_ext (P := M.val) (Q := S.val) (Z := Z.val) fun m y =>
      congrArg (fun u : M.val.obj U => α.app U (preTmul (P := M.val) (Q := S.val) u y))
        (ConcreteCategory.congr_hom (M.val.map_id U) m)
  right_inv β := SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun m =>
      Subtype.ext (funext fun V => funext fun iV => LinearMap.ext fun y =>
        (congrArg (fun q : twistHomGrp S Z (op V) => (q.1 V (𝟙 V)) y)
          (PresheafOfModules.naturality_apply β.val iV.op m)).trans
          (congrArg (fun k => ((β.val.app U m).1 V k) y) (Category.id_comp iV)))))

noncomputable def twistCurryEquiv {X : Scheme.{0}} (S M Z : X.Modules) :
    ((tensorSheafFunctor S).obj M ⟶ Z) ≃ (M ⟶ twistHomSheaf S Z) :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv
    (presheafTensor X M.val S.val) Z).trans (twistPreCurryEquiv S M Z)

lemma twistCurryEquiv_natural_left {X : Scheme.{0}} (S : X.Modules)
    {M₁ M₂ Z : X.Modules} (h : M₁ ⟶ M₂) (g : (tensorSheafFunctor S).obj M₂ ⟶ Z) :
    twistCurryEquiv S M₁ Z ((tensorSheafFunctor S).map h ≫ g) = h ≫ twistCurryEquiv S M₂ Z g := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let T : PresheafOfModules X.ringCatSheaf.obj ⥤ PresheafOfModules X.ringCatSheaf.obj :=
    MonoidalCategory.tensorRight S.val
  have hn := Adjunction.homEquiv_naturality_left adj (T.map h.val) g
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun m => Subtype.ext (funext fun V => funext fun iV =>
      LinearMap.ext fun y => ?_)))
  exact (ConcreteCategory.congr_hom
    (congrArg (fun k => PresheafOfModules.Hom.app k (op V)) hn)
    (preTmul (P := M₁.val) (M₁.val.map iV.op m) y)).trans
    (congrArg (fun u => (adj.homEquiv (T.obj M₂.val) Z g).app (op V)
      (preTmul (P := M₂.val) u y))
      (PresheafOfModules.naturality_apply h.val iV.op m))

lemma twistCurryEquiv_zero {X : Scheme.{0}} (S M Z : X.Modules) :
    twistCurryEquiv S M Z 0 = 0 :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun m => Subtype.ext (funext fun V => funext fun iV =>
      LinearMap.ext fun y => by
        let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
        let T : PresheafOfModules X.ringCatSheaf.obj ⥤ PresheafOfModules X.ringCatSheaf.obj :=
          MonoidalCategory.tensorRight S.val
        have h0 : adj.homEquiv (T.obj M.val) Z (0 : (tensorSheafFunctor S).obj M ⟶ Z) = 0 := by
          change adj.unit.app (T.obj M.val) ≫ (0 : (tensorSheafFunctor S).obj M ⟶ Z).val = 0
          exact Limits.comp_zero
        exact ConcreteCategory.congr_hom
          (congrArg (fun k => PresheafOfModules.Hom.app k (op V)) h0)
          (preTmul (P := M.val) (M.val.map iV.op m) y))))

local instance tensorSheafFunctor_preservesZero {X : Scheme.{0}} (S : X.Modules) :
    (tensorSheafFunctor S).PreservesZeroMorphisms where
  map_zero A B := (twistCurryEquiv S A _).injective <|
    (twistCurryEquiv_natural_left S (0 : A ⟶ B) (𝟙 _)).trans <|
      Limits.zero_comp.trans (twistCurryEquiv_zero S A _).symm

local instance tensorSheafFunctor_additive {X : Scheme.{0}} (S : X.Modules) :
    (tensorSheafFunctor S).Additive where
  map_add {A B} f g := (twistCurryEquiv S A _).injective <| by
    let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
    let T : PresheafOfModules X.ringCatSheaf.obj ⥤ PresheafOfModules X.ringCatSheaf.obj :=
      MonoidalCategory.tensorRight S.val
    have hadd : ∀ u v : (tensorSheafFunctor S).obj A ⟶ (tensorSheafFunctor S).obj B,
        twistCurryEquiv S A _ (u + v) = twistCurryEquiv S A _ u + twistCurryEquiv S A _ v :=
      fun u v => SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ =>
        ModuleCat.hom_ext (LinearMap.ext fun m => Subtype.ext (funext fun V => funext fun iV =>
          LinearMap.ext fun y => by
            have hp : adj.homEquiv (T.obj A.val) _ (u + v) =
                adj.homEquiv (T.obj A.val) _ u + adj.homEquiv (T.obj A.val) _ v :=
              Preadditive.comp_add _ _ _ (adj.unit.app (T.obj A.val)) u.val v.val
            exact ConcreteCategory.congr_hom
              (congrArg (fun k => PresheafOfModules.Hom.app k (op V)) hp)
              (preTmul (P := A.val) (A.val.map iV.op m) y))))
    have h1 := twistCurryEquiv_natural_left S (f + g) (𝟙 _)
    have h2 := twistCurryEquiv_natural_left S f (𝟙 _)
    have h3 := twistCurryEquiv_natural_left S g (𝟙 _)
    rw [Category.comp_id] at h1 h2 h3
    rw [hadd, h2, h3, ← Preadditive.add_comp, ← h1]

lemma tensorSheafCokernel_desc {X : Scheme.{0}} (S : X.Modules)
    {A B : X.Modules} (f : A ⟶ B) (Z : X.Modules) (gB : (tensorSheafFunctor S).obj B ⟶ Z)
    (hcond : (tensorSheafFunctor S).map f ≫ gB = 0) :
    ∃! l : (tensorSheafFunctor S).obj (cokernel f) ⟶ Z,
      (tensorSheafFunctor S).map (cokernel.π f) ≫ l = gB := by
  have hfg0 : f ≫ twistCurryEquiv S B Z gB = 0 := by
    rw [← twistCurryEquiv_natural_left, hcond, twistCurryEquiv_zero]
  refine ⟨(twistCurryEquiv S (cokernel f) Z).symm
    (cokernel.desc f (twistCurryEquiv S B Z gB) hfg0), ?_, ?_⟩
  · apply (twistCurryEquiv S B Z).injective
    rw [twistCurryEquiv_natural_left, Equiv.apply_symm_apply, cokernel.π_desc]
  · intro m hm
    apply (twistCurryEquiv S (cokernel f) Z).injective
    rw [Equiv.apply_symm_apply]
    exact (cancel_epi (cokernel.π f)).mp
      ((twistCurryEquiv_natural_left S (cokernel.π f) m).symm.trans
        ((congrArg (twistCurryEquiv S B Z) hm).trans
          (cokernel.π_desc f _ hfg0).symm))

abbrev CokDescProp {C : Type _} [Category C] [Abelian C] (F : C ⥤ C) : Prop :=
  ∀ {A B : C} (f : A ⟶ B) (Z : C) (gB : F.obj B ⟶ Z),
    F.map f ≫ gB = 0 → ∃! l : F.obj (cokernel f) ⟶ Z, F.map (cokernel.π f) ≫ l = gB

noncomputable def funcCokernelIsColimit {C : Type _} [Category C] [Abelian C]
    (F : C ⥤ C) [F.PreservesZeroMorphisms] (hF : CokDescProp F) {A B : C} (f : A ⟶ B) :
    IsColimit (CokernelCofork.ofπ (F.map (cokernel.π f))
      (by rw [← Functor.map_comp, cokernel.condition, Functor.map_zero])) :=
  Cofork.IsColimit.mk _
    (fun s => (hF f s.pt s.π (by have hc := s.condition; rwa [Limits.zero_comp] at hc)).choose)
    (fun s => (hF f s.pt s.π
      (by have hc := s.condition; rwa [Limits.zero_comp] at hc)).choose_spec.1)
    (fun s m hm => (hF f s.pt s.π
      (by have hc := s.condition; rwa [Limits.zero_comp] at hc)).choose_spec.2 m hm)

noncomputable def funcCokernelIso {C : Type _} [Category C] [Abelian C]
    (F : C ⥤ C) [F.PreservesZeroMorphisms] (hF : CokDescProp F)
    {A B A' B' : C} (f : A ⟶ B) (f' : A' ⟶ B')
    (eA : F.obj A ≅ A') (eB : F.obj B ≅ B')
    (hcomm : F.map f ≫ eB.hom = eA.hom ≫ f') :
    F.obj (cokernel f) ≅ cokernel f' :=
  ((funcCokernelIsColimit F hF f).coconePointUniqueUpToIso (cokernelIsCokernel (F.map f))) ≪≫
    cokernel.mapIso _ _ eA eB hcomm

lemma funcCokernelIso_π {C : Type _} [Category C] [Abelian C]
    (F : C ⥤ C) [F.PreservesZeroMorphisms] (hF : CokDescProp F)
    {A B A' B' : C} (f : A ⟶ B) (f' : A' ⟶ B')
    (eA : F.obj A ≅ A') (eB : F.obj B ≅ B')
    (hcomm : F.map f ≫ eB.hom = eA.hom ≫ f') :
    F.map (cokernel.π f) ≫ (funcCokernelIso F hF f f' eA eB hcomm).hom =
      eB.hom ≫ cokernel.π f' :=
  (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ (cokernel.mapIso _ _ eA eB hcomm).hom)
      ((funcCokernelIsColimit F hF f).comp_coconePointUniqueUpToIso_hom
        (cokernelIsCokernel (F.map f)) WalkingParallelPair.one)).trans
      (cokernel.π_desc _ _ _)

/-- Split short exact sequence `0 → A →f B →p C → 0` of `R`-modules with retraction `ret` and
section `sec`. -/
structure SplitSES (R : Type) [CommRing R]
    (A B C : Type) [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] where
  f : A →ₗ[R] B
  ret : B →ₗ[R] A
  p : B →ₗ[R] C
  sec : C →ₗ[R] B
  ret_f : ∀ a, ret (f a) = a
  p_f : ∀ a, p (f a) = 0
  p_sec : ∀ c, p (sec c) = c
  decomp : ∀ b, f (ret b) + sec (p b) = b

lemma SplitSES.f_injective {R A B C : Type} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (E : SplitSES R A B C) :
    Function.Injective E.f :=
  Function.LeftInverse.injective E.ret_f

lemma SplitSES.p_surjective {R A B C : Type} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (E : SplitSES R A B C) :
    Function.Surjective E.p :=
  Function.RightInverse.surjective E.p_sec

lemma SplitSES.exact {R A B C : Type} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (E : SplitSES R A B C) (b : B) (hb : E.p b = 0) :
    ∃ a, E.f a = b :=
  ⟨E.ret b, by have h := E.decomp b; rwa [hb, map_zero, add_zero] at h⟩

lemma char2_sub {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0) (a b : R) :
    a - b = a + b := by
  have hnb : -b = b := (eq_neg_iff_add_eq_zero.mpr (h2 b)).symm
  rw [sub_eq_add_neg, hnb]

lemma char2_cancel {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0) (a b : R) :
    a + b + b = a := by
  rw [add_assoc, h2, add_zero]

lemma char2_cancel_left {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0) (a b : R) :
    b + (a + b) = a := by
  rw [← add_assoc, add_comm b a, add_assoc, h2, add_zero]

abbrev I5 := Fin 5
abbrev I10 := {p : Fin 5 × Fin 5 // p.1 < p.2}
abbrev I15 := {p : Fin 5 × Fin 5 // p.1 ≤ p.2}

def lt10 (u v : I10) : Prop :=
  u.1.1 < v.1.1 ∨ (u.1.1 = v.1.1 ∧ u.1.2 < v.1.2)

local instance instDecidableLt10 (u v : I10) : Decidable (lt10 u v) :=
  inferInstanceAs (Decidable (_ ∨ _))

lemma lt10_irrefl (u : I10) : ¬ lt10 u u := by
  unfold lt10; omega

lemma lt10_asymm {u v : I10} (h : lt10 u v) : ¬ lt10 v u := by
  unfold lt10 at h ⊢
  rcases h with h | ⟨h1, h2⟩
  · intro hv; rcases hv with hv | ⟨hv1, _⟩
    · exact lt_asymm h hv
    · exact ne_of_lt h hv1.symm
  · intro hv; rcases hv with hv | ⟨_, hv2⟩
    · exact ne_of_lt hv h1.symm
    · exact lt_asymm h2 hv2

lemma lt10_of_not {u v : I10} (hne : u ≠ v) (h : ¬ lt10 u v) : lt10 v u := by
  unfold lt10 at h ⊢
  rcases lt_trichotomy u.1.1 v.1.1 with h1 | h1 | h1
  · exact absurd (Or.inl h1) h
  · rcases lt_trichotomy u.1.2 v.1.2 with h2 | h2 | h2
    · exact absurd (Or.inr ⟨h1, h2⟩) h
    · exact absurd (Subtype.ext (Prod.ext h1 h2)) hne
    · exact Or.inr ⟨h1.symm, h2⟩
  · exact Or.inl h1

abbrev I45 := {q : I10 × I10 // lt10 q.1 q.2}

def mk10 {a b : Fin 5} (h : a ≠ b) : I10 :=
  if hab : a < b then ⟨(a, b), hab⟩
  else ⟨(b, a), lt_of_le_of_ne (le_of_not_gt hab) h.symm⟩

lemma mk10_comm {a b : Fin 5} (h : a ≠ b) : mk10 h = mk10 h.symm := by
  unfold mk10
  by_cases hab : a < b
  · have hba : ¬ b < a := not_lt_of_gt hab
    simp [hab, hba]
  · have hba : b < a := lt_of_le_of_ne (le_of_not_gt hab) h.symm
    simp [hab, hba]

lemma mk10_eq_self (u : I10) : mk10 (ne_of_lt u.2) = u := by
  unfold mk10; rw [dif_pos u.2]

lemma mk10_eq_swap (u : I10) : mk10 (ne_of_lt u.2).symm = u :=
  (mk10_comm _).trans (mk10_eq_self u)

def mk15 (a b : Fin 5) : I15 :=
  if hab : a ≤ b then ⟨(a, b), hab⟩ else ⟨(b, a), le_of_not_ge hab⟩

lemma mk15_comm (a b : Fin 5) : mk15 a b = mk15 b a := by
  unfold mk15
  rcases lt_trichotomy a b with h | h | h
  · simp [le_of_lt h, not_le_of_gt h]
  · subst h; simp
  · simp [le_of_lt h, not_le_of_gt h]

lemma mk15_eq_self (q : I15) : mk15 q.1.1 q.1.2 = q := by
  unfold mk15; rw [dif_pos q.2]

def mk45 {u v : I10} (h : u ≠ v) : I45 :=
  if huv : lt10 u v then ⟨(u, v), huv⟩ else ⟨(v, u), lt10_of_not h huv⟩

lemma mk45_comm {u v : I10} (h : u ≠ v) : mk45 h = mk45 h.symm := by
  unfold mk45
  by_cases huv : lt10 u v
  · simp [huv, lt10_asymm huv]
  · have hvu := lt10_of_not h huv
    simp [huv, hvu]

lemma mk45_eq_self (q : I45) : mk45 (fun h : q.1.1 = q.1.2 => lt10_irrefl q.1.1 (h ▸ q.2)) = q := by
  unfold mk45; rw [dif_pos q.2]

abbrev I4 (m : Fin 5) := {i : Fin 5 // i ≠ m}
abbrev I6 (m : Fin 5) := {u : I10 // u.1.1 ≠ m ∧ u.1.2 ≠ m}
abbrev J10 (m : Fin 5) := {q : I15 // q.1.1 ≠ m ∧ q.1.2 ≠ m}
abbrev J30 (m : Fin 5) := {p : I4 m × I4 m // p.2.1 < p.1.1} ⊕ (I6 m × I4 m)
abbrev J15 (m : Fin 5) := {q : I6 m × I6 m // lt10 q.1.1 q.2.1}

lemma mk10_not_I6 {m a : Fin 5} (h : a ≠ m) :
    ¬ ((mk10 h).1.1 ≠ m ∧ (mk10 h).1.2 ≠ m) := by
  unfold mk10
  by_cases ham : a < m <;> simp [ham]

lemma mk10_inj_I4 {m : Fin 5} {i j : I4 m} (h : mk10 i.2 = mk10 j.2) : i = j := by
  apply Subtype.ext
  unfold mk10 at h
  by_cases hi : i.1 < m <;> by_cases hj : j.1 < m <;> simp [hi, hj] at h
  · exact h
  · exact absurd h.1 i.2
  · exact absurd h.2 i.2
  · exact h

lemma mk10_ne_I4 {m : Fin 5} (i j : I4 m) (hij : i ≠ j) : mk10 i.2 ≠ mk10 j.2 :=
  fun h => hij (mk10_inj_I4 h)

lemma mk10_ne_I6 {m : Fin 5} (i : I4 m) (u : I6 m) : mk10 i.2 ≠ u.1 :=
  fun h => mk10_not_I6 i.2 (h ▸ u.2)

def mkJ10 {m : Fin 5} (i j : I4 m) : J10 m :=
  ⟨mk15 i.1 j.1, by
    unfold mk15
    by_cases h : i.1 ≤ j.1
    · rw [dif_pos h]; exact ⟨i.2, j.2⟩
    · rw [dif_neg h]; exact ⟨j.2, i.2⟩⟩

lemma mkJ10_comm {m : Fin 5} (i j : I4 m) : mkJ10 i j = mkJ10 j i :=
  Subtype.ext (mk15_comm i.1 j.1)

/-- Explicit bijection `I6 m ≃ Fin 6`. -/
def i6EquivFin6 (m : Fin 5) : I6 m ≃ Fin 6 :=
  let pred4 : I4 m ≃ Fin 4 :=
    { toFun := fun i =>
        if h : i.1 < m then ⟨i.1.1, by omega⟩ else ⟨i.1.1 - 1, by omega⟩
      invFun := fun a => ⟨m.succAbove a, Fin.succAbove_ne m a⟩
      left_inv := fun ⟨i, hi⟩ => Subtype.ext (Fin.ext (by
        have hne : i.1 ≠ m.1 := fun h => hi (Fin.ext h)
        by_cases h : i < m
        · dsimp only; rw [dif_pos h, Fin.succAbove_of_castSucc_lt]
          · rfl
          · exact Fin.lt_def.mpr h
        · dsimp only; rw [dif_neg h, Fin.succAbove_of_le_castSucc]
          · change (i.1 - 1) + 1 = i.1; have : m.1 < i.1 := by
              have : ¬ i.1 < m.1 := h; omega
            omega
          · change m.1 ≤ i.1 - 1; have : ¬ i.1 < m.1 := h; omega))
      right_inv := fun a => Fin.ext (by
        by_cases h : a.castSucc < m
        · have hs : m.succAbove a = a.castSucc := Fin.succAbove_of_castSucc_lt m a h
          simp only [hs, dif_pos h]; rfl
        · have hle : m ≤ a.castSucc := le_of_not_gt h
          have hs : m.succAbove a = a.succ := Fin.succAbove_of_le_castSucc m a hle
          have hlt : ¬ a.succ < m := not_lt_of_ge (le_trans hle (le_of_lt a.castSucc_lt_succ))
          simp only [hs, dif_neg hlt]; change (a.1 + 1) - 1 = a.1; omega) }
  have hmono : ∀ a b : Fin 4, m.succAbove a < m.succAbove b ↔ a < b :=
    fun a b => (Fin.strictMono_succAbove m).lt_iff_lt
  let toFin4Pair : I6 m ≃ {p : Fin 4 × Fin 4 // p.1 < p.2} :=
    { toFun := fun u =>
        let a := pred4 ⟨u.1.1.1, u.2.1⟩
        let b := pred4 ⟨u.1.1.2, u.2.2⟩
        ⟨(a, b), (hmono a b).mp (by
          have ha : m.succAbove a = u.1.1.1 := congrArg Subtype.val (pred4.left_inv ⟨u.1.1.1, u.2.1⟩)
          have hb : m.succAbove b = u.1.1.2 := congrArg Subtype.val (pred4.left_inv ⟨u.1.1.2, u.2.2⟩)
          rw [ha, hb]; exact u.1.2)⟩
      invFun := fun p =>
        ⟨⟨(m.succAbove p.1.1, m.succAbove p.1.2), (hmono p.1.1 p.1.2).mpr p.2⟩,
          Fin.succAbove_ne m p.1.1, Fin.succAbove_ne m p.1.2⟩
      left_inv := fun u => Subtype.ext (Subtype.ext (Prod.ext
        (congrArg Subtype.val (pred4.left_inv ⟨u.1.1.1, u.2.1⟩))
        (congrArg Subtype.val (pred4.left_inv ⟨u.1.1.2, u.2.2⟩))))
      right_inv := fun p => Subtype.ext (Prod.ext
        (pred4.right_inv p.1.1) (pred4.right_inv p.1.2)) }
  let pairEquiv : {p : Fin 4 × Fin 4 // p.1 < p.2} ≃ Fin 6 :=
    { toFun := fun ⟨(a, b), _⟩ =>
        if a = 0 then
          if b = 1 then 0 else if b = 2 then 1 else 2
        else if a = 1 then
          if b = 2 then 3 else 4
        else 5
      invFun := fun k =>
        match k with
        | ⟨0, _⟩ => ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.lt_def.mpr (by dsimp; omega)⟩
        | ⟨1, _⟩ => ⟨(⟨0, by omega⟩, ⟨2, by omega⟩), Fin.lt_def.mpr (by dsimp; omega)⟩
        | ⟨2, _⟩ => ⟨(⟨0, by omega⟩, ⟨3, by omega⟩), Fin.lt_def.mpr (by dsimp; omega)⟩
        | ⟨3, _⟩ => ⟨(⟨1, by omega⟩, ⟨2, by omega⟩), Fin.lt_def.mpr (by dsimp; omega)⟩
        | ⟨4, _⟩ => ⟨(⟨1, by omega⟩, ⟨3, by omega⟩), Fin.lt_def.mpr (by dsimp; omega)⟩
        | ⟨5, _⟩ => ⟨(⟨2, by omega⟩, ⟨3, by omega⟩), Fin.lt_def.mpr (by dsimp; omega)⟩
      left_inv := fun ⟨(a, b), h⟩ => by
        have hlt : a.1 < b.1 := h
        apply Subtype.ext; apply Prod.ext <;>
        (fin_cases a <;> fin_cases b <;> first | rfl | (simp at hlt))
      right_inv := fun k => by fin_cases k <;> rfl }
  toFin4Pair.trans pairEquiv

/-! ### Global linear map formulas parameterized by `x : Fin 5 → R` -/

def d4R {R : Type} [CommRing R] (x : Fin 5 → R) : R →ₗ[R] (I5 → R) where
  toFun r i := x i * r
  map_add' r₁ r₂ := funext fun i => mul_add (x i) r₁ r₂
  map_smul' c r := funext fun i => by simp [mul_left_comm]

def d3e {R : Type} [CommRing R] (x : Fin 5 → R) (a : Fin 5) (u : I10) : R :=
  (if a = u.1.1 then x u.1.2 else 0) + (if a = u.1.2 then x u.1.1 else 0)

def d3R {R : Type} [CommRing R] (x : Fin 5 → R) : (I5 → R) →ₗ[R] (I10 → R) where
  toFun v u := x u.1.2 * v u.1.1 + x u.1.1 * v u.1.2
  map_add' v₁ v₂ := funext fun u => by simp only [Pi.add_apply]; ring
  map_smul' c v := funext fun u => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma d3R_eq_sum {R : Type} [CommRing R] (x : Fin 5 → R) (v : I5 → R) (u : I10) :
    d3R x v u = ∑ a : Fin 5, d3e x a u * v a := by
  simp only [d3e, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

lemma d3R_comp_d4R {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (x : Fin 5 → R) (r : R) : d3R x (d4R x r) = 0 :=
  funext fun u => by
    change x u.1.2 * (x u.1.1 * r) + x u.1.1 * (x u.1.2 * r) = 0
    rw [mul_left_comm (x u.1.2)]; exact h2 _

lemma sum_d3e_mul_x {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (x : Fin 5 → R) (u : I10) : ∑ a : Fin 5, d3e x a u * x a = 0 := by
  rw [← d3R_eq_sum]
  simpa [d4R] using congrFun (d3R_comp_d4R h2 x 1) u

lemma d3e_mk10 {R : Type} [CommRing R] {m : Fin 5} (x : Fin 5 → R) (hx : x m = 1)
    (a : Fin 5) (j : I4 m) :
    d3e x a (mk10 j.2) = (if a = j.1 then 1 else 0) + (if a = m then x j.1 else 0) := by
  unfold d3e mk10
  by_cases hj : j.1 < m
  · simp [hj, hx]
  · simp [hj, hx, add_comm]

def alphaXR {R : Type} [CommRing R] (x : Fin 5 → R) : R →ₗ[R] (I15 → R) where
  toFun r q := x q.1.1 * x q.1.2 * r
  map_add' r₁ r₂ := funext fun q => mul_add _ r₁ r₂
  map_smul' c r := funext fun q => by simp [mul_left_comm, mul_assoc]

def alphaBR {R : Type} [CommRing R] (x : Fin 5 → R) : (I5 → R) →ₗ[R] (I15 → R) where
  toFun v q := if q.1.1 = q.1.2 then 0 else x q.1.2 * v q.1.1 + x q.1.1 * v q.1.2
  map_add' v₁ v₂ := funext fun q => by
    simp only [Pi.add_apply]; split_ifs
    · simp
    · ring
  map_smul' c v := funext fun q => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs
    · simp
    · ring

lemma alphaBR_apply_char2 {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (x : Fin 5 → R) (v : I5 → R) (q : I15) :
    alphaBR x v q = x q.1.2 * v q.1.1 + x q.1.1 * v q.1.2 := by
  change (if q.1.1 = q.1.2 then 0 else _) = _
  split_ifs with h
  · rw [h, h2]
  · rfl

lemma alphaBR_mk15 {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (x : Fin 5 → R) (v : I5 → R) (a b : Fin 5) :
    alphaBR x v (mk15 a b) = x b * v a + x a * v b := by
  rw [alphaBR_apply_char2 h2]; unfold mk15
  split_ifs <;> simp [add_comm]

lemma alphaXR_mk15 {R : Type} [CommRing R] (x : Fin 5 → R) (r : R) (a b : Fin 5) :
    alphaXR x r (mk15 a b) = x a * x b * r := by
  change x (mk15 a b).1.1 * x (mk15 a b).1.2 * r = _
  unfold mk15; split_ifs <;> ring

lemma alphaBR_comp_d4R {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (x : Fin 5 → R) (r : R) : alphaBR x (d4R x r) = 0 :=
  funext fun q => by
    rw [alphaBR_apply_char2 h2]; dsimp [d4R]
    rw [mul_left_comm (x q.1.2)]; exact h2 _

def betaRawR {R : Type} [CommRing R] (x : Fin 5 → R) :
    (I15 → R) →ₗ[R] (I10 → I5 → R) where
  toFun w u i := ∑ a : Fin 5, w (mk15 i a) * d3e x a u
  map_add' w₁ w₂ := funext fun u => funext fun i => by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c w := funext fun u => funext fun i => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

lemma betaRawR_comp_alphaXR {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (x : Fin 5 → R) (r : R) : betaRawR x (alphaXR x r) = 0 :=
  funext fun u => funext fun i => by
    change ∑ a : Fin 5, alphaXR x r (mk15 i a) * d3e x a u = 0
    have h : ∀ a : Fin 5, alphaXR x r (mk15 i a) * d3e x a u = (x i * r) * (d3e x a u * x a) :=
      fun a => by rw [alphaXR_mk15]; ring
    simp_rw [h, ← Finset.mul_sum, sum_d3e_mul_x h2, mul_zero]

lemma betaRawR_comp_alphaBR {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (x : Fin 5 → R) (v : I5 → R) (u : I10) :
    betaRawR x (alphaBR x v) u = d4R x (d3R x v u) :=
  funext fun i => by
    change ∑ a : Fin 5, alphaBR x v (mk15 i a) * d3e x a u = x i * d3R x v u
    have h : ∀ a : Fin 5, alphaBR x v (mk15 i a) * d3e x a u =
        v i * (d3e x a u * x a) + x i * (d3e x a u * v a) := fun a => by
      rw [alphaBR_mk15 h2]; ring
    simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, sum_d3e_mul_x h2, mul_zero,
      zero_add, d3R_eq_sum]

def gammaRawR {R : Type} [CommRing R] (x : Fin 5 → R) :
    (I10 → I5 → R) →ₗ[R] (I45 → R) where
  toFun g q := d3R x (g q.1.2) q.1.1 + d3R x (g q.1.1) q.1.2
  map_add' g₁ g₂ := funext fun q => by
    change d3R x (g₁ q.1.2 + g₂ q.1.2) q.1.1 + d3R x (g₁ q.1.1 + g₂ q.1.1) q.1.2 = _
    simp only [map_add, Pi.add_apply]; ring
  map_smul' c g := funext fun q => by
    change d3R x (c • g q.1.2) q.1.1 + d3R x (c • g q.1.1) q.1.2 = _
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma gammaRawR_comp_betaRawR {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (x : Fin 5 → R) (w : I15 → R) : gammaRawR x (betaRawR x w) = 0 :=
  funext fun q => by
    have hsym : ∀ u v : I10, d3R x (betaRawR x w v) u = d3R x (betaRawR x w u) v := fun u v => by
      simp only [d3R_eq_sum, betaRawR, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
      rw [mk15_comm i a]; ring
    change d3R x (betaRawR x w q.1.2) q.1.1 + d3R x (betaRawR x w q.1.1) q.1.2 = 0
    rw [hsym q.1.1 q.1.2]; exact h2 _

/-! ### The 5 chart split short exact sequences (when `x m = 1`) -/

def ses1 {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (m : Fin 5) (x : Fin 5 → R) (hx : x m = 1) :
    SplitSES R R (I5 → R) (I4 m → R) where
  f := d4R x
  ret := { toFun := fun v => v m, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  p :=
    { toFun := fun v i => v i.1 + x i.1 * v m
      map_add' := fun v₁ v₂ => funext fun i => by simp only [Pi.add_apply]; ring
      map_smul' := fun c v => funext fun i => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  sec :=
    { toFun := fun c i => if hi : i ≠ m then c ⟨i, hi⟩ else 0
      map_add' := fun c₁ c₂ => funext fun i => by
        by_cases hi : i ≠ m
        · dsimp only [Pi.add_apply]; rw [dif_pos hi, dif_pos hi, dif_pos hi]
        · dsimp only [Pi.add_apply]; rw [dif_neg hi, dif_neg hi, dif_neg hi, add_zero]
      map_smul' := fun r c => funext fun i => by
        by_cases hi : i ≠ m
        · dsimp only [Pi.smul_apply]; rw [dif_pos hi, dif_pos hi]; rfl
        · dsimp only [Pi.smul_apply]; rw [dif_neg hi, dif_neg hi, smul_zero] }
  ret_f r := by change x m * r = r; rw [hx, one_mul]
  p_f r := funext fun i => by
    change x i.1 * r + x i.1 * (x m * r) = 0
    rw [hx, one_mul]; exact h2 _
  p_sec c := funext fun i => by
    have hnm : ¬ m ≠ m := fun h => h rfl
    change (if hi : i.1 ≠ m then c ⟨i.1, hi⟩ else 0) + x i.1 * (if hi : m ≠ m then c ⟨m, hi⟩ else 0) = c i
    rw [dif_pos i.2, dif_neg hnm, mul_zero, add_zero]
  decomp v := funext fun i => by
    change x i * v m + (if hi : i ≠ m then v i + x i * v m else 0) = v i
    by_cases hi : i ≠ m
    · rw [dif_pos hi]; exact char2_cancel_left h2 (v i) (x i * v m)
    · rw [dif_neg hi, add_zero]
      have him : i = m := Classical.not_not.mp hi
      rw [him, hx, one_mul]

lemma d3R_sec1_mk10 {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (m : Fin 5) (x : Fin 5 → R) (hx : x m = 1) (c : I4 m → R) (j : I4 m) :
    d3R x ((ses1 h2 m x hx).sec c) (mk10 j.2) = c j := by
  rw [d3R_eq_sum]
  have h : ∀ a : Fin 5, d3e x a (mk10 j.2) * (ses1 h2 m x hx).sec c a =
      if a = j.1 then c j else 0 := fun a => by
    rw [d3e_mk10 x hx]
    change _ * (if hi : a ≠ m then c ⟨a, hi⟩ else 0) = _
    by_cases haj : a = j.1
    · subst haj; rw [if_pos rfl, if_neg j.2, add_zero, one_mul, dif_pos j.2, if_pos rfl]
    · by_cases ham : a = m
      · subst ham; have hnm : ¬ a ≠ a := fun h => h rfl
        rw [dif_neg hnm, mul_zero, if_neg haj]
      · simp [haj, ham]
  simp_rw [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

def ses2 {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (m : Fin 5) (x : Fin 5 → R) (hx : x m = 1) :
    SplitSES R (I4 m → R) (I10 → R) (I6 m → R) where
  f := (d3R x).comp (ses1 h2 m x hx).sec
  ret :=
    { toFun := fun w i => w (mk10 i.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  p :=
    { toFun := fun w u => w u.1 + x u.1.1.2 * w (mk10 u.2.1) + x u.1.1.1 * w (mk10 u.2.2)
      map_add' := fun w₁ w₂ => funext fun u => by simp only [Pi.add_apply]; ring
      map_smul' := fun c w => funext fun u => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  sec :=
    { toFun := fun z u => if hu : u.1.1 ≠ m ∧ u.1.2 ≠ m then z ⟨u, hu⟩ else 0
      map_add' := fun z₁ z₂ => funext fun u => by
        by_cases hu : u.1.1 ≠ m ∧ u.1.2 ≠ m
        · dsimp only [Pi.add_apply]; rw [dif_pos hu, dif_pos hu, dif_pos hu]
        · dsimp only [Pi.add_apply]; rw [dif_neg hu, dif_neg hu, dif_neg hu, add_zero]
      map_smul' := fun c z => funext fun u => by
        by_cases hu : u.1.1 ≠ m ∧ u.1.2 ≠ m
        · dsimp only [Pi.smul_apply]; rw [dif_pos hu, dif_pos hu]; rfl
        · dsimp only [Pi.smul_apply]; rw [dif_neg hu, dif_neg hu, smul_zero] }
  ret_f c := funext fun i => d3R_sec1_mk10 h2 m x hx c i
  p_f c := funext fun u => by
    change d3R x ((ses1 h2 m x hx).sec c) u.1 +
      x u.1.1.2 * d3R x ((ses1 h2 m x hx).sec c) (mk10 (⟨u.1.1.1, u.2.1⟩ : I4 m).2) +
      x u.1.1.1 * d3R x ((ses1 h2 m x hx).sec c) (mk10 (⟨u.1.1.2, u.2.2⟩ : I4 m).2) = 0
    rw [d3R_sec1_mk10, d3R_sec1_mk10]
    have hs1 : (ses1 h2 m x hx).sec c u.1.1.1 = c ⟨u.1.1.1, u.2.1⟩ := dif_pos u.2.1
    have hs2 : (ses1 h2 m x hx).sec c u.1.1.2 = c ⟨u.1.1.2, u.2.2⟩ := dif_pos u.2.2
    change (x u.1.1.2 * (ses1 h2 m x hx).sec c u.1.1.1 +
        x u.1.1.1 * (ses1 h2 m x hx).sec c u.1.1.2) + _ + _ = 0
    rw [hs1, hs2]
    set t1 := x u.1.1.2 * c ⟨u.1.1.1, u.2.1⟩
    set t2 := x u.1.1.1 * c ⟨u.1.1.2, u.2.2⟩
    have : (t1 + t2) + t1 + t2 = (t1 + t1) + (t2 + t2) := by ring
    rw [this, h2, h2, add_zero]
  p_sec z := funext fun u => by
    let sf : I10 → R := fun v => if hu : v.1.1 ≠ m ∧ v.1.2 ≠ m then z ⟨v, hu⟩ else 0
    change sf u.1 + x u.1.1.2 * sf (mk10 u.2.1) + x u.1.1.1 * sf (mk10 u.2.2) = z u
    dsimp only [sf]
    rw [dif_pos u.2, dif_neg (mk10_not_I6 u.2.1), dif_neg (mk10_not_I6 u.2.2), mul_zero, mul_zero, add_zero, add_zero]
  decomp w := funext fun u => by
    let retw : I4 m → R := fun i => w (mk10 i.2)
    have hmk_left : ∀ {v : I10} (hv : v.1.1 = m) (h2' : v.1.2 ≠ m), v = mk10 h2' :=
      fun {v} hv h2' => Subtype.ext (by
        have hlt : m < v.1.2 := hv ▸ v.2
        unfold mk10; rw [dif_neg (not_lt_of_gt hlt)]; exact Prod.ext hv rfl)
    have hmk_right : ∀ {v : I10} (h1 : v.1.1 ≠ m) (hv : v.1.2 = m), v = mk10 h1 :=
      fun {v} h1 hv => Subtype.ext (by
        have hlt : v.1.1 < m := hv ▸ v.2
        unfold mk10; rw [dif_pos hlt]; exact Prod.ext rfl hv)
    by_cases h1 : u.1.1 = m
    · have h2' : u.1.2 ≠ m := fun h => ne_of_lt u.2 (h1.trans h.symm)
      have hu : ¬ (u.1.1 ≠ m ∧ u.1.2 ≠ m) := fun h => h.1 h1
      change d3R x ((ses1 h2 m x hx).sec retw) u +
        (if hu' : u.1.1 ≠ m ∧ u.1.2 ≠ m then _ else 0) = w u
      rw [dif_neg hu, add_zero, hmk_left h1 h2']
      exact d3R_sec1_mk10 h2 m x hx retw ⟨u.1.2, h2'⟩
    · by_cases h2' : u.1.2 = m
      · have hu : ¬ (u.1.1 ≠ m ∧ u.1.2 ≠ m) := fun h => h.2 h2'
        change d3R x ((ses1 h2 m x hx).sec retw) u +
          (if hu' : u.1.1 ≠ m ∧ u.1.2 ≠ m then _ else 0) = w u
        rw [dif_neg hu, add_zero, hmk_right h1 h2']
        exact d3R_sec1_mk10 h2 m x hx retw ⟨u.1.1, h1⟩
      · have hu : u.1.1 ≠ m ∧ u.1.2 ≠ m := ⟨h1, h2'⟩
        change d3R x ((ses1 h2 m x hx).sec retw) u +
          (if hu' : u.1.1 ≠ m ∧ u.1.2 ≠ m then _ else 0) = w u
        rw [dif_pos hu]
        have hs1 : (ses1 h2 m x hx).sec retw u.1.1 = w (mk10 h1) := dif_pos h1
        have hs2 : (ses1 h2 m x hx).sec retw u.1.2 = w (mk10 h2') := dif_pos h2'
        change (x u.1.2 * (ses1 h2 m x hx).sec retw u.1.1 +
          x u.1.1 * (ses1 h2 m x hx).sec retw u.1.2) + _ = w u
        rw [hs1, hs2]
        change (x u.1.2 * w (mk10 h1) + x u.1.1 * w (mk10 h2')) + (w u + x u.1.2 * w (mk10 h1) + x u.1.1 * w (mk10 h2')) = w u
        have : (x u.1.2 * w (mk10 h1) + x u.1.1 * w (mk10 h2')) +
            (w u + x u.1.2 * w (mk10 h1) + x u.1.1 * w (mk10 h2')) =
            w u + ((x u.1.2 * w (mk10 h1) + x u.1.2 * w (mk10 h1)) +
              (x u.1.1 * w (mk10 h2') + x u.1.1 * w (mk10 h2'))) := by ring
        rw [this, h2, h2, add_zero, add_zero]

lemma d3R_eq_f2_p1 {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (m : Fin 5) (x : Fin 5 → R) (hx : x m = 1) (v : I5 → R) :
    d3R x v = (ses2 h2 m x hx).f ((ses1 h2 m x hx).p v) := by
  have hd := (ses1 h2 m x hx).decomp v
  refine (congrArg (d3R x) hd.symm).trans ?_
  rw [map_add]; change d3R x (d4R x _) + _ = _; rw [d3R_comp_d4R h2, zero_add]; rfl

def ses3 {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (m : Fin 5) (x : Fin 5 → R) (hx : x m = 1) :
    SplitSES R (R × (I4 m → R)) (I15 → R) (J10 m → R) where
  f :=
    { toFun := fun rc => alphaXR x rc.1 + alphaBR x ((ses1 h2 m x hx).sec rc.2)
      map_add' := fun a b => by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
      map_smul' := fun c a => by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add] }
  ret :=
    { toFun := fun w =>
        (w ⟨(m, m), le_rfl⟩, fun i => w (mk15 i.1 m) + x i.1 * w ⟨(m, m), le_rfl⟩)
      map_add' := fun w₁ w₂ => Prod.ext rfl (funext fun i => by change (w₁ (mk15 i.1 m) + w₂ (mk15 i.1 m)) + x i.1 * (w₁ ⟨(m, m), le_rfl⟩ + w₂ ⟨(m, m), le_rfl⟩) = (w₁ (mk15 i.1 m) + x i.1 * w₁ ⟨(m, m), le_rfl⟩) + (w₂ (mk15 i.1 m) + x i.1 * w₂ ⟨(m, m), le_rfl⟩); ring)
      map_smul' := fun c w => Prod.ext rfl (funext fun i => by change c * w (mk15 i.1 m) + x i.1 * (c * w ⟨(m, m), le_rfl⟩) = c * (w (mk15 i.1 m) + x i.1 * w ⟨(m, m), le_rfl⟩); ring) }
  p :=
    { toFun := fun w q =>
        if q.1.1.1 = q.1.1.2 then w q.1 + x q.1.1.1 * x q.1.1.1 * w ⟨(m, m), le_rfl⟩
        else w q.1 + x q.1.1.1 * x q.1.1.2 * w ⟨(m, m), le_rfl⟩ +
          x q.1.1.2 * w (mk15 q.1.1.1 m) + x q.1.1.1 * w (mk15 q.1.1.2 m)
      map_add' := fun w₁ w₂ => funext fun q => by
        simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c w => funext fun q => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  sec :=
    { toFun := fun z q => if hq : q.1.1 ≠ m ∧ q.1.2 ≠ m then z ⟨q, hq⟩ else 0
      map_add' := fun z₁ z₂ => funext fun q => by
        by_cases hq : q.1.1 ≠ m ∧ q.1.2 ≠ m
        · dsimp only [Pi.add_apply]; rw [dif_pos hq, dif_pos hq, dif_pos hq]
        · dsimp only [Pi.add_apply]; rw [dif_neg hq, dif_neg hq, dif_neg hq, add_zero]
      map_smul' := fun c z => funext fun q => by
        by_cases hq : q.1.1 ≠ m ∧ q.1.2 ≠ m
        · dsimp only [Pi.smul_apply]; rw [dif_pos hq, dif_pos hq]; rfl
        · dsimp only [Pi.smul_apply]; rw [dif_neg hq, dif_neg hq, smul_zero] }
  ret_f := fun ⟨r, c⟩ => by
    have hs_ne : ∀ a (ha : a ≠ m), (ses1 h2 m x hx).sec c a = c ⟨a, ha⟩ := fun _ ha => dif_pos ha
    have hs_m : (ses1 h2 m x hx).sec c m = 0 := dif_neg (fun h => h rfl)
    have hmm : (alphaXR x r + alphaBR x ((ses1 h2 m x hx).sec c)) ⟨(m, m), le_rfl⟩ = r := by
      simp [alphaXR, alphaBR, hx]
    have him : ∀ i : I4 m,
        (alphaXR x r + alphaBR x ((ses1 h2 m x hx).sec c)) (mk15 i.1 m) =
        x i.1 * r + c i := fun i => by
      change alphaXR x r (mk15 i.1 m) + alphaBR x ((ses1 h2 m x hx).sec c) (mk15 i.1 m) = _
      rw [alphaXR_mk15, alphaBR_mk15 h2, hx, mul_one, one_mul, hs_ne i.1 i.2, hs_m,
        mul_zero, add_zero]
    refine Prod.ext hmm (funext fun i => ?_)
    change (alphaXR x r + alphaBR x ((ses1 h2 m x hx).sec c)) (mk15 i.1 m) + x i.1 * (alphaXR x r + alphaBR x ((ses1 h2 m x hx).sec c)) ⟨(m, m), le_rfl⟩ = c i
    rw [hmm, him i, add_comm (x i.1 * r), char2_cancel h2]
  p_f := fun ⟨r, c⟩ => funext fun q => by
    have hs_ne : ∀ a (ha : a ≠ m), (ses1 h2 m x hx).sec c a = c ⟨a, ha⟩ := fun _ ha => dif_pos ha
    have hs_m : (ses1 h2 m x hx).sec c m = 0 := dif_neg (fun h => h rfl)
    have hmm : (alphaXR x r + alphaBR x ((ses1 h2 m x hx).sec c)) ⟨(m, m), le_rfl⟩ = r := by
      simp [alphaXR, alphaBR, hx]
    have him : ∀ a (ha : a ≠ m),
        (alphaXR x r + alphaBR x ((ses1 h2 m x hx).sec c)) (mk15 a m) =
        x a * r + c ⟨a, ha⟩ := fun a ha => by
      change alphaXR x r (mk15 a m) + alphaBR x ((ses1 h2 m x hx).sec c) (mk15 a m) = _
      rw [alphaXR_mk15, alphaBR_mk15 h2, hx, mul_one, one_mul, hs_ne a ha, hs_m,
        mul_zero, add_zero]
    let w : I15 → R := alphaXR x r + alphaBR x ((ses1 h2 m x hx).sec c)
    change (if q.1.1.1 = q.1.1.2 then w q.1 + x q.1.1.1 * x q.1.1.1 * w ⟨(m, m), le_rfl⟩ else w q.1 + x q.1.1.1 * x q.1.1.2 * w ⟨(m, m), le_rfl⟩ + x q.1.1.2 * w (mk15 q.1.1.1 m) + x q.1.1.1 * w (mk15 q.1.1.2 m)) = 0
    by_cases heq : q.1.1.1 = q.1.1.2
    · rw [if_pos heq]; dsimp only [w]; rw [hmm]
      change x q.1.1.1 * x q.1.1.2 * r + (if q.1.1.1 = q.1.1.2 then 0 else _) + _ = 0
      rw [if_pos heq, add_zero, heq]; exact h2 _
    · rw [if_neg heq]; dsimp only [w]; rw [hmm, him q.1.1.1 q.2.1, him q.1.1.2 q.2.2]
      change (x q.1.1.1 * x q.1.1.2 * r + (if q.1.1.1 = q.1.1.2 then 0 else _)) + _ + _ + _ = 0
      rw [if_neg heq, hs_ne q.1.1.1 q.2.1, hs_ne q.1.1.2 q.2.2]
      set t1 := x q.1.1.1 * x q.1.1.2 * r
      set t2 := x q.1.1.2 * c ⟨q.1.1.1, q.2.1⟩
      set t3 := x q.1.1.1 * c ⟨q.1.1.2, q.2.2⟩
      have : (t1 + (t2 + t3)) + t1 + x q.1.1.2 * (x q.1.1.1 * r + c ⟨q.1.1.1, q.2.1⟩) +
          x q.1.1.1 * (x q.1.1.2 * r + c ⟨q.1.1.2, q.2.2⟩) =
          ((t1 + t1) + (t1 + t1)) + (t2 + t2) + (t3 + t3) := by simp only [t1, t2, t3]; ring
      rw [this, h2, h2, h2, h2]; simp
  p_sec z := funext fun q => by
    have hnot : ∀ a, ¬ ((mk15 a m).1.1 ≠ m ∧ (mk15 a m).1.2 ≠ m) := fun a => by
      unfold mk15; by_cases ham : a ≤ m <;> simp [ham]
    have hnotm : ¬ ((⟨(m, m), le_rfl⟩ : I15).1.1 ≠ m ∧ (⟨(m, m), le_rfl⟩ : I15).1.2 ≠ m) :=
      fun h => h.1 rfl
    let w : I15 → R := fun v => if hq : v.1.1 ≠ m ∧ v.1.2 ≠ m then z ⟨v, hq⟩ else 0
    change (if q.1.1.1 = q.1.1.2 then w q.1 + x q.1.1.1 * x q.1.1.1 * w ⟨(m, m), le_rfl⟩ else w q.1 + x q.1.1.1 * x q.1.1.2 * w ⟨(m, m), le_rfl⟩ + x q.1.1.2 * w (mk15 q.1.1.1 m) + x q.1.1.1 * w (mk15 q.1.1.2 m)) = z q
    by_cases heq : q.1.1.1 = q.1.1.2
    · rw [if_pos heq]; dsimp only [w]; rw [dif_pos q.2, dif_neg hnotm, mul_zero, add_zero]
    · rw [if_neg heq]; dsimp only [w]; rw [dif_pos q.2, dif_neg hnotm, dif_neg (hnot _), dif_neg (hnot _), mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero]
  decomp w := funext fun q => by
    let r0 : R := w ⟨(m, m), le_rfl⟩
    let c0 : I4 m → R := fun i => w (mk15 i.1 m) + x i.1 * r0
    have hs_ne : ∀ a (ha : a ≠ m), (ses1 h2 m x hx).sec c0 a = w (mk15 a m) + x a * r0 :=
      fun _ ha => dif_pos ha
    have hs_m : (ses1 h2 m x hx).sec c0 m = 0 := dif_neg (fun h => h rfl)
    by_cases h1 : q.1.1 = m
    · have hnq : ¬ (q.1.1 ≠ m ∧ q.1.2 ≠ m) := fun h => h.1 h1
      by_cases h2' : q.1.2 = m
      · have hqm : q = ⟨(m, m), le_rfl⟩ := Subtype.ext (Prod.ext h1 h2')
        subst hqm; simp [alphaXR, alphaBR, hx]
      · have hqm : q = mk15 q.1.2 m := by
          rw [mk15_comm]; conv_lhs => rw [← mk15_eq_self q, h1]
        change (alphaXR x r0 q + alphaBR x ((ses1 h2 m x hx).sec c0) q) +
          (if hq : q.1.1 ≠ m ∧ q.1.2 ≠ m then _ else 0) = w q
        rw [dif_neg hnq, add_zero, hqm, alphaXR_mk15, alphaBR_mk15 h2, hx, mul_one, one_mul,
          hs_ne q.1.2 h2', hs_m, mul_zero, add_zero]
        exact char2_cancel_left h2 _ _
    · by_cases h2' : q.1.2 = m
      · have hnq : ¬ (q.1.1 ≠ m ∧ q.1.2 ≠ m) := fun h => h.2 h2'
        have hqm : q = mk15 q.1.1 m := by conv_lhs => rw [← mk15_eq_self q, h2']
        change (alphaXR x r0 q + alphaBR x ((ses1 h2 m x hx).sec c0) q) +
          (if hq : q.1.1 ≠ m ∧ q.1.2 ≠ m then _ else 0) = w q
        rw [dif_neg hnq, add_zero, hqm, alphaXR_mk15, alphaBR_mk15 h2, hx, mul_one, one_mul,
          hs_ne q.1.1 h1, hs_m, mul_zero, add_zero]
        exact char2_cancel_left h2 _ _
      · have hq : q.1.1 ≠ m ∧ q.1.2 ≠ m := ⟨h1, h2'⟩
        change (alphaXR x r0 q + alphaBR x ((ses1 h2 m x hx).sec c0) q) +
          (if hq' : q.1.1 ≠ m ∧ q.1.2 ≠ m then _ else 0) = w q
        rw [dif_pos hq]
        by_cases heq : q.1.1 = q.1.2
        · change (x q.1.1 * x q.1.2 * r0 + (if q.1.1 = q.1.2 then 0 else _)) +
            (if q.1.1 = q.1.2 then _ else _) = w q
          rw [if_pos heq, if_pos heq, add_zero, heq]
          exact char2_cancel_left h2 _ _
        · change (x q.1.1 * x q.1.2 * r0 + (if q.1.1 = q.1.2 then 0 else _)) +
            (if q.1.1 = q.1.2 then _ else _) = w q
          rw [if_neg heq, if_neg heq, hs_ne q.1.1 h1, hs_ne q.1.2 h2']
          set t1 := x q.1.1 * x q.1.2 * r0
          set t2 := x q.1.2 * w (mk15 q.1.1 m)
          set t3 := x q.1.1 * w (mk15 q.1.2 m)
          have : (t1 + (x q.1.2 * (w (mk15 q.1.1 m) + x q.1.1 * r0) +
              x q.1.1 * (w (mk15 q.1.2 m) + x q.1.2 * r0))) + (w q + t1 + t2 + t3) =
              w q + ((t1 + t1) + (t1 + t1) + (t2 + t2) + (t3 + t3)) := by
            simp only [t1, t2, t3]; ring
          rw [this, h2, h2, h2, h2]; simp

def f4R {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (m : Fin 5) (x : Fin 5 → R) (hx : x m = 1) :
    (J10 m → R) →ₗ[R] (I10 → I4 m → R) where
  toFun z u := (ses1 h2 m x hx).p (betaRawR x ((ses3 h2 m x hx).sec z) u)
  map_add' z₁ z₂ := funext fun u => by
    change (ses1 h2 m x hx).p (betaRawR x ((ses3 h2 m x hx).sec (z₁ + z₂)) u) = _
    simp only [map_add, Pi.add_apply]
  map_smul' c z := funext fun u => by
    change (ses1 h2 m x hx).p (betaRawR x ((ses3 h2 m x hx).sec (c • z)) u) = _
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply]

lemma p1_betaRawR_eq_f4R_p3 {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (m : Fin 5) (x : Fin 5 → R) (hx : x m = 1) (w : I15 → R) (u : I10) :
    (ses1 h2 m x hx).p (betaRawR x w u) = f4R h2 m x hx ((ses3 h2 m x hx).p w) u := by
  have hd := (ses3 h2 m x hx).decomp w
  conv_lhs => rw [← hd]
  have hba : betaRawR x ((ses3 h2 m x hx).f ((ses3 h2 m x hx).ret w)) u =
      d4R x (d3R x ((ses1 h2 m x hx).sec ((ses3 h2 m x hx).ret w).2) u) := by
    change (betaRawR x (alphaXR x _ + alphaBR x _)) u = _
    rw [map_add, betaRawR_comp_alphaXR h2, Pi.add_apply, Pi.zero_apply, zero_add,
      betaRawR_comp_alphaBR h2]
  rw [map_add, Pi.add_apply, map_add, hba]
  change (ses1 h2 m x hx).p ((ses1 h2 m x hx).f _) + _ = _
  rw [(ses1 h2 m x hx).p_f, zero_add]; rfl

lemma f4R_mk10 {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (m : Fin 5) (x : Fin 5 → R) (hx : x m = 1) (z : J10 m → R) (i j : I4 m) :
    f4R h2 m x hx z (mk10 j.2) i = z (mkJ10 i j) := by
  have hm0 : ∀ a : Fin 5, (ses3 h2 m x hx).sec z (mk15 m a) = 0 := fun a =>
    dif_neg (by unfold mk15; by_cases hma : m ≤ a <;> simp [hma])
  have hbm : betaRawR x ((ses3 h2 m x hx).sec z) (mk10 j.2) m = 0 := by
    change ∑ a : Fin 5, (ses3 h2 m x hx).sec z (mk15 m a) * d3e x a (mk10 j.2) = 0
    simp [hm0]
  have hdef : ∀ v : I5 → R, (ses1 h2 m x hx).p v i = v i.1 + x i.1 * v m := fun _ => rfl
  change (ses1 h2 m x hx).p _ i = _
  rw [hdef]
  rw [hbm, mul_zero, add_zero]
  change ∑ a : Fin 5, (ses3 h2 m x hx).sec z (mk15 i.1 a) * d3e x a (mk10 j.2) = _
  have h : ∀ a : Fin 5, (ses3 h2 m x hx).sec z (mk15 i.1 a) * d3e x a (mk10 j.2) =
      if a = j.1 then z (mkJ10 i j) else 0 := fun a => by
    rw [d3e_mk10 x hx]
    by_cases haj : a = j.1
    · subst haj; simp only [if_true, j.2, if_false, add_zero, mul_one]
      exact dif_pos (mkJ10 i j).2
    · by_cases ham : a = m
      · have h0 : (ses3 h2 m x hx).sec z (mk15 i.1 a) = 0 := by rw [ham, mk15_comm i.1 m, hm0]
        rw [h0, zero_mul, if_neg haj]
      · simp [haj, ham]
  simp_rw [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

def ret4R {R : Type} [CommRing R] (m : Fin 5) : (I10 → I4 m → R) →ₗ[R] (J10 m → R) where
  toFun g q := g (mk10 q.2.2) ⟨q.1.1.1, q.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma ret4R_f4R {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (m : Fin 5) (x : Fin 5 → R) (hx : x m = 1) (z : J10 m → R) :
    ret4R m (f4R h2 m x hx z) = z :=
  funext fun q => by
    change f4R h2 m x hx z (mk10 (⟨q.1.1.2, q.2.2⟩ : I4 m).2) ⟨q.1.1.1, q.2.1⟩ = z q
    rw [f4R_mk10]
    exact congrArg z (Subtype.ext (mk15_eq_self q.1))

def ses4 {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (m : Fin 5) (x : Fin 5 → R) (hx : x m = 1) :
    SplitSES R (J10 m → R) (I10 → I4 m → R) (J30 m → R) where
  f := f4R h2 m x hx
  ret := ret4R m
  p :=
    { toFun := fun g k =>
        match k with
        | Sum.inl p => g (mk10 p.1.2.2) p.1.1 + g (mk10 p.1.1.2) p.1.2
        | Sum.inr ui => g ui.1.1 ui.2 + f4R h2 m x hx (ret4R m g) ui.1.1 ui.2
      map_add' := fun g₁ g₂ => funext fun k => by
        cases k with
        | inl p => simp only [Pi.add_apply]; ring
        | inr ui =>
          change (g₁ ui.1.1 ui.2 + g₂ ui.1.1 ui.2) +
            f4R h2 m x hx (ret4R m (g₁ + g₂)) ui.1.1 ui.2 = _
          simp only [map_add, Pi.add_apply]; ring
      map_smul' := fun c g => funext fun k => by
        cases k with
        | inl p => simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
        | inr ui =>
          change c * g ui.1.1 ui.2 + f4R h2 m x hx (ret4R m (c • g)) ui.1.1 ui.2 = _
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  sec :=
    { toFun := fun y u i =>
        if h1 : u.1.1 = m then
          let j : I4 m := ⟨u.1.2, fun h => ne_of_lt u.2 (h1.trans h.symm)⟩
          if hji : j.1 < i.1 then y (Sum.inl ⟨(i, j), hji⟩) else 0
        else if h2' : u.1.2 = m then
          let j : I4 m := ⟨u.1.1, h1⟩
          if hji : j.1 < i.1 then y (Sum.inl ⟨(i, j), hji⟩) else 0
        else
          y (Sum.inr (⟨u, h1, h2'⟩, i))
      map_add' := fun y₁ y₂ => funext fun u => funext fun i => by
        dsimp only
        by_cases h1 : u.1.1 = m
        · dsimp only [Pi.add_apply]; rw [dif_pos h1, dif_pos h1, dif_pos h1]
          by_cases hji : u.1.2 < i.1
          · rw [dif_pos hji, dif_pos hji, dif_pos hji]
          · rw [dif_neg hji, dif_neg hji, dif_neg hji, add_zero]
        · dsimp only [Pi.add_apply]; rw [dif_neg h1, dif_neg h1, dif_neg h1]
          by_cases h2' : u.1.2 = m
          · rw [dif_pos h2', dif_pos h2', dif_pos h2']
            by_cases hji : u.1.1 < i.1
            · rw [dif_pos hji, dif_pos hji, dif_pos hji]
            · rw [dif_neg hji, dif_neg hji, dif_neg hji, add_zero]
          · rw [dif_neg h2', dif_neg h2', dif_neg h2']
      map_smul' := fun c y => funext fun u => funext fun i => by
        dsimp only
        by_cases h1 : u.1.1 = m
        · dsimp only [Pi.smul_apply]; rw [dif_pos h1, dif_pos h1]
          by_cases hji : u.1.2 < i.1
          · rw [dif_pos hji, dif_pos hji]; rfl
          · rw [dif_neg hji, dif_neg hji, smul_zero]
        · dsimp only [Pi.smul_apply]; rw [dif_neg h1, dif_neg h1]
          by_cases h2' : u.1.2 = m
          · rw [dif_pos h2', dif_pos h2']
            by_cases hji : u.1.1 < i.1
            · rw [dif_pos hji, dif_pos hji]; rfl
            · rw [dif_neg hji, dif_neg hji, smul_zero]
          · rw [dif_neg h2', dif_neg h2']; rfl }
  ret_f := ret4R_f4R h2 m x hx
  p_f z := funext fun k => by
    cases k with
    | inl p =>
      change f4R h2 m x hx z _ _ + f4R h2 m x hx z _ _ = 0
      rw [f4R_mk10, f4R_mk10, mkJ10_comm]; exact h2 _
    | inr ui =>
      change f4R h2 m x hx z _ _ + f4R h2 m x hx (ret4R m (f4R h2 m x hx z)) _ _ = 0
      rw [ret4R_f4R]; exact h2 _
  p_sec y := funext fun k => by
    have hsec_mk10 : ∀ (j i : I4 m),
        (if h1 : (mk10 j.2).1.1 = m then
          if hji : (mk10 j.2).1.2 < i.1 then
            y (Sum.inl ⟨(i, ⟨(mk10 j.2).1.2, fun h => ne_of_lt (mk10 j.2).2 (h1.trans h.symm)⟩), hji⟩)
          else 0
        else if h2' : (mk10 j.2).1.2 = m then
          if hji : (mk10 j.2).1.1 < i.1 then y (Sum.inl ⟨(i, ⟨(mk10 j.2).1.1, h1⟩), hji⟩) else 0
        else y (Sum.inr (⟨mk10 j.2, h1, h2'⟩, i))) =
        (if hji : j.1 < i.1 then y (Sum.inl ⟨(i, j), hji⟩) else 0) := fun j i => by
      unfold mk10
      by_cases hj : j.1 < m
      · simp [hj, j.2]
      · simp [hj]
    have hret0 : ∀ q : J10 m,
        (if hji : q.1.1.2 < q.1.1.1 then
          y (Sum.inl ⟨(⟨q.1.1.1, q.2.1⟩, ⟨q.1.1.2, q.2.2⟩), hji⟩) else 0) = 0 :=
      fun q => dif_neg (not_lt_of_ge q.1.2)
    cases k with
    | inl p =>
      exact (congrArg₂ (· + ·) (hsec_mk10 p.1.2 p.1.1) (hsec_mk10 p.1.1 p.1.2)).trans (by rw [
        dif_pos p.2, dif_neg (lt_asymm p.2), add_zero])
    | inr ui =>
      change (if h1 : ui.1.1.1.1 = m then _ else if h2' : ui.1.1.1.2 = m then _ else _) + f4R h2 m x hx _ ui.1.1 ui.2 = y (Sum.inr ui)
      rw [dif_neg ui.1.2.1, dif_neg ui.1.2.2]
      have hr : (fun q : J10 m =>
          if h1 : (mk10 q.2.2).1.1 = m then
            if hji : (mk10 q.2.2).1.2 < q.1.1.1 then
              y (Sum.inl ⟨(⟨q.1.1.1, q.2.1⟩, ⟨(mk10 q.2.2).1.2,
                fun h => ne_of_lt (mk10 q.2.2).2 (h1.trans h.symm)⟩), hji⟩)
            else 0
          else if h2' : (mk10 q.2.2).1.2 = m then
            if hji : (mk10 q.2.2).1.1 < q.1.1.1 then
              y (Sum.inl ⟨(⟨q.1.1.1, q.2.1⟩, ⟨(mk10 q.2.2).1.1, h1⟩), hji⟩)
            else 0
          else y (Sum.inr (⟨mk10 q.2.2, h1, h2'⟩, ⟨q.1.1.1, q.2.1⟩))) = 0 :=
        funext fun q => (hsec_mk10 ⟨q.1.1.2, q.2.2⟩ ⟨q.1.1.1, q.2.1⟩).trans (hret0 q)
      have hr' : ret4R m (fun u i => if h1 : u.1.1 = m then let j : I4 m := ⟨u.1.2, fun h => ne_of_lt u.2 (h1.trans h.symm)⟩; if hji : j.1 < i.1 then y (Sum.inl ⟨(i, j), hji⟩) else 0 else if h2' : u.1.2 = m then let j : I4 m := ⟨u.1.1, h1⟩; if hji : j.1 < i.1 then y (Sum.inl ⟨(i, j), hji⟩) else 0 else y (Sum.inr (⟨u, h1, h2'⟩, i))) = 0 := hr
      exact (congrArg (y (Sum.inr ui) + ·) ((congrArg (fun t => f4R h2 m x hx t ui.1.1 ui.2) hr').trans (by rw [map_zero]; rfl))).trans (add_zero _)
  decomp g := funext fun u => funext fun i => by
    have hcase_mk10 : ∀ (j : I4 m),
        f4R h2 m x hx (ret4R m g) (mk10 j.2) i +
          (if hji : j.1 < i.1 then g (mk10 j.2) i + g (mk10 i.2) j else 0) =
        g (mk10 j.2) i := fun j => by
      rw [f4R_mk10]
      by_cases hji : j.1 < i.1
      · rw [dif_pos hji]
        have hmj : mkJ10 i j = ⟨⟨(j.1, i.1), le_of_lt hji⟩, j.2, i.2⟩ := by
          apply Subtype.ext; dsimp [mkJ10, mk15]; rw [dif_neg (not_le_of_gt hji)]
        rw [hmj]; change g (mk10 i.2) j + (g (mk10 j.2) i + g (mk10 i.2) j) = _
        exact char2_cancel_left h2 _ _
      · rw [dif_neg hji, add_zero]
        have hij : i.1 ≤ j.1 := le_of_not_gt hji
        have hmj : mkJ10 i j = ⟨⟨(i.1, j.1), hij⟩, i.2, j.2⟩ := by
          apply Subtype.ext; dsimp [mkJ10, mk15]; rw [dif_pos hij]
        rw [hmj]; rfl
    change f4R h2 m x hx (ret4R m g) u i + (if h1 : u.1.1 = m then _ else if h2' : u.1.2 = m then _ else _) = g u i
    by_cases h1 : u.1.1 = m
    · let j : I4 m := ⟨u.1.2, fun h => ne_of_lt u.2 (h1.trans h.symm)⟩
      have hu : u = mk10 j.2 := Subtype.ext (by
        have hlt : m < u.1.2 := h1 ▸ u.2
        unfold mk10; rw [dif_neg (not_lt_of_gt hlt)]; exact Prod.ext h1 rfl)
      rw [dif_pos h1]
      change f4R h2 m x hx (ret4R m g) u i +
        (if hji : j.1 < i.1 then g (mk10 j.2) i + g (mk10 i.2) j else 0) = g u i
      rw [hu]; exact hcase_mk10 j
    · by_cases h2' : u.1.2 = m
      · let j : I4 m := ⟨u.1.1, h1⟩
        have hu : u = mk10 j.2 := Subtype.ext (by
          have hlt : u.1.1 < m := h2' ▸ u.2
          unfold mk10; rw [dif_pos hlt]; exact Prod.ext rfl h2')
        rw [dif_neg h1, dif_pos h2']
        change f4R h2 m x hx (ret4R m g) u i +
          (if hji : j.1 < i.1 then g (mk10 j.2) i + g (mk10 i.2) j else 0) = g u i
        rw [hu]; exact hcase_mk10 j
      · rw [dif_neg h1, dif_neg h2']
        exact char2_cancel_left h2 _ _

lemma sec4_mk10 {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (m : Fin 5) (x : Fin 5 → R) (hx : x m = 1) (y : J30 m → R) (j i : I4 m) :
    (ses4 h2 m x hx).sec y (mk10 j.2) i =
      if hji : j.1 < i.1 then y (Sum.inl ⟨(i, j), hji⟩) else 0 := by
  dsimp [ses4]; unfold mk10
  by_cases hj : j.1 < m <;> simp [hj, j.2]

def gammaBarR {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (m : Fin 5) (x : Fin 5 → R) (hx : x m = 1) :
    (I10 → I4 m → R) →ₗ[R] (I45 → R) where
  toFun g := gammaRawR x (fun u => (ses1 h2 m x hx).sec (g u))
  map_add' g₁ g₂ := by
    have h : (fun u => (ses1 h2 m x hx).sec ((g₁ + g₂) u)) =
        (fun u => (ses1 h2 m x hx).sec (g₁ u)) + (fun u => (ses1 h2 m x hx).sec (g₂ u)) :=
      funext fun u => map_add _ _ _
    exact (congrArg (gammaRawR x) h).trans (map_add _ _ _)
  map_smul' c g := by
    have h : (fun u => (ses1 h2 m x hx).sec ((c • g) u)) =
        c • (fun u => (ses1 h2 m x hx).sec (g u)) :=
      funext fun u => (ses1 h2 m x hx).sec.map_smul c (g u)
    exact (congrArg (gammaRawR x) h).trans (map_smul _ _ _)

lemma gammaRawR_eq_gammaBarR_p1 {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (m : Fin 5) (x : Fin 5 → R) (hx : x m = 1) (g : I10 → I5 → R) :
    gammaRawR x g = gammaBarR h2 m x hx (fun u => (ses1 h2 m x hx).p (g u)) :=
  funext fun q => by
    change d3R x (g q.1.2) q.1.1 + d3R x (g q.1.1) q.1.2 = _
    rw [d3R_eq_f2_p1 h2 m x hx (g q.1.2), d3R_eq_f2_p1 h2 m x hx (g q.1.1)]
    rfl

lemma gammaBarR_mk45 {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (m : Fin 5) (x : Fin 5 → R) (hx : x m = 1) (g : I10 → I4 m → R)
    {u v : I10} (h : u ≠ v) :
    gammaBarR h2 m x hx g (mk45 h) =
      d3R x ((ses1 h2 m x hx).sec (g v)) u + d3R x ((ses1 h2 m x hx).sec (g u)) v := by
  change d3R x ((ses1 h2 m x hx).sec (g (mk45 h).1.2)) (mk45 h).1.1 +
    d3R x ((ses1 h2 m x hx).sec (g (mk45 h).1.1)) (mk45 h).1.2 = _
  unfold mk45
  by_cases huv : lt10 u v
  · rw [dif_pos huv]
  · rw [dif_neg huv, add_comm]

lemma gammaBarR_comp_f4R {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (m : Fin 5) (x : Fin 5 → R) (hx : x m = 1) (z : J10 m → R) :
    gammaBarR h2 m x hx (f4R h2 m x hx z) = 0 := by
  exact (gammaRawR_eq_gammaBarR_p1 h2 m x hx (betaRawR x ((ses3 h2 m x hx).sec z))).symm.trans
    (gammaRawR_comp_betaRawR h2 x _)

def f5R {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (m : Fin 5) (x : Fin 5 → R) (hx : x m = 1) :
    (J30 m → R) →ₗ[R] (I45 → R) :=
  (gammaBarR h2 m x hx).comp (ses4 h2 m x hx).sec

def ret5R {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (m : Fin 5) (x : Fin 5 → R) (hx : x m = 1) :
    (I45 → R) →ₗ[R] (J30 m → R) where
  toFun w k :=
    match k with
    | Sum.inl p =>
      w (mk45 (mk10_ne_I4 p.1.2 p.1.1 (fun h => ne_of_lt p.2 (congrArg Subtype.val h))))
    | Sum.inr ui =>
      w (mk45 (mk10_ne_I6 ui.2 ui.1)) +
        d3R x ((ses1 h2 m x hx).sec (fun a : I4 m =>
          if hia : ui.2.1 < a.1 then
            w (mk45 (mk10_ne_I4 ui.2 a (fun h => ne_of_lt hia (congrArg Subtype.val h))))
          else 0)) ui.1.1
  map_add' w₁ w₂ := funext fun k => by
    cases k with
    | inl p => rfl
    | inr ui =>
      have h : (fun a : I4 m => if hia : ui.2.1 < a.1 then
            (w₁ + w₂) (mk45 (mk10_ne_I4 ui.2 a (fun h => ne_of_lt hia (congrArg Subtype.val h))))
          else 0) =
          (fun a : I4 m => if hia : ui.2.1 < a.1 then
            w₁ (mk45 (mk10_ne_I4 ui.2 a (fun h => ne_of_lt hia (congrArg Subtype.val h))))
          else 0) +
          (fun a : I4 m => if hia : ui.2.1 < a.1 then
            w₂ (mk45 (mk10_ne_I4 ui.2 a (fun h => ne_of_lt hia (congrArg Subtype.val h))))
          else 0) := funext fun a => by
        by_cases hia : ui.2.1 < a.1
        · rw [Pi.add_apply, dif_pos hia, dif_pos hia, dif_pos hia]; rfl
        · rw [Pi.add_apply, dif_neg hia, dif_neg hia, dif_neg hia, add_zero]
      dsimp only; rw [h, map_add, map_add]; simp only [Pi.add_apply]; ring
  map_smul' c w := funext fun k => by
    cases k with
    | inl p => rfl
    | inr ui =>
      have h : (fun a : I4 m => if hia : ui.2.1 < a.1 then
            (c • w) (mk45 (mk10_ne_I4 ui.2 a (fun h => ne_of_lt hia (congrArg Subtype.val h))))
          else 0) =
          c • (fun a : I4 m => if hia : ui.2.1 < a.1 then
            w (mk45 (mk10_ne_I4 ui.2 a (fun h => ne_of_lt hia (congrArg Subtype.val h))))
          else 0) := funext fun a => by
        by_cases hia : ui.2.1 < a.1
        · rw [Pi.smul_apply, dif_pos hia, dif_pos hia]; rfl
        · rw [Pi.smul_apply, dif_neg hia, dif_neg hia, smul_zero]
      dsimp only; rw [h, map_smul, map_smul]
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma f5R_pair_I4 {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (m : Fin 5) (x : Fin 5 → R) (hx : x m = 1) (y : J30 m → R)
    (j i : I4 m) (hji : j.1 < i.1) :
    f5R h2 m x hx y (mk45 (mk10_ne_I4 j i (fun h => ne_of_lt hji (congrArg Subtype.val h)))) =
      y (Sum.inl ⟨(i, j), hji⟩) := by
  dsimp [f5R]; rw [gammaBarR_mk45, d3R_sec1_mk10, d3R_sec1_mk10,
    sec4_mk10, sec4_mk10, dif_neg (lt_asymm hji), dif_pos hji, zero_add]

lemma f5R_pair_I6 {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (m : Fin 5) (x : Fin 5 → R) (hx : x m = 1) (y : J30 m → R)
    (i : I4 m) (u : I6 m) :
    f5R h2 m x hx y (mk45 (mk10_ne_I6 i u)) =
      y (Sum.inr (u, i)) +
        d3R x ((ses1 h2 m x hx).sec (fun a : I4 m =>
          if hia : i.1 < a.1 then y (Sum.inl ⟨(a, i), hia⟩) else 0)) u.1 := by
  dsimp [f5R]; rw [gammaBarR_mk45, d3R_sec1_mk10]
  have h1 : (ses4 h2 m x hx).sec y u.1 i = y (Sum.inr (u, i)) := by
    dsimp [ses4]; rw [dif_neg u.2.1, dif_neg u.2.2]
  have h2' : (ses4 h2 m x hx).sec y (mk10 i.2) =
      (fun a : I4 m => if hia : i.1 < a.1 then y (Sum.inl ⟨(a, i), hia⟩) else 0) :=
    funext fun a => sec4_mk10 h2 m x hx y i a
  rw [h1, h2']

lemma ret5R_f5R {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (m : Fin 5) (x : Fin 5 → R) (hx : x m = 1) (y : J30 m → R) :
    ret5R h2 m x hx (f5R h2 m x hx y) = y :=
  funext fun k => by
    cases k with
    | inl p => exact f5R_pair_I4 h2 m x hx y p.1.2 p.1.1 p.2
    | inr ui =>
      dsimp [ret5R]
      rw [f5R_pair_I6]
      have h : (fun a : I4 m => if hia : ui.2.1 < a.1 then
            f5R h2 m x hx y (mk45 (mk10_ne_I4 ui.2 a
              (fun h => ne_of_lt hia (congrArg Subtype.val h))))
          else 0) =
          (fun a : I4 m => if hia : ui.2.1 < a.1 then y (Sum.inl ⟨(a, ui.2), hia⟩) else 0) :=
        funext fun a => by
          by_cases hia : ui.2.1 < a.1
          · rw [dif_pos hia, dif_pos hia, f5R_pair_I4]
          · rw [dif_neg hia, dif_neg hia]
      rw [h]; exact char2_cancel h2 _ _

def ses5 {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (m : Fin 5) (x : Fin 5 → R) (hx : x m = 1) :
    SplitSES R (J30 m → R) (I45 → R) (J15 m → R) where
  f := f5R h2 m x hx
  ret := ret5R h2 m x hx
  p :=
    { toFun := fun w q =>
        w ⟨(q.1.1.1, q.1.2.1), q.2⟩ + f5R h2 m x hx (ret5R h2 m x hx w) ⟨(q.1.1.1, q.1.2.1), q.2⟩
      map_add' := fun w₁ w₂ => funext fun q => by
        change (w₁ _ + w₂ _) + f5R h2 m x hx (ret5R h2 m x hx (w₁ + w₂)) _ = _
        simp only [map_add, Pi.add_apply]; ring
      map_smul' := fun c w => funext fun q => by
        change c * w _ + f5R h2 m x hx (ret5R h2 m x hx (c • w)) _ = _
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  sec :=
    { toFun := fun z q =>
        if h : (q.1.1.1.1 ≠ m ∧ q.1.1.1.2 ≠ m) ∧ (q.1.2.1.1 ≠ m ∧ q.1.2.1.2 ≠ m) then
          z ⟨(⟨q.1.1, h.1⟩, ⟨q.1.2, h.2⟩), q.2⟩
        else 0
      map_add' := fun z₁ z₂ => funext fun q => by
        by_cases h : (q.1.1.1.1 ≠ m ∧ q.1.1.1.2 ≠ m) ∧ (q.1.2.1.1 ≠ m ∧ q.1.2.1.2 ≠ m)
        · dsimp only [Pi.add_apply]; rw [dif_pos h, dif_pos h, dif_pos h]
        · dsimp only [Pi.add_apply]; rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
      map_smul' := fun c z => funext fun q => by
        by_cases h : (q.1.1.1.1 ≠ m ∧ q.1.1.1.2 ≠ m) ∧ (q.1.2.1.1 ≠ m ∧ q.1.2.1.2 ≠ m)
        · dsimp only [Pi.smul_apply]; rw [dif_pos h, dif_pos h]; rfl
        · dsimp only [Pi.smul_apply]; rw [dif_neg h, dif_neg h, smul_zero] }
  ret_f := ret5R_f5R h2 m x hx
  p_f y := funext fun q => by
    change f5R h2 m x hx y _ + f5R h2 m x hx (ret5R h2 m x hx (f5R h2 m x hx y)) _ = 0
    rw [ret5R_f5R]; exact h2 _
  p_sec z := funext fun q => by
    have hnot : ∀ {u v : I10} (h : u ≠ v),
        ¬ (u.1.1 ≠ m ∧ u.1.2 ≠ m) →
        ¬ (((mk45 h).1.1.1.1 ≠ m ∧ (mk45 h).1.1.1.2 ≠ m) ∧
           ((mk45 h).1.2.1.1 ≠ m ∧ (mk45 h).1.2.1.2 ≠ m)) := fun {u v} h hnu hh => by
      unfold mk45 at hh
      by_cases huv : lt10 u v
      · rw [dif_pos huv] at hh; exact hnu hh.1
      · rw [dif_neg huv] at hh; exact hnu hh.2
    have hret0 : ret5R h2 m x hx (fun q' : I45 =>
        if h : (q'.1.1.1.1 ≠ m ∧ q'.1.1.1.2 ≠ m) ∧ (q'.1.2.1.1 ≠ m ∧ q'.1.2.1.2 ≠ m) then
          z ⟨(⟨q'.1.1, h.1⟩, ⟨q'.1.2, h.2⟩), q'.2⟩
        else 0) = 0 := funext fun k => by
      cases k with
      | inl p =>
        dsimp [ret5R]; exact dif_neg (hnot _ (mk10_not_I6 p.1.2.2))
      | inr ui =>
        dsimp [ret5R]
        rw [dif_neg (hnot _ (mk10_not_I6 ui.2.2)), zero_add]
        let zfn : I45 → R := fun q' =>
          if h : (q'.1.1.1.1 ≠ m ∧ q'.1.1.1.2 ≠ m) ∧ (q'.1.2.1.1 ≠ m ∧ q'.1.2.1.2 ≠ m) then
            z ⟨(⟨q'.1.1, h.1⟩, ⟨q'.1.2, h.2⟩), q'.2⟩ else 0
        have hz : (fun a : I4 m => if hia : ui.2.1 < a.1 then
            zfn (mk45 (mk10_ne_I4 ui.2 a (fun h => ne_of_lt hia (congrArg Subtype.val h)))) else 0) =
            fun _ : I4 m => (0 : R) := funext fun a => by
          by_cases hia : ui.2.1 < a.1
          · rw [dif_pos hia]; exact dif_neg (hnot _ (mk10_not_I6 ui.2.2))
          · exact dif_neg hia
        change d3R x ((ses1 h2 m x hx).sec _) ui.1.1 = 0
        rw [hz]; change d3R x ((ses1 h2 m x hx).sec 0) ui.1.1 = 0
        rw [map_zero, map_zero]; rfl
    have hr0 : ret5R h2 m x hx ((fun q' : I45 => if h : (q'.1.1.1.1 ≠ m ∧ q'.1.1.1.2 ≠ m) ∧ (q'.1.2.1.1 ≠ m ∧ q'.1.2.1.2 ≠ m) then z ⟨(⟨q'.1.1, h.1⟩, ⟨q'.1.2, h.2⟩), q'.2⟩ else 0)) = 0 := hret0
    exact (congrArg₂ (· + ·) (dif_pos ⟨q.1.1.2, q.1.2.2⟩) ((congrArg (fun t => f5R h2 m x hx t _) hr0).trans (by rw [map_zero]; rfl))).trans (add_zero _)
  decomp w := funext fun q => by
    have hI10_cases : ∀ u : I10, (∃ i : I4 m, u = mk10 i.2) ∨ (u.1.1 ≠ m ∧ u.1.2 ≠ m) := fun u => by
      by_cases h1 : u.1.1 = m
      · refine Or.inl ⟨⟨u.1.2, fun h => ne_of_lt u.2 (h1.trans h.symm)⟩, Subtype.ext (by
          have hlt : m < u.1.2 := h1 ▸ u.2
          unfold mk10; rw [dif_neg (not_lt_of_gt hlt)]; exact Prod.ext h1 rfl)⟩
      · by_cases h2' : u.1.2 = m
        · refine Or.inl ⟨⟨u.1.1, h1⟩, Subtype.ext (by
            have hlt : u.1.1 < m := h2' ▸ u.2
            unfold mk10; rw [dif_pos hlt]; exact Prod.ext rfl h2')⟩
        · exact Or.inr ⟨h1, h2'⟩
    have mk45_congr : ∀ {u₁ v₁ u₂ v₂ : I10} (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂),
        u₁ = u₂ → v₁ = v₂ → mk45 h₁ = mk45 h₂ := by
      rintro u₁ v₁ _ _ h₁ h₂ rfl rfl; rfl
    have hne : q.1.1 ≠ q.1.2 := fun h => lt10_irrefl q.1.1 (h ▸ q.2)
    have hpair_I4 : ∀ (i j : I4 m) (hij : i ≠ j),
        f5R h2 m x hx (ret5R h2 m x hx w) (mk45 (mk10_ne_I4 i j hij)) =
          w (mk45 (mk10_ne_I4 i j hij)) := fun i j hij => by
      rcases lt_trichotomy i.1 j.1 with h | h | h
      · exact f5R_pair_I4 h2 m x hx (ret5R h2 m x hx w) i j h
      · exact absurd (Subtype.ext h) hij
      · rw [mk45_comm (mk10_ne_I4 i j hij)]
        exact f5R_pair_I4 h2 m x hx (ret5R h2 m x hx w) j i h
    have hpair_I6 : ∀ (i : I4 m) (u : I6 m),
        f5R h2 m x hx (ret5R h2 m x hx w) (mk45 (mk10_ne_I6 i u)) =
          w (mk45 (mk10_ne_I6 i u)) := fun i u => by
      rw [f5R_pair_I6]; dsimp [ret5R]; exact char2_cancel h2 _ _
    rcases hI10_cases q.1.1 with ⟨i, hi⟩ | h1
    · have hnh : ¬ ((q.1.1.1.1 ≠ m ∧ q.1.1.1.2 ≠ m) ∧ (q.1.2.1.1 ≠ m ∧ q.1.2.1.2 ≠ m)) :=
        fun h => mk10_not_I6 i.2 (hi ▸ h.1)
      change f5R h2 m x hx (ret5R h2 m x hx w) q + (if h : _ then _ else 0) = w q
      rw [dif_neg hnh, add_zero]
      rcases hI10_cases q.1.2 with ⟨j, hj⟩ | h2'
      · have hij : i ≠ j := fun h =>
          hne (hi.trans ((congrArg (fun k : I4 m => mk10 k.2) h).trans hj.symm))
        rw [(mk45_eq_self q).symm.trans (mk45_congr hne (mk10_ne_I4 i j hij) hi hj)]
        exact hpair_I4 i j hij
      · rw [(mk45_eq_self q).symm.trans (mk45_congr hne (mk10_ne_I6 i ⟨q.1.2, h2'⟩) hi rfl)]
        exact hpair_I6 i ⟨q.1.2, h2'⟩
    · rcases hI10_cases q.1.2 with ⟨j, hj⟩ | h2'
      · have hnh : ¬ ((q.1.1.1.1 ≠ m ∧ q.1.1.1.2 ≠ m) ∧ (q.1.2.1.1 ≠ m ∧ q.1.2.1.2 ≠ m)) :=
          fun h => mk10_not_I6 j.2 (hj ▸ h.2)
        change f5R h2 m x hx (ret5R h2 m x hx w) q + (if h : _ then _ else 0) = w q
        rw [dif_neg hnh, add_zero]
        rw [(mk45_eq_self q).symm.trans ((mk45_comm hne).trans
          (mk45_congr hne.symm (mk10_ne_I6 j ⟨q.1.1, h1⟩) hj rfl))]
        exact hpair_I6 j ⟨q.1.1, h1⟩
      · change f5R h2 m x hx (ret5R h2 m x hx w) q + (if h : _ then _ else 0) = w q
        rw [dif_pos ⟨h1, h2'⟩]; exact char2_cancel_left h2 _ _

lemma p5_comp_gammaRawR {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (m : Fin 5) (x : Fin 5 → R) (hx : x m = 1) (g : I10 → I5 → R) :
    (ses5 h2 m x hx).p (gammaRawR x g) = 0 := by
  rw [gammaRawR_eq_gammaBarR_p1 h2 m x hx g]
  set g' : I10 → I4 m → R := fun u => (ses1 h2 m x hx).p (g u)
  rw [← (ses4 h2 m x hx).decomp g', map_add, map_add]
  change (ses5 h2 m x hx).p (gammaBarR h2 m x hx (f4R h2 m x hx _)) +
    (ses5 h2 m x hx).p ((ses5 h2 m x hx).f _) = 0
  rw [gammaBarR_comp_f4R, map_zero, (ses5 h2 m x hx).p_f, add_zero]

/-! ### Exterior square isomorphism `⋀[R]^2 (I6 m → R) ≃ₗ[R] (J15 m → R)` in char 2 -/

def alt10R (R : Type) [CommRing R] (h2 : ∀ r : R, r + r = 0) :
    (I10 → R) [⋀^Fin 2]→ₗ[R] (I45 → R) where
  toFun v q := v 0 q.1.1 * v 1 q.1.2 + v 0 q.1.2 * v 1 q.1.1
  map_update_add' v i a b := funext fun q => by
    have h01 : (0 : Fin 2) ≠ 1 := by omega
    fin_cases i
    · change Function.update v 0 (a + b) 0 q.1.1 * Function.update v 0 (a + b) 1 q.1.2 +
          Function.update v 0 (a + b) 0 q.1.2 * Function.update v 0 (a + b) 1 q.1.1 =
        (Function.update v 0 a 0 q.1.1 * Function.update v 0 a 1 q.1.2 +
          Function.update v 0 a 0 q.1.2 * Function.update v 0 a 1 q.1.1) +
        (Function.update v 0 b 0 q.1.1 * Function.update v 0 b 1 q.1.2 +
          Function.update v 0 b 0 q.1.2 * Function.update v 0 b 1 q.1.1)
      simp only [Function.update_self, Function.update_of_ne h01.symm, Pi.add_apply]; ring
    · change Function.update v 1 (a + b) 0 q.1.1 * Function.update v 1 (a + b) 1 q.1.2 +
          Function.update v 1 (a + b) 0 q.1.2 * Function.update v 1 (a + b) 1 q.1.1 =
        (Function.update v 1 a 0 q.1.1 * Function.update v 1 a 1 q.1.2 +
          Function.update v 1 a 0 q.1.2 * Function.update v 1 a 1 q.1.1) +
        (Function.update v 1 b 0 q.1.1 * Function.update v 1 b 1 q.1.2 +
          Function.update v 1 b 0 q.1.2 * Function.update v 1 b 1 q.1.1)
      simp only [Function.update_self, Function.update_of_ne h01, Pi.add_apply]; ring
  map_update_smul' v i c a := funext fun q => by
    have h01 : (0 : Fin 2) ≠ 1 := by omega
    fin_cases i
    · change Function.update v 0 (c • a) 0 q.1.1 * Function.update v 0 (c • a) 1 q.1.2 +
          Function.update v 0 (c • a) 0 q.1.2 * Function.update v 0 (c • a) 1 q.1.1 =
        c * (Function.update v 0 a 0 q.1.1 * Function.update v 0 a 1 q.1.2 +
          Function.update v 0 a 0 q.1.2 * Function.update v 0 a 1 q.1.1)
      simp only [Function.update_self, Function.update_of_ne h01.symm, Pi.smul_apply, smul_eq_mul]
      ring
    · change Function.update v 1 (c • a) 0 q.1.1 * Function.update v 1 (c • a) 1 q.1.2 +
          Function.update v 1 (c • a) 0 q.1.2 * Function.update v 1 (c • a) 1 q.1.1 =
        c * (Function.update v 1 a 0 q.1.1 * Function.update v 1 a 1 q.1.2 +
          Function.update v 1 a 0 q.1.2 * Function.update v 1 a 1 q.1.1)
      simp only [Function.update_self, Function.update_of_ne h01, Pi.smul_apply, smul_eq_mul]
      ring
  map_eq_zero_of_eq' v i j hv hij := funext fun q => by
    have h01 : v 0 = v 1 := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hv
      · exact hv.symm
      · exact absurd rfl hij
    rw [h01, mul_comm (v 1 q.1.2)]; exact h2 _

lemma p5_alt10R_congr {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (m : Fin 5) (x : Fin 5 → R) (hx : x m = 1)
    {w₀ w₀' w₁ w₁' : I10 → R}
    (h0 : (ses2 h2 m x hx).p w₀ = (ses2 h2 m x hx).p w₀')
    (h1 : (ses2 h2 m x hx).p w₁ = (ses2 h2 m x hx).p w₁') :
    (ses5 h2 m x hx).p (alt10R R h2 ![w₀, w₁]) =
      (ses5 h2 m x hx).p (alt10R R h2 ![w₀', w₁']) := by
  have hleft : ∀ (k : I5 → R) (b : I10 → R),
      (ses5 h2 m x hx).p (alt10R R h2 ![d3R x k, b]) = 0 := fun k b => by
    have heq : alt10R R h2 ![d3R x k, b] = gammaRawR x (fun u => b u • k) := funext fun q => by
      change d3R x k q.1.1 * b q.1.2 + d3R x k q.1.2 * b q.1.1 =
        d3R x (b q.1.2 • k) q.1.1 + d3R x (b q.1.1 • k) q.1.2
      simp only [map_smul, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq]; exact p5_comp_gammaRawR h2 m x hx _
  have hright : ∀ (a : I10 → R) (k : I5 → R),
      (ses5 h2 m x hx).p (alt10R R h2 ![a, d3R x k]) = 0 := fun a k => by
    have hsw : alt10R R h2 ![a, d3R x k] = alt10R R h2 ![d3R x k, a] := funext fun q => by
      change a q.1.1 * d3R x k q.1.2 + a q.1.2 * d3R x k q.1.1 =
        d3R x k q.1.1 * a q.1.2 + d3R x k q.1.2 * a q.1.1
      ring
    rw [hsw]; exact hleft k a
  obtain ⟨c₀, hc₀⟩ := (ses2 h2 m x hx).exact (w₀ - w₀') (by rw [map_sub, h0, sub_self])
  obtain ⟨c₁, hc₁⟩ := (ses2 h2 m x hx).exact (w₁ - w₁') (by rw [map_sub, h1, sub_self])
  have hw₀ : w₀ = w₀' + d3R x ((ses1 h2 m x hx).sec c₀) :=
    (eq_add_of_sub_eq hc₀.symm).trans (add_comm _ _)
  have hw₁ : w₁ = w₁' + d3R x ((ses1 h2 m x hx).sec c₁) :=
    (eq_add_of_sub_eq hc₁.symm).trans (add_comm _ _)
  have hadd0 : ∀ a₁ a₂ b : I10 → R,
      alt10R R h2 ![a₁ + a₂, b] = alt10R R h2 ![a₁, b] + alt10R R h2 ![a₂, b] := fun a₁ a₂ b =>
    funext fun q => by
      change (a₁ q.1.1 + a₂ q.1.1) * b q.1.2 + (a₁ q.1.2 + a₂ q.1.2) * b q.1.1 =
        (a₁ q.1.1 * b q.1.2 + a₁ q.1.2 * b q.1.1) + (a₂ q.1.1 * b q.1.2 + a₂ q.1.2 * b q.1.1)
      ring
  have hadd1 : ∀ a b₁ b₂ : I10 → R,
      alt10R R h2 ![a, b₁ + b₂] = alt10R R h2 ![a, b₁] + alt10R R h2 ![a, b₂] := fun a b₁ b₂ =>
    funext fun q => by
      change a q.1.1 * (b₁ q.1.2 + b₂ q.1.2) + a q.1.2 * (b₁ q.1.1 + b₂ q.1.1) =
        (a q.1.1 * b₁ q.1.2 + a q.1.2 * b₁ q.1.1) + (a q.1.1 * b₂ q.1.2 + a q.1.2 * b₂ q.1.1)
      ring
  rw [hw₀, hw₁, hadd0, map_add, hleft, add_zero, hadd1, map_add, hright, add_zero]

def alt6R {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (m : Fin 5) (x : Fin 5 → R) (hx : x m = 1) :
    (I6 m → R) [⋀^Fin 2]→ₗ[R] (J15 m → R) :=
  (ses5 h2 m x hx).p.compAlternatingMap
    ((alt10R R h2).compLinearMap (ses2 h2 m x hx).sec)

lemma alt6R_apply {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (m : Fin 5) (x : Fin 5 → R) (hx : x m = 1) (z : Fin 2 → (I6 m → R)) (q : J15 m) :
    alt6R h2 m x hx z q = z 0 q.1.1 * z 1 q.1.2 + z 0 q.1.2 * z 1 q.1.1 := by
  have hs0 : ∀ (t : Fin 2) {u : I10}, ¬ (u.1.1 ≠ m ∧ u.1.2 ≠ m) →
      (ses2 h2 m x hx).sec (z t) u = 0 := fun _ {_} hnu => dif_neg hnu
  have hzero : ∀ {u v : I10} (h : u ≠ v), ¬ (u.1.1 ≠ m ∧ u.1.2 ≠ m) →
      alt10R R h2 ((ses2 h2 m x hx).sec ∘ z) (mk45 h) = 0 := fun {u v} h hnu => by
    change (ses2 h2 m x hx).sec (z 0) (mk45 h).1.1 * (ses2 h2 m x hx).sec (z 1) (mk45 h).1.2 +
      (ses2 h2 m x hx).sec (z 0) (mk45 h).1.2 * (ses2 h2 m x hx).sec (z 1) (mk45 h).1.1 = 0
    unfold mk45
    by_cases huv : lt10 u v
    · rw [dif_pos huv]; simp [hs0 _ hnu]
    · rw [dif_neg huv]; simp [hs0 _ hnu]
  have hret0 : ret5R h2 m x hx (alt10R R h2 ((ses2 h2 m x hx).sec ∘ z)) = 0 :=
    funext fun k => by
      cases k with
      | inl p => exact hzero _ (mk10_not_I6 p.1.2.2)
      | inr ui =>
        dsimp [ret5R]
        rw [hzero _ (mk10_not_I6 ui.2.2), zero_add]
        have hz : (fun a : I4 m => if hia : ui.2.1 < a.1 then
            alt10R R h2 ((ses2 h2 m x hx).sec ∘ z)
              (mk45 (mk10_ne_I4 ui.2 a (fun h => ne_of_lt hia (congrArg Subtype.val h))))
            else 0) = fun _ : I4 m => (0 : R) := funext fun a => by
          by_cases hia : ui.2.1 < a.1
          · rw [dif_pos hia]; exact hzero _ (mk10_not_I6 ui.2.2)
          · exact dif_neg hia
        change d3R x ((ses1 h2 m x hx).sec _) ui.1.1 = 0
        rw [hz]; change d3R x ((ses1 h2 m x hx).sec 0) ui.1.1 = 0
        rw [map_zero, map_zero]; rfl
  change alt10R R h2 ((ses2 h2 m x hx).sec ∘ z) ⟨(q.1.1.1, q.1.2.1), q.2⟩ +
    f5R h2 m x hx (ret5R h2 m x hx (alt10R R h2 ((ses2 h2 m x hx).sec ∘ z))) _ = _
  rw [hret0, map_zero, Pi.zero_apply, add_zero]
  have h1 : ∀ t : Fin 2, (ses2 h2 m x hx).sec (z t) q.1.1.1 = z t q.1.1 := fun _ => dif_pos q.1.1.2
  have h2' : ∀ t : Fin 2, (ses2 h2 m x hx).sec (z t) q.1.2.1 = z t q.1.2 := fun _ => dif_pos q.1.2.2
  change (ses2 h2 m x hx).sec (z 0) q.1.1.1 * (ses2 h2 m x hx).sec (z 1) q.1.2.1 +
    (ses2 h2 m x hx).sec (z 0) q.1.2.1 * (ses2 h2 m x hx).sec (z 1) q.1.1.1 = _
  rw [h1 0, h1 1, h2' 0, h2' 1]

noncomputable def wedge2I6Equiv {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (m : Fin 5) (x : Fin 5 → R) (hx : x m = 1) :
    (⋀[R]^2 (I6 m → R)) ≃ₗ[R] (J15 m → R) := by
  let φ : (⋀[R]^2 (I6 m → R)) →ₗ[R] (J15 m → R) :=
    exteriorPower.alternatingMapLinearEquiv (alt6R h2 m x hx)
  have hφ : ∀ z : Fin 2 → (I6 m → R),
      φ (exteriorPower.ιMulti R 2 z) = alt6R h2 m x hx z := fun z =>
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (alt6R h2 m x hx) z
  let ψ : (J15 m → R) →ₗ[R] (⋀[R]^2 (I6 m → R)) :=
    { toFun := fun h => ∑ q : J15 m, h q •
        exteriorPower.ιMulti R 2 ![Pi.single (M := fun _ : I6 m => R) q.1.1 (1 : R), Pi.single (M := fun _ : I6 m => R) q.1.2 (1 : R)]
      map_add' := fun h₁ h₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c h => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  have hright : ∀ h : J15 m → R, φ (ψ h) = h := fun h => funext fun q => by
    change (φ (∑ q' : J15 m, _)) q = h q
    simp only [map_sum, map_smul, hφ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, alt6R_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hterm : ∀ q' : J15 m,
        h q' * ((Pi.single (M := fun _ : I6 m => R) q'.1.1 (1 : R) : I6 m → R) q.1.1 *
                (Pi.single (M := fun _ : I6 m => R) q'.1.2 (1 : R) : I6 m → R) q.1.2 +
                (Pi.single (M := fun _ : I6 m => R) q'.1.1 (1 : R) : I6 m → R) q.1.2 *
                (Pi.single (M := fun _ : I6 m => R) q'.1.2 (1 : R) : I6 m → R) q.1.1) =
        if q' = q then h q else 0 := fun q' => by
      by_cases hqq : q' = q
      · subst hqq
        have hne : q'.1.1 ≠ q'.1.2 := fun he => lt10_irrefl q'.1.1.1 (congrArg Subtype.val he ▸ q'.2)
        simp [Pi.single_eq_same, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm]
      · have h1 : ¬ (q.1.1 = q'.1.1 ∧ q.1.2 = q'.1.2) := fun ⟨a, b⟩ =>
          hqq (Subtype.ext (Prod.ext a.symm b.symm))
        have h2' : ¬ (q.1.2 = q'.1.1 ∧ q.1.1 = q'.1.2) := fun ⟨a, b⟩ =>
          lt10_asymm q.2 (by rw [a, b]; exact q'.2)
        rw [if_neg hqq]
        by_cases ha : q.1.1 = q'.1.1
        · have hb : q.1.2 ≠ q'.1.2 := fun b => h1 ⟨ha, b⟩
          have hc : q.1.2 ≠ q'.1.1 := fun c =>
            lt10_irrefl q.1.1.1 (by have := q.2; rwa [c, ← ha] at this)
          rw [Pi.single_eq_of_ne hb, Pi.single_eq_of_ne hc, mul_zero, zero_mul, add_zero, mul_zero]
        · by_cases hd : q.1.2 = q'.1.1
          · have he : q.1.1 ≠ q'.1.2 := fun e => h2' ⟨hd, e⟩
            rw [Pi.single_eq_of_ne ha, Pi.single_eq_of_ne he, zero_mul, mul_zero, add_zero, mul_zero]
          · rw [Pi.single_eq_of_ne ha, Pi.single_eq_of_ne hd, zero_mul, zero_mul, add_zero, mul_zero]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hbasis : ∀ u v : I6 m,
      ψ (φ (exteriorPower.ιMulti R 2 ![Pi.single (M := fun _ : I6 m => R) u (1 : R), Pi.single (M := fun _ : I6 m => R) v (1 : R)])) =
      exteriorPower.ιMulti R 2 ![Pi.single (M := fun _ : I6 m => R) u (1 : R), Pi.single (M := fun _ : I6 m => R) v (1 : R)] := fun u v => by
    by_cases huv : u = v
    · subst huv
      have h0 : exteriorPower.ιMulti R 2 ![Pi.single (M := fun _ : I6 m => R) u (1 : R), Pi.single (M := fun _ : I6 m => R) u (1 : R)] = 0 :=
        (exteriorPower.ιMulti R 2).map_eq_zero_of_eq ![Pi.single (M := fun _ : I6 m => R) u 1, Pi.single (M := fun _ : I6 m => R) u 1] (i := 0) (j := 1) rfl (by omega)
      rw [h0, map_zero, map_zero]
    · have hswap : ∀ a b : I6 m,
          exteriorPower.ιMulti R 2 ![Pi.single (M := fun _ : I6 m => R) b (1 : R), Pi.single (M := fun _ : I6 m => R) a (1 : R)] =
          exteriorPower.ιMulti R 2 ![Pi.single (M := fun _ : I6 m => R) a (1 : R), Pi.single (M := fun _ : I6 m => R) b (1 : R)] := fun a b => by
        have hsw := (exteriorPower.ιMulti R 2).map_swap
          ![Pi.single (M := fun _ : I6 m => R) a (1 : R), Pi.single (M := fun _ : I6 m => R) b (1 : R)] (show (0 : Fin 2) ≠ 1 by omega)
        have hfn : ![Pi.single (M := fun _ : I6 m => R) a (1 : R), Pi.single (M := fun _ : I6 m => R) b (1 : R)] ∘ Equiv.swap (0 : Fin 2) 1 =
            ![Pi.single (M := fun _ : I6 m => R) b (1 : R), Pi.single (M := fun _ : I6 m => R) a (1 : R)] := funext fun t => by fin_cases t <;> rfl
        rw [hfn] at hsw
        rw [hsw]
        have h2t : ∀ t : ⋀[R]^2 (I6 m → R), t + t = 0 := fun t => by
          rw [← one_smul R t, ← add_smul, h2 1, zero_smul]
        exact (eq_neg_iff_add_eq_zero.mpr (h2t _)).symm
      have hlt_case : ∀ a b : I6 m, (hab : lt10 a.1 b.1) →
          φ (exteriorPower.ιMulti R 2 ![Pi.single (M := fun _ : I6 m => R) a (1 : R), Pi.single (M := fun _ : I6 m => R) b (1 : R)]) =
          Pi.single (M := fun _ : J15 m => R) (⟨(a, b), hab⟩ : J15 m) (1 : R) := fun a b hab => by
        rw [hφ]; ext q; rw [alt6R_apply]; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        by_cases hq : q = ⟨(a, b), hab⟩
        · subst hq
          have hne : a ≠ b := fun he => lt10_irrefl a.1 (congrArg Subtype.val he ▸ hab)
          simp [Pi.single_eq_same, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm]
        · rw [Pi.single_eq_of_ne hq]
          have h1 : ¬ (q.1.1 = a ∧ q.1.2 = b) := fun ⟨c, d⟩ =>
            hq (Subtype.ext (Prod.ext c d))
          have h2' : ¬ (q.1.2 = a ∧ q.1.1 = b) := fun ⟨c, d⟩ =>
            lt10_asymm q.2 (by rw [c, d]; exact hab)
          by_cases hc : q.1.1 = a
          · have hd : q.1.2 ≠ b := fun d => h1 ⟨hc, d⟩
            have he : q.1.2 ≠ a := fun e =>
              lt10_irrefl q.1.1.1 (by have := q.2; rwa [e, ← hc] at this)
            rw [Pi.single_eq_of_ne hd, Pi.single_eq_of_ne he, mul_zero, zero_mul, add_zero]
          · by_cases he : q.1.2 = a
            · have hf : q.1.1 ≠ b := fun f => h2' ⟨he, f⟩
              rw [Pi.single_eq_of_ne hc, Pi.single_eq_of_ne hf, zero_mul, mul_zero, add_zero]
            · rw [Pi.single_eq_of_ne hc, Pi.single_eq_of_ne he, zero_mul, zero_mul, add_zero]
      have hne1 : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
      by_cases hlt : lt10 u.1 v.1
      · rw [hlt_case u v hlt]
        change ∑ q : J15 m, (Pi.single (M := fun _ : J15 m => R) (⟨(u, v), hlt⟩ : J15 m) (1 : R) : J15 m → R) q • _ = _
        rw [Finset.sum_eq_single ⟨(u, v), hlt⟩
          (fun q _ hq => by rw [Pi.single_eq_of_ne hq, zero_smul])
          (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_smul]
      · have hgt := lt10_of_not hne1 hlt
        rw [← hswap u v, hlt_case v u hgt]
        change ∑ q : J15 m, (Pi.single (M := fun _ : J15 m => R) (⟨(v, u), hgt⟩ : J15 m) (1 : R) : J15 m → R) q • _ = _
        rw [Finset.sum_eq_single ⟨(v, u), hgt⟩
          (fun q _ hq => by rw [Pi.single_eq_of_ne hq, zero_smul])
          (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_smul]
  have hleft : ∀ t : ⋀[R]^2 (I6 m → R), ψ (φ t) = t := by
    have hcomp : ψ.comp φ = LinearMap.id := by
      apply LinearMap.ext_on (exteriorPower.ιMulti_span (R := R) (n := 2) (M := I6 m → R))
      rintro _ ⟨z, rfl⟩
      have hexp : ∀ w : I6 m → R, w = ∑ u : I6 m, w u • Pi.single (M := fun _ : I6 m => R) u (1 : R) := fun w =>
        funext fun v => by simp [Pi.single_apply]
      have hz : z = ![∑ u : I6 m, z 0 u • Pi.single (M := fun _ : I6 m => R) u (1 : R),
                      ∑ v : I6 m, z 1 v • Pi.single (M := fun _ : I6 m => R) v (1 : R)] :=
        funext fun t => by fin_cases t <;> exact hexp _
      have h0 : exteriorPower.ιMulti R 2 z =
          ∑ u : I6 m, ∑ v : I6 m, (z 0 u * z 1 v) •
            exteriorPower.ιMulti R 2 ![Pi.single (M := fun _ : I6 m => R) u (1 : R), Pi.single (M := fun _ : I6 m => R) v (1 : R)] := by
        conv_lhs => rw [hz]
        have hs0 : ∀ (b : I6 m → R),
            exteriorPower.ιMulti R 2 ![∑ u : I6 m, z 0 u • Pi.single (M := fun _ : I6 m => R) u (1 : R), b] =
            ∑ u : I6 m, z 0 u • exteriorPower.ιMulti R 2 ![Pi.single (M := fun _ : I6 m => R) u (1 : R), b] := fun b => by
          have hupd : ∀ f : I6 m → R, Function.update (![0, b] : Fin 2 → I6 m → R) 0 f = ![f, b] :=
            fun f => funext fun t => by fin_cases t <;> rfl
          have hind : ∀ B : Finset (I6 m),
              exteriorPower.ιMulti R 2 ![∑ u ∈ B, z 0 u • Pi.single (M := fun _ : I6 m => R) u (1 : R), b] =
              ∑ u ∈ B, z 0 u • exteriorPower.ιMulti R 2 ![Pi.single (M := fun _ : I6 m => R) u (1 : R), b] := fun B => by
            induction B using Finset.induction_on with
            | empty =>
              have h0 := (exteriorPower.ιMulti R 2).toMultilinearMap.map_update_zero ![0, b] (0 : Fin 2)
              rw [hupd] at h0; simpa using h0
            | insert u B hu ih =>
              rw [Finset.sum_insert hu, Finset.sum_insert hu, ← ih]
              have ha := (exteriorPower.ιMulti R 2).toMultilinearMap.map_update_add ![0, b] (0 : Fin 2)
                (z 0 u • Pi.single (M := fun _ : I6 m => R) u (1 : R))
                (∑ u' ∈ B, z 0 u' • Pi.single (M := fun _ : I6 m => R) u' (1 : R))
              have hs := (exteriorPower.ιMulti R 2).toMultilinearMap.map_update_smul ![0, b] (0 : Fin 2)
                (z 0 u) (Pi.single (M := fun _ : I6 m => R) u (1 : R))
              rw [hupd, hupd, hupd] at ha; rw [hupd, hupd] at hs
              exact ha.trans (congrArg (· + _) hs)
          exact hind Finset.univ
        have hs1 : ∀ (a : I6 m → R),
            exteriorPower.ιMulti R 2 ![a, ∑ v : I6 m, z 1 v • Pi.single (M := fun _ : I6 m => R) v (1 : R)] =
            ∑ v : I6 m, z 1 v • exteriorPower.ιMulti R 2 ![a, Pi.single (M := fun _ : I6 m => R) v (1 : R)] := fun a => by
          have hupd : ∀ f : I6 m → R, Function.update (![a, 0] : Fin 2 → I6 m → R) 1 f = ![a, f] :=
            fun f => funext fun t => by fin_cases t <;> rfl
          have hind : ∀ B : Finset (I6 m),
              exteriorPower.ιMulti R 2 ![a, ∑ v ∈ B, z 1 v • Pi.single (M := fun _ : I6 m => R) v (1 : R)] =
              ∑ v ∈ B, z 1 v • exteriorPower.ιMulti R 2 ![a, Pi.single (M := fun _ : I6 m => R) v (1 : R)] := fun B => by
            induction B using Finset.induction_on with
            | empty =>
              have h0 := (exteriorPower.ιMulti R 2).toMultilinearMap.map_update_zero ![a, 0] (1 : Fin 2)
              rw [hupd] at h0; simpa using h0
            | insert v B hv ih =>
              rw [Finset.sum_insert hv, Finset.sum_insert hv, ← ih]
              have ha := (exteriorPower.ιMulti R 2).toMultilinearMap.map_update_add ![a, 0] (1 : Fin 2)
                (z 1 v • Pi.single (M := fun _ : I6 m => R) v (1 : R))
                (∑ v' ∈ B, z 1 v' • Pi.single (M := fun _ : I6 m => R) v' (1 : R))
              have hs := (exteriorPower.ιMulti R 2).toMultilinearMap.map_update_smul ![a, 0] (1 : Fin 2)
                (z 1 v) (Pi.single (M := fun _ : I6 m => R) v (1 : R))
              rw [hupd, hupd, hupd] at ha; rw [hupd, hupd] at hs
              exact ha.trans (congrArg (· + _) hs)
          exact hind Finset.univ
        rw [hs0]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hs1, Finset.smul_sum]
        refine Finset.sum_congr rfl fun v _ => (mul_smul (z 0 u) (z 1 v) _).symm
      rw [h0, LinearMap.comp_apply, map_sum, map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [map_smul, map_smul, hbasis u v]
    exact fun t => DFunLike.congr_fun hcomp t
  exact LinearEquiv.ofLinearMap φ ψ (LinearMap.ext hright) (LinearMap.ext hleft)

/-! ### Section C3b: Bundle assembly, Ext long exact sequences, and `OMA.disproof` -/

noncomputable abbrev toAbX (X : Scheme.{0}) :
    X.Modules ⥤ Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{0} :=
  SheafOfModules.toSheaf X.ringCatSheaf

local instance toAbX_preservesZero (X : Scheme.{0}) : (toAbX X).PreservesZeroMorphisms where
  map_zero _ _ := rfl

local instance toAbX_additive (X : Scheme.{0}) : (toAbX X).Additive where
  map_add := rfl

noncomputable abbrev toAb (K : Type) [Field K] :
    (projSpace K 4).Modules ⥤
      Sheaf (Opens.grothendieckTopology (projSpace K 4).toTopCat) AddCommGrpCat.{0} :=
  toAbX (projSpace K 4)

/-- Canonical isomorphism `toAb (serreTwist K 4 d) ≅ twistAbSheaf K d` (definitional identity). -/
noncomputable def toAbSerreTwistIso (K : Type) [Field K] (d : ℤ) :
    (toAb K).obj (serreTwist K 4 d) ≅ twistAbSheaf K d where
  hom :=
    { hom :=
        { app := fun _ => AddCommGrpCat.ofHom
            { toFun := fun f => ⟨f.1, f.2⟩
              map_zero' := rfl
              map_add' := fun _ _ => rfl }
          naturality := fun _ _ _ => rfl } }
  inv :=
    { hom :=
        { app := fun _ => AddCommGrpCat.ofHom
            { toFun := fun f => ⟨f.1, f.2⟩
              map_zero' := rfl
              map_add' := fun _ _ => rfl }
          naturality := fun _ _ _ => rfl } }
  hom_inv_id := Sheaf.hom_ext (NatTrans.ext (funext fun _ => AddCommGrpCat.ext fun _ => rfl))
  inv_hom_id := Sheaf.hom_ext (NatTrans.ext (funext fun _ => AddCommGrpCat.ext fun _ => rfl))

/-- Additive equivalence `(A ⟶ B) ≃+ Ext^0(A, B)`. -/
noncomputable def extMk0AddEquiv {C : Type _} [Category C] [Abelian C] [HasExt.{0} C]
    (A B : C) : (A ⟶ B) ≃+ Abelian.Ext A B 0 :=
  { toEquiv := Equiv.ofBijective Abelian.Ext.mk₀ (Abelian.Ext.mk₀_bijective A B)
    map_add' := fun f g => Abelian.Ext.mk₀_add f g }

/-- Chart package for `twistAbSheaf K d` on the 5 standard affine charts of `P^4_K`. -/
noncomputable def serreTwistChartPkg (K : Type) [Field K] (d : ℤ) :
    ChartPackage K (projSpace K 4).toTopCat d (sheafMVTheory (twistAbSheaf K d)) where
  chart := chartOpen K
  cover_top := chart_cover_top K
  acyclic S hS i := by
    let _ : IsNoetherianRing (HomogeneousLocalization.Away (polyGrading K 4) (prodX K S)) :=
      away_prodX_isNoetherian K S hS
    let g := AlgebraicGeometry.Proj.awayι (polyGrading K 4) (prodX K S)
      (prodX_mem_grading K S) (Finset.card_pos.mpr hS)
    have hrange : g.isOpenEmbedding.isOpenMap.functor.obj (⊤ : Opens _) = openS K S :=
      Opens.ext <| (Set.image_univ).trans <|
        (congrArg (fun U : (projSpace K 4).Opens => (U : Set (projSpace K 4)))
          ((AlgebraicGeometry.Proj.opensRange_awayι (polyGrading K 4) (prodX K S)
            (prodX_mem_grading K S) (Finset.card_pos.mpr hS)).trans
            (openS_eq_basicOpen K S).symm))
    exact openPullback_H'_succ_zero g.isOpenEmbedding (openS K S) hrange i (twistAbSheaf K d)
      fun k => H_succ_zero_of_iso (openPullbackTwistIsoTilde K d S hS) (k + 1)
        (serre_affine_vanishing _ k _)
  h0Equiv S hS :=
    (AddEquiv.ofBijective (laurentHom K S d)
      ⟨laurentHom_injective K S d, laurentHom_surjective K S hS d⟩).trans
      ((freeYonedaHomEquiv (openS K S) (twistAbSheaf K d)).symm.trans
        (extMk0AddEquiv _ _))
  h0_nat {S₁ S₂} _ _ hsub x := by
    have hle : openS K S₂ ≤ openS K S₁ :=
      biInf_mono hsub
    let φ₁ : freeYoneda (projSpace K 4).toTopCat (openS K S₁) ⟶ twistAbSheaf K d :=
      (freeYonedaHomEquiv (openS K S₁) (twistAbSheaf K d)).symm (laurentHom K S₁ d x)
    let φ₂ : freeYoneda (projSpace K 4).toTopCat (openS K S₂) ⟶ twistAbSheaf K d :=
      (freeYonedaHomEquiv (openS K S₂) (twistAbSheaf K d)).symm
        (laurentHom K S₂ d (inclFinsupp K (expSet_mono hsub d) x))
    change (Abelian.Ext.mk₀ (freeYonedaMap (projSpace K 4).toTopCat (homOfLE hle))).comp
      (Abelian.Ext.mk₀ φ₁) (zero_add 0) = Abelian.Ext.mk₀ φ₂
    rw [Abelian.Ext.mk₀_comp_mk₀]
    refine congrArg Abelian.Ext.mk₀ ((freeYonedaHomEquiv (openS K S₂) (twistAbSheaf K d)).injective
      ?_)
    rw [freeYonedaHomEquiv_naturality_left, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact laurentHom_natural K hsub hle d x

lemma serreTwist_H_zero_of_ne_four (K : Type) [Field K] (d : ℤ) (i : ℕ) (hi : 1 ≤ i)
    (hne : i ≠ 4) :
    Subsingleton (Sheaf.H ((toAb K).obj (serreTwist K 4 d)) i) :=
  have h1 : Subsingleton ((twistAbSheaf K d).H' i ⊤) :=
    chart_H'_zero_of_ne_four (serreTwistChartPkg K d) i hi hne
  have h2 : Subsingleton (Sheaf.H (twistAbSheaf K d) i) :=
    Subsingleton.intro fun _ _ => (H'TopEquiv (twistAbSheaf K d) i).symm.injective (h1.elim _ _)
  H_succ_zero_of_iso (toAbSerreTwistIso K d) i h2

lemma serreTwist_H_four_zero_of_ge (K : Type) [Field K] (d : ℤ) (hd : -4 ≤ d) :
    Subsingleton (Sheaf.H ((toAb K).obj (serreTwist K 4 d)) 4) :=
  have h1 : Subsingleton ((twistAbSheaf K d).H' 4 ⊤) :=
    chart_H'_four_zero_of_ge (serreTwistChartPkg K d) hd
  have h2 : Subsingleton (Sheaf.H (twistAbSheaf K d) 4) :=
    Subsingleton.intro fun _ _ => (H'TopEquiv (twistAbSheaf K d) 4).symm.injective (h1.elim _ _)
  H_succ_zero_of_iso (toAbSerreTwistIso K d) 4 h2

lemma H_nontrivial_of_iso {X : TopCat.{0}}
    {A B : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    (e : A ≅ B) (k : ℕ) (hA : Nontrivial (Sheaf.H A k)) :
    Nontrivial (Sheaf.H B k) := by
  obtain ⟨x, y, hxy⟩ := hA
  refine ⟨⟨x.comp (Abelian.Ext.mk₀ e.hom) (add_zero k),
    y.comp (Abelian.Ext.mk₀ e.hom) (add_zero k), fun h => hxy ?_⟩⟩
  have h1 : (x.comp (Abelian.Ext.mk₀ e.hom) (add_zero k)).comp
        (Abelian.Ext.mk₀ e.inv) (add_zero k) =
      (y.comp (Abelian.Ext.mk₀ e.hom) (add_zero k)).comp
        (Abelian.Ext.mk₀ e.inv) (add_zero k) :=
    congrArg (fun z : Sheaf.H B k => z.comp (Abelian.Ext.mk₀ e.inv) (add_zero k)) h
  rw [x.comp_assoc (Abelian.Ext.mk₀ e.hom) (Abelian.Ext.mk₀ e.inv)
      (add_zero k) (zero_add 0) (add_zero k),
    y.comp_assoc (Abelian.Ext.mk₀ e.hom) (Abelian.Ext.mk₀ e.inv)
      (add_zero k) (zero_add 0) (add_zero k),
    Abelian.Ext.mk₀_comp_mk₀, e.hom_inv_id, Abelian.Ext.comp_mk₀_id,
    Abelian.Ext.comp_mk₀_id] at h1
  exact h1

lemma serreTwist_H_four_neg5_nontrivial (K : Type) [Field K] :
    Nontrivial (Sheaf.H ((toAb K).obj (serreTwist K 4 (-5))) 4) := by
  obtain ⟨x, y, hxy⟩ := chart_H'_four_neg5_nontrivial (serreTwistChartPkg K (-5))
  have hnt : Nontrivial (Sheaf.H (twistAbSheaf K (-5)) 4) :=
    ⟨⟨H'TopEquiv _ 4 x, H'TopEquiv _ 4 y,
      fun h => hxy ((H'TopEquiv _ 4).injective h)⟩⟩
  exact H_nontrivial_of_iso (toAbSerreTwistIso K (-5)).symm 4 hnt

/-- Exact-sequence vanishing: in `0 → A → B → C → 0`, `H^k(B) = 0` and `H^{k+1}(A) = 0` imply
`H^k(C) = 0`. -/
lemma H_zero_of_shortExact {X : TopCat.{0}}
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})}
    (hS : S.ShortExact) (k : ℕ)
    (hB : Subsingleton (Sheaf.H S.X₂ k)) (hA : Subsingleton (Sheaf.H S.X₁ (k + 1))) :
    Subsingleton (Sheaf.H S.X₃ k) :=
  Subsingleton.intro fun x y => sub_eq_zero.mp <| by
    have h0 : (x - y).comp hS.extClass (rfl : k + 1 = k + 1) = 0 := hA.elim _ _
    obtain ⟨w, hw⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS (x - y) rfl h0
    rw [← hw, hB.elim w 0]
    exact @Abelian.Ext.zero_comp _ _ _ _ _ _ _ _ _ (Abelian.Ext.mk₀ S.g) _ (add_zero k)

/-- Exact-sequence nonvanishing: in `0 → A → B → C → 0`, `H^{k+1}(A) ≠ 0` and `H^{k+1}(B) = 0`
imply `H^k(C) ≠ 0`. -/
lemma H_nontrivial_of_shortExact {X : TopCat.{0}}
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})}
    (hS : S.ShortExact) (k : ℕ)
    (hA : Nontrivial (Sheaf.H S.X₁ (k + 1))) (hB : Subsingleton (Sheaf.H S.X₂ (k + 1))) :
    Nontrivial (Sheaf.H S.X₃ k) := by
  obtain ⟨a, ha⟩ := @exists_ne _ hA (0 : Sheaf.H S.X₁ (k + 1))
  have h0 : a.comp (Abelian.Ext.mk₀ S.f) (add_zero (k + 1)) = 0 := hB.elim _ _
  obtain ⟨c, hc⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hS a h0 (rfl : k + 1 = k + 1)
  refine ⟨⟨c, 0, fun hc0 => ha ?_⟩⟩
  rw [← hc, hc0]
  exact @Abelian.Ext.zero_comp _ _ _ _ _ _ _ _ _ hS.extClass _ (rfl : k + 1 = k + 1)

lemma isSheaf_of_typeGluing {X : Scheme.{0}}
    (P : PresheafOfModules X.ringCatSheaf.obj)
    (h : ∀ (J : Type) (U : J → X.Opens)
      (sf : ∀ j : J, (P.obj (op (U j)) : Type)),
      (∀ j₁ j₂ : J,
        P.map (Opens.infLELeft (U j₁) (U j₂)).op (sf j₁) =
          P.map (Opens.infLERight (U j₁) (U j₂)).op (sf j₂)) →
      ∃! s : (P.obj (op (iSup U)) : Type),
        ∀ j : J, P.map (Opens.leSupr U j).op s = sf j) :
    TopCat.Presheaf.IsSheaf P.presheaf :=
  (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (CategoryTheory.forget AddCommGrpCat.{0})
    P.presheaf).mpr <|
    (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing
      (P.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{0})).mpr
      fun J U sf hcomp => h J U sf hcomp

/-! #### Pointwise finite power `powSh` and binary product `prodSh` -/

noncomputable def powPresheaf {X : Scheme.{0}} (ι : Type) (M : X.Modules) :
    PresheafOfModules X.ringCatSheaf.obj where
  obj U := ModuleCat.of (X.ringCatSheaf.obj.obj U) (ι → (M.val.obj U : Type))
  map {_ V} inc := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map inc).hom).obj
      (ModuleCat.of (X.ringCatSheaf.obj.obj V) (ι → (M.val.obj V : Type))))
    { toFun := fun s i => M.val.map inc (s i)
      map_add' := fun s t => funext fun i => map_add (M.val.map inc).hom (s i) (t i)
      map_smul' := fun r s => funext fun i => PresheafOfModules.map_smul M.val inc r (s i) }
  map_id U := ModuleCat.hom_ext (LinearMap.ext fun s => funext fun i =>
    ConcreteCategory.congr_hom (M.val.map_id U) (s i))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun s => funext fun i =>
    M.val.map_comp_apply f g (s i))

noncomputable def powSh {X : Scheme.{0}} (ι : Type) (M : X.Modules) :
    X.Modules where
  val := powPresheaf ι M
  isSheaf := isSheaf_of_typeGluing (powPresheaf ι M) fun _ U sf hcomp => by
    have hgl := fun i : ι =>
      let Msh : TopCat.Sheaf Type X.toTopCat :=
        ⟨M.val.presheaf ⋙ forget AddCommGrpCat.{0},
          (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat.{0})
            M.val.presheaf).mp M.isSheaf⟩
      TopCat.Sheaf.existsUnique_gluing Msh U (fun j => sf j i)
        (fun j₁ j₂ => by exact congrFun (hcomp j₁ j₂) i)
    exact ⟨fun i => (hgl i).choose,
      fun j => funext fun i => (hgl i).choose_spec.1 j,
      fun g hg => funext fun i => (hgl i).unique (fun j => congrFun (hg j) i)
        (hgl i).choose_spec.1⟩

noncomputable def powProj {X : Scheme.{0}} (ι : Type) (M : X.Modules) (i : ι) :
    powSh ι M ⟶ M where
  val :=
    { app := fun _ => ModuleCat.ofHom
        { toFun := fun s => s i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      naturality := fun _ => rfl }

noncomputable def powIncl {X : Scheme.{0}} (ι : Type) [DecidableEq ι]
    (M : X.Modules) (i : ι) : M ⟶ powSh ι M where
  val :=
    { app := fun U => ModuleCat.ofHom
        { toFun := fun x : (M.val.obj U : Type) =>
            Pi.single (M := fun _ : ι => (M.val.obj U : Type)) i x
          map_add' := fun x y => funext fun j => by
            by_cases h : j = i
            · subst h; simp only [Pi.single_eq_same, Pi.add_apply]
            · simp only [Pi.single_eq_of_ne h, Pi.add_apply, add_zero]
          map_smul' := fun r x => funext fun j => by
            dsimp only [RingHom.id_apply]
            by_cases h : j = i
            · subst h; simp only [Pi.single_eq_same, Pi.smul_apply]
            · simp only [Pi.single_eq_of_ne h, Pi.smul_apply, smul_zero] }
      naturality := fun {_ V} inc => ModuleCat.hom_ext (LinearMap.ext fun x => funext fun j => by
        let y : (M.val.obj V : Type) := M.val.map inc x
        change Pi.single (M := fun _ : ι => (M.val.obj V : Type)) i y j =
          M.val.map inc (Pi.single (M := fun _ : ι => _) i x j)
        by_cases hji : j = i
        · subst hji; rw [Pi.single_eq_same, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hji]
          exact (map_zero (M.val.map inc).hom).symm) }

noncomputable def powMk {X : Scheme.{0}} (ι : Type) {A M : X.Modules}
    (g : ι → (A ⟶ M)) : A ⟶ powSh ι M where
  val :=
    { app := fun U => ModuleCat.ofHom
        { toFun := fun a i => (g i).val.app U a
          map_add' := fun a b => funext fun i => map_add ((g i).val.app U).hom a b
          map_smul' := fun r a => funext fun i => ((g i).val.app U).hom.map_smul r a }
      naturality := fun {_ _} inc => ModuleCat.hom_ext (LinearMap.ext fun a => funext fun i =>
        PresheafOfModules.naturality_apply (g i).val inc a) }

lemma powSh_hom_ext {X : Scheme.{0}} {ι : Type} {A M : X.Modules}
    {f g : A ⟶ powSh ι M}
    (h : ∀ i : ι, f ≫ powProj ι M i = g ≫ powProj ι M i) : f = g :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun a => funext fun i =>
      ConcreteCategory.congr_hom (congrArg (fun k => k.val.app U) (h i)) a))

lemma powIncl_powProj {X : Scheme.{0}} (ι : Type) [DecidableEq ι]
    (M : X.Modules) (i j : ι) :
    powIncl ι M i ≫ powProj ι M j = if j = i then 𝟙 M else 0 := by
  by_cases h : j = i
  · subst h; rw [if_pos rfl]
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
      ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    exact Pi.single_eq_same (M := fun _ : ι => (M.val.obj U : Type)) j x
  · rw [if_neg h]
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
      ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    exact Pi.single_eq_of_ne (M := fun _ : ι => (M.val.obj U : Type)) h x

lemma pow_sum_proj_incl {X : Scheme.{0}} (ι : Type) [Fintype ι] [DecidableEq ι]
    (M : X.Modules) :
    (∑ i : ι, powProj ι M i ≫ powIncl ι M i) = 𝟙 (powSh ι M) := by
  refine powSh_hom_ext fun j => ?_
  rw [Preadditive.sum_comp, Category.id_comp]
  have hterm : ∀ i : ι, (powProj ι M i ≫ powIncl ι M i) ≫ powProj ι M j =
      if j = i then powProj ι M j else 0 := fun i => by
    rw [Category.assoc, powIncl_powProj]
    by_cases h : j = i
    · subst h; rw [if_pos rfl, if_pos rfl, Category.comp_id]
    · rw [if_neg h, if_neg h, Limits.comp_zero]
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, if_true]

noncomputable def powChartEquiv {X : Scheme.{0}} (ι : Type) {M : X.Modules}
    {V : X.Opens} {N : Type} [AddCommGroup N]
    [Module (X.ringCatSheaf.obj.obj (op V)) N]
    (eM : (M.val.obj (op V) : Type) ≃ₗ[X.ringCatSheaf.obj.obj (op V)] N) :
    ((powSh ι M).val.obj (op V) : Type) ≃ₗ[X.ringCatSheaf.obj.obj (op V)]
      (ι → N) :=
  LinearEquiv.piCongrRight fun _ => eM

lemma powSh_H_zero {X : Scheme.{0}} (ι : Type) [Fintype ι] (M : X.Modules)
    (k : ℕ) (hM : Subsingleton (Sheaf.H ((toAbX X).obj M) k)) :
    Subsingleton (Sheaf.H ((toAbX X).obj (powSh ι M)) k) := by
  classical
  refine Subsingleton.intro fun x y => sub_eq_zero.mp ?_
  let P := (toAbX X).obj (powSh ι M)
  let z : Sheaf.H P k := x - y
  let f : ι → (P ⟶ P) :=
    fun i => (toAbX X).map (powProj ι M i) ≫ (toAbX X).map (powIncl ι M i)
  have hid : (∑ i : ι, f i) = 𝟙 P := by
    rw [← (toAbX X).map_id, ← pow_sum_proj_incl ι M, Functor.map_sum]
    exact Finset.sum_congr rfl fun i _ => ((toAbX X).map_comp _ _).symm
  have hsum : ∀ s : Finset ι,
      z.comp (Abelian.Ext.mk₀ (∑ i ∈ s, f i)) (add_zero k) = 0 := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Abelian.Ext.mk₀_add, Abelian.Ext.comp_add, ih, add_zero]
      dsimp only [f]
      rw [← Abelian.Ext.mk₀_comp_mk₀,
        ← z.comp_assoc _ _ (add_zero k) (zero_add 0) (add_zero k),
        hM.elim (z.comp (Abelian.Ext.mk₀ ((toAbX X).map (powProj ι M a))) (add_zero k)) 0]
      exact @Abelian.Ext.zero_comp _ _ _ _ _ _ _ _ _
        (Abelian.Ext.mk₀ ((toAbX X).map (powIncl ι M a))) _ (add_zero k)
  have hfin := hsum Finset.univ
  rwa [hid, Abelian.Ext.comp_mk₀_id] at hfin

noncomputable def funcPowIso {X : Scheme.{0}} (F : X.Modules ⥤ X.Modules) [F.Additive]
    (ι : Type) [Fintype ι] {M M' : X.Modules} (eM : F.obj M ≅ M') :
    F.obj (powSh ι M) ≅ powSh ι M' := by
  classical
  refine
    { hom := powMk ι fun i => F.map (powProj ι M i) ≫ eM.hom
      inv := ∑ i : ι, powProj ι M' i ≫ eM.inv ≫ F.map (powIncl ι M i)
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · rw [Preadditive.comp_sum]
    have hterm : ∀ i : ι,
        (powMk ι fun j => F.map (powProj ι M j) ≫ eM.hom) ≫
          powProj ι M' i ≫ eM.inv ≫ F.map (powIncl ι M i) =
        F.map (powProj ι M i ≫ powIncl ι M i) := fun i => by
      have hp : (powMk ι fun j => F.map (powProj ι M j) ≫ eM.hom) ≫
          powProj ι M' i = F.map (powProj ι M i) ≫ eM.hom := rfl
      rw [← Category.assoc, hp, Category.assoc, ← Category.assoc eM.hom, eM.hom_inv_id,
        Category.id_comp, ← Functor.map_comp]
    rw [Finset.sum_congr rfl fun i _ => hterm i, ← Functor.map_sum, pow_sum_proj_incl,
      CategoryTheory.Functor.map_id]
  · refine powSh_hom_ext fun j => ?_
    rw [Category.id_comp, Category.assoc,
      show (powMk ι fun i => F.map (powProj ι M i) ≫ eM.hom) ≫
        powProj ι M' j = F.map (powProj ι M j) ≫ eM.hom from rfl,
      Preadditive.sum_comp]
    have hterm : ∀ i : ι,
        (powProj ι M' i ≫ eM.inv ≫ F.map (powIncl ι M i)) ≫
          F.map (powProj ι M j) ≫ eM.hom =
        if j = i then powProj ι M' j else 0 := fun i => by
      simp only [Category.assoc]
      rw [← Category.assoc (F.map (powIncl ι M i)), ← Functor.map_comp, powIncl_powProj]
      by_cases h : j = i
      · subst h
        rw [if_pos rfl, if_pos rfl, CategoryTheory.Functor.map_id, Category.id_comp,
          eM.inv_hom_id, Category.comp_id]
      · rw [if_neg h, if_neg h, Functor.map_zero, Limits.zero_comp, Limits.comp_zero,
          Limits.comp_zero]
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma funcPowIso_hom_proj {X : Scheme.{0}} (F : X.Modules ⥤ X.Modules) [F.Additive]
    (ι : Type) [Fintype ι] {M M' : X.Modules} (eM : F.obj M ≅ M') (i : ι) :
    (funcPowIso F ι eM).hom ≫ powProj ι M' i = F.map (powProj ι M i) ≫ eM.hom :=
  rfl

noncomputable def prodPresheaf {X : Scheme.{0}} (M N : X.Modules) :
    PresheafOfModules X.ringCatSheaf.obj where
  obj U := ModuleCat.of (X.ringCatSheaf.obj.obj U)
    (Prod (M.val.obj U : Type) (N.val.obj U : Type))
  map {_ V} inc := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map inc).hom).obj
      (ModuleCat.of (X.ringCatSheaf.obj.obj V)
        (Prod (M.val.obj V : Type) (N.val.obj V : Type))))
    { toFun := fun p => (M.val.map inc p.1, N.val.map inc p.2)
      map_add' := fun p q => Prod.ext (map_add (M.val.map inc).hom p.1 q.1)
        (map_add (N.val.map inc).hom p.2 q.2)
      map_smul' := fun r p => Prod.ext (PresheafOfModules.map_smul M.val inc r p.1)
        (PresheafOfModules.map_smul N.val inc r p.2) }
  map_id U := ModuleCat.hom_ext (LinearMap.ext fun p => Prod.ext
    (ConcreteCategory.congr_hom (M.val.map_id U) p.1)
    (ConcreteCategory.congr_hom (N.val.map_id U) p.2))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun p => Prod.ext
    (M.val.map_comp_apply f g p.1) (N.val.map_comp_apply f g p.2))

noncomputable def prodSh {X : Scheme.{0}} (M N : X.Modules) :
    X.Modules where
  val := prodPresheaf M N
  isSheaf := isSheaf_of_typeGluing (prodPresheaf M N) fun _ U sf hcomp => by
    obtain ⟨s₁, hs₁, hu₁⟩ := TopCat.Sheaf.existsUnique_gluing ⟨M.val.presheaf, M.isSheaf⟩ U
      (fun j => (sf j).1) (fun j₁ j₂ => congrArg Prod.fst (hcomp j₁ j₂))
    obtain ⟨s₂, hs₂, hu₂⟩ := TopCat.Sheaf.existsUnique_gluing ⟨N.val.presheaf, N.isSheaf⟩ U
      (fun j => (sf j).2) (fun j₁ j₂ => congrArg Prod.snd (hcomp j₁ j₂))
    exact ⟨(s₁, s₂), fun j => Prod.ext (hs₁ j) (hs₂ j),
      fun g hg => Prod.ext (hu₁ g.1 fun j => congrArg Prod.fst (hg j))
        (hu₂ g.2 fun j => congrArg Prod.snd (hg j))⟩

noncomputable def prodFst {X : Scheme.{0}} (M N : X.Modules) :
    prodSh M N ⟶ M where
  val :=
    { app := fun U => ModuleCat.ofHom
        { toFun := fun p : Prod (M.val.obj U : Type) (N.val.obj U : Type) => p.1
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      naturality := fun _ => rfl }

noncomputable def prodInl {X : Scheme.{0}} (M N : X.Modules) :
    M ⟶ prodSh M N where
  val :=
    { app := fun U => ModuleCat.ofHom
        { toFun := fun m : (M.val.obj U : Type) =>
            ((m, 0) : Prod (M.val.obj U : Type) (N.val.obj U : Type))
          map_add' := fun _ _ => Prod.ext rfl (add_zero 0).symm
          map_smul' := fun r _ => Prod.ext rfl (smul_zero r).symm }
      naturality := fun {_ _} inc => ModuleCat.hom_ext (LinearMap.ext fun _ =>
        Prod.ext rfl (map_zero (N.val.map inc).hom).symm) }

noncomputable def prodDesc {X : Scheme.{0}} {M N Z : X.Modules}
    (f : M ⟶ Z) (g : N ⟶ Z) : prodSh M N ⟶ Z where
  val :=
    { app := fun U => ModuleCat.ofHom
        { toFun := fun p : Prod (M.val.obj U : Type) (N.val.obj U : Type) =>
            f.val.app U p.1 + g.val.app U p.2
          map_add' := fun p q => by
            change f.val.app U (p.1 + q.1) + g.val.app U (p.2 + q.2) = _
            rw [map_add (f.val.app U).hom, map_add (g.val.app U).hom]; abel
          map_smul' := fun r p => by
            change f.val.app U (r • p.1) + g.val.app U (r • p.2) = _
            rw [(f.val.app U).hom.map_smul r p.1, (g.val.app U).hom.map_smul r p.2]
            exact (smul_add r _ _).symm }
      naturality := fun {_ _} inc => ModuleCat.hom_ext (LinearMap.ext fun p =>
        (congrArg₂ (· + ·) (PresheafOfModules.naturality_apply f.val inc p.1)
          (PresheafOfModules.naturality_apply g.val inc p.2)).trans
          (map_add (Z.val.map inc).hom _ _).symm) }

lemma prodSh_H_nontrivial_left {X : Scheme.{0}} (M N : X.Modules) (k : ℕ)
    (hM : Nontrivial (Sheaf.H ((toAbX X).obj M) k)) :
    Nontrivial (Sheaf.H ((toAbX X).obj (prodSh M N)) k) := by
  obtain ⟨x, y, hxy⟩ := hM
  let ι : (toAbX X).obj M ⟶ (toAbX X).obj (prodSh M N) := (toAbX X).map (prodInl M N)
  let π : (toAbX X).obj (prodSh M N) ⟶ (toAbX X).obj M := (toAbX X).map (prodFst M N)
  have hιπ : ι ≫ π = 𝟙 _ := by
    rw [← (toAbX X).map_comp]; exact (toAbX X).map_id M
  refine ⟨⟨x.comp (Abelian.Ext.mk₀ ι) (add_zero k),
    y.comp (Abelian.Ext.mk₀ ι) (add_zero k), fun h => hxy ?_⟩⟩
  have h1 : (x.comp (Abelian.Ext.mk₀ ι) (add_zero k)).comp (Abelian.Ext.mk₀ π) (add_zero k) =
      (y.comp (Abelian.Ext.mk₀ ι) (add_zero k)).comp (Abelian.Ext.mk₀ π) (add_zero k) :=
    congrArg (fun z => z.comp (Abelian.Ext.mk₀ π) (add_zero k)) h
  rw [x.comp_assoc _ _ (add_zero k) (zero_add 0) (add_zero k),
    y.comp_assoc _ _ (add_zero k) (zero_add 0) (add_zero k),
    Abelian.Ext.mk₀_comp_mk₀, hιπ, Abelian.Ext.comp_mk₀_id, Abelian.Ext.comp_mk₀_id] at h1
  exact h1

/-! #### Universal chart-split cokernel lemma and vector-bundle criterion -/

lemma cokernel_π_locally_surjective {X : Scheme.{0}} {A B : X.Modules}
    (f : A ⟶ B) (W : X.Opens) (y : (cokernel f).val.obj (op W))
    (x : X.toTopCat) (hx : x ∈ W) :
    ∃ (W' : X.Opens) (hle : W' ≤ W), x ∈ W' ∧
      ∃ b : B.val.obj (op W'),
        (cokernel.π f).val.app (op W') b = (cokernel f).val.map (homOfLE hle).op y := by
  let C : X.Modules := cokernel f
  let π : B ⟶ C := cokernel.π f
  let pred : ∀ U : X.Opens, C.val.obj (op U) → Prop := fun U c =>
    ∀ z ∈ U, ∃ (V : X.Opens) (hle : V ≤ U), z ∈ V ∧
      ∃ b : B.val.obj (op V), π.val.app (op V) b = C.val.map (homOfLE hle).op c
  let sub : ∀ U : X.Opensᵒᵖ, Submodule (X.ringCatSheaf.obj.obj U) (C.val.obj U) := fun U =>
    { carrier := {c | pred U.unop c}
      zero_mem' := fun z hz => ⟨U.unop, le_rfl, hz, 0,
        (map_zero (π.val.app (op U.unop)).hom).trans (map_zero (C.val.map _).hom).symm⟩
      add_mem' := fun {c₁ c₂} h₁ h₂ z hz => by
        obtain ⟨V₁, hle₁, hz₁, b₁, hb₁⟩ := h₁ z hz
        obtain ⟨V₂, hle₂, hz₂, b₂, hb₂⟩ := h₂ z hz
        let V : X.Opens := V₁ ⊓ V₂
        refine ⟨V, le_trans inf_le_left hle₁, ⟨hz₁, hz₂⟩,
          B.val.map (homOfLE inf_le_left).op b₁ + B.val.map (homOfLE inf_le_right).op b₂, ?_⟩
        let b₁' : B.val.obj (op V) := B.val.map (homOfLE inf_le_left).op b₁
        let b₂' : B.val.obj (op V) := B.val.map (homOfLE inf_le_right).op b₂
        refine (map_add (π.val.app (op V)).hom b₁' b₂').trans ?_
        rw [PresheafOfModules.naturality_apply π.val (homOfLE inf_le_left).op b₁,
          PresheafOfModules.naturality_apply π.val (homOfLE inf_le_right).op b₂, hb₁, hb₂]
        have h1' : C.val.map (homOfLE (inf_le_left : V ≤ V₁)).op (C.val.map (homOfLE hle₁).op c₁) =
            C.val.map (homOfLE (le_trans inf_le_left hle₁ : V ≤ U.unop)).op c₁ :=
          (C.val.map_comp_apply (homOfLE hle₁).op (homOfLE (inf_le_left : V ≤ V₁)).op c₁).symm
        have h2a : C.val.map (homOfLE (inf_le_right : V ≤ V₂)).op (C.val.map (homOfLE hle₂).op c₂) =
            C.val.map (homOfLE (le_trans inf_le_right hle₂ : V ≤ U.unop)).op c₂ :=
          (C.val.map_comp_apply (homOfLE hle₂).op (homOfLE (inf_le_right : V ≤ V₂)).op c₂).symm
        have h2' : C.val.map (homOfLE (inf_le_right : V ≤ V₂)).op (C.val.map (homOfLE hle₂).op c₂) =
            C.val.map (homOfLE (le_trans inf_le_left hle₁ : V ≤ U.unop)).op c₂ := h2a
        exact (congrArg₂ (fun u v : C.val.obj (op V) => u + v) h1' h2').trans
          (map_add (C.val.map (homOfLE (le_trans inf_le_left hle₁ : V ≤ U.unop)).op).hom
            c₁ c₂).symm
      smul_mem' := fun r {c} hc z hz => by
        obtain ⟨V, hle, hzV, b, hb⟩ := hc z hz
        refine ⟨V, hle, hzV, X.ringCatSheaf.obj.map (homOfLE hle).op r • b, ?_⟩
        exact ((π.val.app (op V)).hom.map_smul _ b).trans
          ((congrArg _ hb).trans (PresheafOfModules.map_smul C.val (homOfLE hle).op r c).symm) }
  let imPre : PresheafOfModules X.ringCatSheaf.obj :=
    { obj := fun U => ModuleCat.of (X.ringCatSheaf.obj.obj U) (sub U)
      map := fun {_ U₂} inc => ModuleCat.ofHom
        (Y := (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map inc).hom).obj
          (ModuleCat.of (X.ringCatSheaf.obj.obj U₂) (sub U₂)))
        { toFun := fun c => ⟨C.val.map inc c.1, fun z hz => by
            obtain ⟨V, hle, hzV, b, hb⟩ := c.2 z (inc.unop.le hz)
            refine ⟨U₂.unop ⊓ V, inf_le_left, ⟨hz, hzV⟩,
              B.val.map (homOfLE inf_le_right).op b, ?_⟩
            exact (PresheafOfModules.naturality_apply π.val (homOfLE inf_le_right).op b).trans
              ((congrArg _ hb).trans
                (mod_res_comm C.val (homOfLE inf_le_right) (homOfLE hle)
                  (homOfLE inf_le_left) inc.unop c.1))⟩
          map_add' := fun c₁ c₂ => Subtype.ext (map_add (C.val.map inc).hom c₁.1 c₂.1)
          map_smul' := fun r c => Subtype.ext (PresheafOfModules.map_smul C.val inc r c.1) }
      map_id := fun U => ModuleCat.hom_ext (LinearMap.ext fun c =>
        Subtype.ext (ConcreteCategory.congr_hom (C.val.map_id U) c.1))
      map_comp := fun g₁ g₂ => ModuleCat.hom_ext (LinearMap.ext fun c =>
        Subtype.ext (C.val.map_comp_apply g₁ g₂ c.1)) }
  let imSh : X.Modules :=
    { val := imPre
      isSheaf := isSheaf_of_typeGluing imPre fun _ U sf hcomp => by
        let Csh : TopCat.Sheaf Type X.toTopCat :=
          ⟨C.val.presheaf ⋙ forget AddCommGrpCat.{0},
            (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat.{0})
              C.val.presheaf).mp C.isSheaf⟩
        obtain ⟨c, hc, hu⟩ := TopCat.Sheaf.existsUnique_gluing Csh U
          (fun j => (sf j).1) (fun j₁ j₂ => by exact congrArg Subtype.val (hcomp j₁ j₂))
        have hcp : pred (iSup U) c := fun z hz => by
          obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hz
          obtain ⟨V, hle, hzV, b, hb⟩ := (sf j).2 z hj
          refine ⟨V, le_trans hle (Opens.leSupr U j).le, hzV, b, hb.trans ?_⟩
          have hcj : C.val.map (Opens.leSupr U j).op c = (sf j).1 := hc j
          exact (congrArg (C.val.map (homOfLE hle).op) hcj.symm).trans
            (C.val.map_comp_apply (Opens.leSupr U j).op (homOfLE hle).op c).symm
        exact ⟨⟨c, hcp⟩, fun j => Subtype.ext (hc j),
          fun g hg => Subtype.ext (hu g.1 fun j => congrArg Subtype.val (hg j))⟩ }
  let ι : imSh ⟶ C :=
    { val := { app := fun U => ModuleCat.ofHom (sub U).subtype, naturality := fun _ => rfl } }
  let π' : B ⟶ imSh :=
    { val :=
        { app := fun U => ModuleCat.ofHom
            { toFun := fun b => ⟨π.val.app U b, fun z hz =>
                ⟨U.unop, le_rfl, hz, b,
                  (ConcreteCategory.congr_hom (C.val.map_id (op U.unop)) _).symm⟩⟩
              map_add' := fun b₁ b₂ => Subtype.ext (map_add (π.val.app U).hom b₁ b₂)
              map_smul' := fun r b => Subtype.ext ((π.val.app U).hom.map_smul r b) }
          naturality := fun {_ _} inc => ModuleCat.hom_ext (LinearMap.ext fun b =>
            Subtype.ext (PresheafOfModules.naturality_apply π.val inc b)) } }
  have hf0 : f ≫ π' = 0 := SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun a => Subtype.ext
      (ConcreteCategory.congr_hom (congrArg (fun k => k.val.app U) (cokernel.condition f)) a)))
  let ret : C ⟶ imSh := cokernel.desc f π' hf0
  have hret : ret ≫ ι = 𝟙 C := (cancel_epi π).mp (by
    rw [← Category.assoc, cokernel.π_desc, Category.comp_id]; rfl)
  have hy : (ret.val.app (op W) y).1 = y :=
    ConcreteCategory.congr_hom (congrArg (fun k => k.val.app (op W)) hret) y
  rw [← hy]
  exact (ret.val.app (op W) y).2 x hx

/-- Pushforward of `J → O_{U₀}` to `P^4_K` as an `O_{P^4_K}`-module. -/
structure ChartPowSec {X : Scheme.{0}} (U₀ : X.Opens) (J : Type)
    (U : X.Opensᵒᵖ) where
  fn : J → (X.ringCatSheaf.obj.obj (op (U.unop ⊓ U₀)) : Type)

noncomputable local instance chartPowAddCommGrp {X : Scheme.{0}} (U₀ : X.Opens) (J : Type)
    (U : X.Opensᵒᵖ) : AddCommGroup (ChartPowSec U₀ J U) where
  zero := ⟨0⟩
  add a b := ⟨a.fn + b.fn⟩
  neg a := ⟨-a.fn⟩
  nsmul n a := ⟨n • a.fn⟩
  zsmul n a := ⟨n • a.fn⟩
  add_assoc _ _ _ := congrArg ChartPowSec.mk (add_assoc _ _ _)
  zero_add _ := congrArg ChartPowSec.mk (zero_add _)
  add_zero _ := congrArg ChartPowSec.mk (add_zero _)
  neg_add_cancel _ := congrArg ChartPowSec.mk (neg_add_cancel _)
  add_comm _ _ := congrArg ChartPowSec.mk (add_comm _ _)
  nsmul_zero _ := congrArg ChartPowSec.mk (zero_nsmul _)
  nsmul_succ n a := congrArg ChartPowSec.mk (succ_nsmul a.fn n)
  zsmul_zero' _ := congrArg ChartPowSec.mk (zero_zsmul _)
  zsmul_succ' n a := congrArg ChartPowSec.mk (SubNegMonoid.zsmul_succ' n a.fn)
  zsmul_neg' n a := congrArg ChartPowSec.mk (SubNegMonoid.zsmul_neg' n a.fn)

noncomputable local instance chartPowModule {X : Scheme.{0}} (U₀ : X.Opens) (J : Type)
    (U : X.Opensᵒᵖ) :
    Module (X.ringCatSheaf.obj.obj U) (ChartPowSec U₀ J U) where
  smul r a := ⟨fun j => X.ringCatSheaf.obj.map
    (homOfLE (inf_le_left : U.unop ⊓ U₀ ≤ U.unop)).op r * a.fn j⟩
  one_smul a := congrArg ChartPowSec.mk (funext fun j =>
    (congrArg (· * a.fn j) (map_one (X.ringCatSheaf.obj.map _).hom)).trans
      (one_mul _))
  mul_smul r s a := congrArg ChartPowSec.mk (funext fun j =>
    (congrArg (· * a.fn j) (map_mul (X.ringCatSheaf.obj.map _).hom r s)).trans
      (mul_assoc _ _ _))
  smul_zero _ := congrArg ChartPowSec.mk (funext fun _ => mul_zero _)
  smul_add _ _ _ := congrArg ChartPowSec.mk (funext fun _ => mul_add _ _ _)
  add_smul r s a := congrArg ChartPowSec.mk (funext fun j =>
    (congrArg (· * a.fn j) (map_add (X.ringCatSheaf.obj.map _).hom r s)).trans
      (add_mul _ _ _))
  zero_smul a := congrArg ChartPowSec.mk (funext fun j =>
    (congrArg (· * a.fn j) (map_zero (X.ringCatSheaf.obj.map _).hom)).trans
      (zero_mul _))

noncomputable def chartPowPresheaf {X : Scheme.{0}} (U₀ : X.Opens) (J : Type) :
    PresheafOfModules X.ringCatSheaf.obj where
  obj U := ModuleCat.of (X.ringCatSheaf.obj.obj U) (ChartPowSec U₀ J U)
  map {U₁ U₂} inc := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map inc).hom).obj
      (ModuleCat.of (X.ringCatSheaf.obj.obj U₂) (ChartPowSec U₀ J U₂)))
    { toFun := fun s => ⟨fun j => X.ringCatSheaf.obj.map
        (homOfLE (inf_le_inf_right (U₀) inc.unop.le)).op (s.fn j)⟩
      map_add' := fun s t => congrArg ChartPowSec.mk (funext fun j => map_add _ (s.fn j) (t.fn j))
      map_smul' := fun r s => congrArg ChartPowSec.mk (funext fun j => by
        change X.ringCatSheaf.obj.map _ (X.ringCatSheaf.obj.map _ r * s.fn j) =
          X.ringCatSheaf.obj.map _ (X.ringCatSheaf.obj.map inc r) *
            X.ringCatSheaf.obj.map _ (s.fn j)
        rw [map_mul, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
        exact congrArg (· * _)
          (congrArg (fun h => X.ringCatSheaf.obj.map h r) (Quiver.Hom.unop_inj rfl))) }
  map_id U := ModuleCat.hom_ext (LinearMap.ext fun s => congrArg ChartPowSec.mk (funext fun j => by
    have hid : (homOfLE (inf_le_inf_right (U₀) (𝟙 U).unop.le)).op =
        𝟙 (op (U.unop ⊓ U₀)) := Quiver.Hom.unop_inj rfl
    change X.ringCatSheaf.obj.map _ (s.fn j) = s.fn j
    rw [hid, X.ringCatSheaf.obj.map_id]; rfl))
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun s => congrArg ChartPowSec.mk
    (funext fun j => Functor.map_comp_apply X.ringCatSheaf.obj _ _ (s.fn j)))

noncomputable def chartPowSh {X : Scheme.{0}} (U₀ : X.Opens) (J : Type) :
    X.Modules where
  val := chartPowPresheaf U₀ J
  isSheaf := isSheaf_of_typeGluing (chartPowPresheaf U₀ J) fun ι U sf hcomp => by
    let Rsh : TopCat.Sheaf Type X.toTopCat :=
      ⟨X.ringCatSheaf.obj ⋙ forget RingCat.{0},
        (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget RingCat.{0})
          X.ringCatSheaf.obj).mp X.ringCatSheaf.property⟩
    have hcov : ∀ x ∈ (iSup U) ⊓ U₀,
        x ∈ ⨆ i : ι, U i ⊓ U₀ := fun x ⟨hx1, hx2⟩ => by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx1
      exact Opens.mem_iSup.mpr ⟨i, hi, hx2⟩
    have hgl : ∀ j : J,
        ∃! s : (X.ringCatSheaf.obj.obj (op (iSup U ⊓ U₀)) : Type), ∀ i : ι,
          X.ringCatSheaf.obj.map
            (homOfLE (inf_le_inf_right (U₀) (Opens.leSupr U i).le)).op s =
            (sf i).fn j := fun j => by
      exact TopCat.Sheaf.existsUnique_gluing' Rsh (fun i => U i ⊓ U₀)
        (iSup U ⊓ U₀)
        (fun i => homOfLE (inf_le_inf_right _ (Opens.leSupr U i).le)) hcov
        (fun i => (sf i).fn j)
        (fun i₁ i₂ => by
          have hij : Rsh.obj.map (homOfLE (inf_le_inf_right (U₀)
                (inf_le_left : U i₁ ⊓ U i₂ ≤ U i₁))).op ((sf i₁).fn j) =
              Rsh.obj.map (homOfLE (inf_le_inf_right (U₀)
                (inf_le_right : U i₁ ⊓ U i₂ ≤ U i₂))).op ((sf i₂).fn j) :=
            congrFun (congrArg ChartPowSec.fn (hcomp i₁ i₂)) j
          let eqV : (U i₁ ⊓ U₀) ⊓ (U i₂ ⊓ U₀) ⟶
              (U i₁ ⊓ U i₂) ⊓ U₀ :=
            homOfLE (le_inf (le_inf (le_trans inf_le_left inf_le_left)
              (le_trans inf_le_right inf_le_left)) (le_trans inf_le_left inf_le_right))
          have h' := congrArg (Rsh.obj.map eqV.op) hij
          rw [← Rsh.obj.map_comp_apply, ← Rsh.obj.map_comp_apply] at h'
          exact h')
    exact ⟨⟨fun j => (hgl j).choose⟩,
      fun i => congrArg ChartPowSec.mk (funext fun j => (hgl j).choose_spec.1 i),
      fun g hg => congrArg ChartPowSec.mk (funext fun j =>
        (hgl j).unique (fun i => congrFun (congrArg ChartPowSec.fn (hg i)) j)
          (hgl j).choose_spec.1)⟩

/-- Package of compatible local projections/sections computing `(cokernel f)(V) ≃ₗ (J → O_X(V))`
for all `V ≤ U₀`. -/
structure ChartCokerData {X : Scheme.{0}} {A B : X.Modules} (f : A ⟶ B)
    (U₀ : X.Opens) (J : Type) where
  p : ∀ {V : X.Opens}, V ≤ U₀ →
    (B.val.obj (op V) : Type) →ₗ[X.ringCatSheaf.obj.obj (op V)]
      (J → (X.ringCatSheaf.obj.obj (op V) : Type))
  sec : ∀ {V : X.Opens}, V ≤ U₀ →
    (J → (X.ringCatSheaf.obj.obj (op V) : Type)) →ₗ[
      X.ringCatSheaf.obj.obj (op V)] (B.val.obj (op V) : Type)
  p_nat : ∀ {V₁ V₂ : X.Opens} (hle : V₁ ≤ V₂) (hV₂ : V₂ ≤ U₀)
    (b : B.val.obj (op V₂)) (j : J),
    p (le_trans hle hV₂) (B.val.map (homOfLE hle).op b) j =
      X.ringCatSheaf.obj.map (homOfLE hle).op (p hV₂ b j)
  p_comp_f : ∀ {V : X.Opens} (hV : V ≤ U₀) (a : A.val.obj (op V)),
    p hV (f.val.app (op V) a) = 0
  p_sec : ∀ {V : X.Opens} (hV : V ≤ U₀)
    (c : J → (X.ringCatSheaf.obj.obj (op V) : Type)),
    p hV (sec hV c) = c
  decomp : ∀ {V : X.Opens} (hV : V ≤ U₀) (b : B.val.obj (op V)),
    ∃ a : A.val.obj (op V), f.val.app (op V) a + sec hV (p hV b) = b

noncomputable def ChartCokerData.descHom {X : Scheme.{0}} {A B : X.Modules}
    {f : A ⟶ B} {U₀ : X.Opens} {J : Type} (D : ChartCokerData f U₀ J) :
    cokernel f ⟶ chartPowSh U₀ J :=
  let P : B ⟶ chartPowSh U₀ J :=
    { val :=
        { app := fun U => ModuleCat.ofHom
            { toFun := fun b => ⟨D.p (inf_le_right : U.unop ⊓ U₀ ≤ U₀)
                (B.val.map (homOfLE inf_le_left).op b)⟩
              map_add' := fun b₁ b₂ => congrArg ChartPowSec.mk <|
                (congrArg (D.p inf_le_right) (map_add (B.val.map _).hom b₁ b₂)).trans
                  (map_add (D.p inf_le_right) _ _)
              map_smul' := fun r b => congrArg ChartPowSec.mk <|
                (congrArg (D.p inf_le_right) (PresheafOfModules.map_smul B.val _ r b)).trans
                  ((D.p inf_le_right).map_smul _ _) }
          naturality := fun {U₁ U₂} inc => ModuleCat.hom_ext (LinearMap.ext fun b =>
            congrArg ChartPowSec.mk (funext fun j => by
              let b₂ : B.val.obj U₂ := B.val.map inc b
              have hres : B.val.map (homOfLE (inf_le_left : U₂.unop ⊓ U₀ ≤ _)).op b₂ =
                B.val.map (homOfLE (inf_le_inf_right (U₀) inc.unop.le)).op
                  (B.val.map (homOfLE (inf_le_left : U₁.unop ⊓ U₀ ≤ _)).op b) :=
                mod_res_comm B.val (homOfLE inf_le_left) inc.unop
                  (homOfLE (inf_le_inf_right _ inc.unop.le)) (homOfLE inf_le_left) b
              exact (congrArg (fun u => D.p inf_le_right u j) hres).trans
                (D.p_nat (inf_le_inf_right _ inc.unop.le) inf_le_right _ j))) } }
  have hfP : f ≫ P = 0 := SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun a => congrArg ChartPowSec.mk (by
      change D.p inf_le_right (B.val.map (homOfLE inf_le_left).op (f.val.app U a)) = 0
      rw [← PresheafOfModules.naturality_apply f.val (homOfLE inf_le_left).op a]
      exact D.p_comp_f inf_le_right _)))
  cokernel.desc f P hfP

lemma ChartCokerData.descHom_π {X : Scheme.{0}} {A B : X.Modules}
    {f : A ⟶ B} {U₀ : X.Opens} {J : Type} (D : ChartCokerData f U₀ J)
    (W : X.Opens) (b : B.val.obj (op W)) (j : J) :
    (D.descHom.val.app (op W) ((cokernel.π f).val.app (op W) b)).fn j =
      D.p (inf_le_right : W ⊓ U₀ ≤ U₀)
        (B.val.map (homOfLE inf_le_left).op b) j :=
  congrFun (congrArg ChartPowSec.fn (ConcreteCategory.congr_hom
    (congrArg (fun k => k.val.app (op W))
      (cokernel.π_desc f _ _ : cokernel.π f ≫ D.descHom = _)) b)) j

noncomputable def ChartCokerData.equiv {X : Scheme.{0}} {A B : X.Modules}
    {f : A ⟶ B} {U₀ : X.Opens} {J : Type} (D : ChartCokerData f U₀ J)
    {V : X.Opens} (hV : V ≤ U₀) :
    ((cokernel f).val.obj (op V) : Type) ≃ₗ[X.ringCatSheaf.obj.obj (op V)]
      (J → (X.ringCatSheaf.obj.obj (op V) : Type)) := by
  have hinf : V ⊓ U₀ = V := inf_eq_left.mpr hV
  let toF : ((cokernel f).val.obj (op V) : Type) →ₗ[X.ringCatSheaf.obj.obj (op V)]
      (J → (X.ringCatSheaf.obj.obj (op V) : Type)) :=
    { toFun := fun y j => X.ringCatSheaf.obj.map (eqToHom hinf.symm).op
        ((D.descHom.val.app (op V) y).fn j)
      map_add' := fun y₁ y₂ => funext fun j => by
        change X.ringCatSheaf.obj.map _ ((D.descHom.val.app (op V) (y₁ + y₂)).fn j) = _
        rw [map_add]; exact map_add _ _ _
      map_smul' := fun r y => funext fun j => by
        have hsm := congrFun (congrArg ChartPowSec.fn
          ((D.descHom.val.app (op V)).hom.map_smul r y)) j
        change X.ringCatSheaf.obj.map (eqToHom hinf.symm).op
          ((D.descHom.val.app (op V) (r • y)).fn j) = _
        rw [hsm]
        change X.ringCatSheaf.obj.map (eqToHom hinf.symm).op
          (X.ringCatSheaf.obj.map (homOfLE inf_le_left).op r *
            (D.descHom.val.app (op V) y).fn j) = _
        rw [map_mul, ← Functor.map_comp_apply]
        have hid : (homOfLE (inf_le_left : V ⊓ U₀ ≤ V)).op ≫ (eqToHom hinf.symm).op =
            𝟙 (op V) := Quiver.Hom.unop_inj rfl
        rw [hid, X.ringCatSheaf.obj.map_id]; rfl }
  have htoF_π : ∀ {W : X.Opens} (hW : W ≤ U₀) (b : B.val.obj (op W)) (j : J),
      X.ringCatSheaf.obj.map (eqToHom (inf_eq_left.mpr hW).symm).op
        ((D.descHom.val.app (op W) ((cokernel.π f).val.app (op W) b)).fn j) =
      D.p hW b j := fun {W} hW b j => by
    rw [D.descHom_π W b j, D.p_nat (inf_le_left : W ⊓ U₀ ≤ W) hW b j,
      ← Functor.map_comp_apply]
    have hid : (homOfLE (inf_le_left : W ⊓ U₀ ≤ W)).op ≫
        (eqToHom (inf_eq_left.mpr hW).symm).op = 𝟙 (op W) := Quiver.Hom.unop_inj rfl
    rw [hid, X.ringCatSheaf.obj.map_id]; rfl
  let invF : (J → (X.ringCatSheaf.obj.obj (op V) : Type)) →ₗ[X.ringCatSheaf.obj.obj (op V)]
      ((cokernel f).val.obj (op V) : Type) :=
    ((cokernel.π f).val.app (op V)).hom.comp (D.sec hV)
  refine LinearEquiv.ofLinearMap toF invF
    (LinearMap.ext fun c => funext fun j => (htoF_π hV (D.sec hV c) j).trans
      (congrFun (D.p_sec hV c) j))
    (LinearMap.ext fun y => ?_)
  let y' : (cokernel f).val.obj (op V) := invF (toF y)
  have hloc : ∀ x : V, ∃ (W : X.Opens) (hle : W ≤ V), x.1 ∈ W ∧
      (cokernel f).val.map (homOfLE hle).op y' =
        (cokernel f).val.map (homOfLE hle).op y := fun x => by
    obtain ⟨W, hle, hxW, b, hb⟩ := cokernel_π_locally_surjective f V y x.1 x.2
    have hW : W ≤ U₀ := le_trans hle hV
    refine ⟨W, hle, hxW, ?_⟩
    have h1 : (cokernel f).val.map (homOfLE hle).op y' =
        (cokernel.π f).val.app (op W) (B.val.map (homOfLE hle).op (D.sec hV (toF y))) :=
      (PresheafOfModules.naturality_apply (cokernel.π f).val (homOfLE hle).op _).symm
    have hp_eq : D.p hW (B.val.map (homOfLE hle).op (D.sec hV (toF y))) = D.p hW b := by
      ext j
      rw [D.p_nat hle hV _ j, D.p_sec hV (toF y), ← htoF_π hW b j, hb]
      have hn := congrFun (congrArg ChartPowSec.fn
        (PresheafOfModules.naturality_apply D.descHom.val (homOfLE hle).op y)) j
      change X.ringCatSheaf.obj.map (homOfLE hle).op
          (X.ringCatSheaf.obj.map (eqToHom hinf.symm).op ((D.descHom.val.app (op V) y).fn j)) =
        X.ringCatSheaf.obj.map (eqToHom (inf_eq_left.mpr hW).symm).op
          ((D.descHom.val.app (op W) ((cokernel f).val.map (homOfLE hle).op y)).fn j)
      rw [hn]
      change _ = X.ringCatSheaf.obj.map _ (X.ringCatSheaf.obj.map _ _)
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
      exact congrArg (fun k => X.ringCatSheaf.obj.map k _) (Quiver.Hom.unop_inj rfl)
    let b' : B.val.obj (op W) := B.val.map (homOfLE hle).op (D.sec hV (toF y))
    obtain ⟨a, ha⟩ := D.decomp hW (b' - b)
    have hp0 : D.p hW (b' - b) = 0 := by
      rw [map_sub (D.p hW), hp_eq, sub_self]
    rw [hp0, map_zero (D.sec hW), add_zero] at ha
    have hπ0 : (cokernel.π f).val.app (op W) (f.val.app (op W) a) = 0 :=
      ConcreteCategory.congr_hom (congrArg (fun k => k.val.app (op W)) (cokernel.condition f)) a
    have hsub0 : (cokernel.π f).val.app (op W) b' - (cokernel.π f).val.app (op W) b = 0 := by
      rw [← map_sub ((cokernel.π f).val.app (op W)).hom, ← ha, hπ0]
    exact h1.trans ((sub_eq_zero.mp hsub0).trans hb)
  choose W hle hxW heq using hloc
  let Csh : TopCat.Sheaf Type X.toTopCat :=
    ⟨(cokernel f).val.presheaf ⋙ forget AddCommGrpCat.{0},
      (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat.{0})
        (cokernel f).val.presheaf).mp (cokernel f).isSheaf⟩
  exact (TopCat.Sheaf.existsUnique_gluing' Csh
    W V (fun x => homOfLE (hle x))
    (fun z hz => Opens.mem_iSup.mpr ⟨⟨z, hz⟩, hxW ⟨z, hz⟩⟩)
    (fun x => (cokernel f).val.map (homOfLE (hle x)).op y)
    (fun x₁ x₂ => mod_res_comp (cokernel f).val inf_le_left (hle x₁) inf_le_right (hle x₂) y)
    |>.unique (fun x => by exact heq x) fun _ => rfl)

lemma ChartCokerData.equiv_π {X : Scheme.{0}} {A B : X.Modules}
    {f : A ⟶ B} {U₀ : X.Opens} {J : Type} (D : ChartCokerData f U₀ J)
    {V : X.Opens} (hV : V ≤ U₀) (b : B.val.obj (op V)) :
    D.equiv hV ((cokernel.π f).val.app (op V) b) = D.p hV b := by
  ext j
  change X.ringCatSheaf.obj.map (eqToHom (inf_eq_left.mpr hV).symm).op
    ((D.descHom.val.app (op V) ((cokernel.π f).val.app (op V) b)).fn j) = D.p hV b j
  rw [D.descHom_π V b j, D.p_nat (inf_le_left : V ⊓ U₀ ≤ V) hV b j,
    ← Functor.map_comp_apply]
  have hid : (homOfLE (inf_le_left : V ⊓ U₀ ≤ V)).op ≫
      (eqToHom (inf_eq_left.mpr hV).symm).op = 𝟙 (op V) := Quiver.Hom.unop_inj rfl
  rw [hid, X.ringCatSheaf.obj.map_id]; rfl

lemma ChartCokerData.equiv_symm {X : Scheme.{0}} {A B : X.Modules}
    {f : A ⟶ B} {U₀ : X.Opens} {J : Type} (D : ChartCokerData f U₀ J)
    {V : X.Opens} (hV : V ≤ U₀)
    (c : J → (X.ringCatSheaf.obj.obj (op V) : Type)) :
    (D.equiv hV).symm c = (cokernel.π f).val.app (op V) (D.sec hV c) :=
  rfl

lemma ChartCokerData.equiv_nat {X : Scheme.{0}} {A B : X.Modules}
    {f : A ⟶ B} {U₀ : X.Opens} {J : Type} (D : ChartCokerData f U₀ J)
    {V₁ V₂ : X.Opens} (hle : V₁ ≤ V₂) (hV₂ : V₂ ≤ U₀)
    (y : (cokernel f).val.obj (op V₂)) (j : J) :
    D.equiv (le_trans hle hV₂) ((cokernel f).val.map (homOfLE hle).op y) j =
      X.ringCatSheaf.obj.map (homOfLE hle).op (D.equiv hV₂ y j) := by
  have hn := congrFun (congrArg ChartPowSec.fn
    (PresheafOfModules.naturality_apply D.descHom.val (homOfLE hle).op y)) j
  change X.ringCatSheaf.obj.map (eqToHom (inf_eq_left.mpr (le_trans hle hV₂)).symm).op
      ((D.descHom.val.app (op V₁) ((cokernel f).val.map (homOfLE hle).op y)).fn j) =
    X.ringCatSheaf.obj.map (homOfLE hle).op
      (X.ringCatSheaf.obj.map (eqToHom (inf_eq_left.mpr hV₂).symm).op
        ((D.descHom.val.app (op V₂) y).fn j))
  rw [hn]
  change X.ringCatSheaf.obj.map _ (X.ringCatSheaf.obj.map _ _) = _
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
  exact congrArg (fun k => X.ringCatSheaf.obj.map k _) (Quiver.Hom.unop_inj rfl)

lemma shortExact_of_chartCokerData {X : Scheme.{0}} {ch : Fin 5 → X.Opens}
    (hcov : ∀ W : X.Opens, W ≤ ⨆ m : Fin 5, W ⊓ ch m) {A B : X.Modules}
    (f : A ⟶ B) {J : Fin 5 → Type} (D : ∀ m : Fin 5, ChartCokerData f (ch m) (J m))
    (hinj : ∀ (m : Fin 5) (V : X.Opens), V ≤ ch m → Function.Injective (f.val.app (op V))) :
    (ShortComplex.mk ((toAbX X).map f) ((toAbX X).map (cokernel.π f))
      (((toAbX X).map_comp f (cokernel.π f)).symm.trans
        ((congrArg _ (cokernel.condition f)).trans ((toAbX X).map_zero _ _)))).ShortExact :=
  sheaf_shortExact_of_chart_exact hcov f (cokernel.π f) (cokernel.condition f) hinj
    (fun m V hV y => ⟨(D m).sec hV ((D m).equiv hV y),
      (D m).equiv hV |>.symm_apply_apply y⟩)
    (fun m V hV b hb => by
      have hp0 : (D m).p hV b = 0 := by
        rw [← (D m).equiv_π hV b, hb, map_zero]
      obtain ⟨a, ha⟩ := (D m).decomp hV b
      rw [hp0, map_zero, add_zero] at ha
      exact ⟨a, ha⟩)

/-- A module `F` with natural local trivializations `F(V) ≃ₗ (Fin d → O_X(V))` on all `V ≤ U_m`
is an algebraic vector bundle of constant rank `d` on `P^4_K`. -/
lemma isVectorBundle_of_chartFree {X : Scheme.{0}} {ch : Fin 5 → X.Opens}
    (hcov : ∀ W : X.Opens, W ≤ ⨆ m : Fin 5, W ⊓ ch m) (F : X.Modules) (d : ℕ)
    (e : ∀ (m : Fin 5) {V : X.Opens}, V ≤ ch m →
      (F.val.obj (op V) : Type) ≃ₗ[X.ringCatSheaf.obj.obj (op V)]
        (Fin d → (X.ringCatSheaf.obj.obj (op V) : Type)))
    (he_nat : ∀ (m : Fin 5) {V₁ V₂ : X.Opens} (hle : V₁ ≤ V₂)
      (hV₂ : V₂ ≤ ch m) (s : F.val.obj (op V₂)) (i : Fin d),
      e m (le_trans hle hV₂) (F.val.map (homOfLE hle).op s) i =
        X.ringCatSheaf.obj.map (homOfLE hle).op (e m hV₂ s i)) :
    OMA.S_mo_386860.IsVectorBundle F := by
  refine ⟨d, fun x => ?_⟩
  obtain ⟨m, _, hxm⟩ := Opens.mem_iSup.mp (hcov ⊤ (by trivial : x ∈ (⊤ : X.Opens)))
  let U : X.Opens := ch m
  refine ⟨U, hxm, ⟨?_⟩⟩
  let M : (U : Scheme).Modules := F.restrict U.ι
  let RU := (U : Scheme).ringCatSheaf
  have hleU : ∀ W : (U : Scheme).Opens, U.ι ''ᵁ W ≤ U := fun W _ ⟨y, _, hy⟩ => hy ▸ y.2
  -- Basis sections `b i ∈ M.sections` for `i : Fin d`
  let basis : Fin d → M.sections := fun i =>
    { val := fun W => (e m (hleU W.unop)).symm
        (Pi.single i (1 : X.ringCatSheaf.obj.obj (op (U.ι ''ᵁ W.unop))))
      property := fun {W₁ W₂} inc => by
        have hle12 : U.ι ''ᵁ W₂.unop ≤ U.ι ''ᵁ W₁.unop :=
          (U.ι.opensFunctor.map inc.unop).le
        apply (e m (hleU W₂.unop)).injective
        ext j
        change e m (hleU W₂.unop) (F.val.map (homOfLE hle12).op _) j = _
        rw [he_nat m hle12 (hleU W₁.unop), LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply]
        by_cases hji : j = i
        · subst hji; simp only [Pi.single_eq_same, map_one]
        · simp only [Pi.single_eq_of_ne hji, map_zero] }
  -- Representability `(M ⟶ Z) ≃ (Fin d → Z.sections)`
  let zSec : ∀ {Z : (U : Scheme).Modules} (s : Z.sections) (W : (U : Scheme).Opensᵒᵖ),
      (Z.val.obj W : Type) := fun s W => s.1 W
  let toRU : ∀ W : (U : Scheme).Opensᵒᵖ,
      (X.ringCatSheaf.obj.obj (op (U.ι ''ᵁ W.unop)) : Type) →+*
        (RU.obj.obj W : Type) := fun W => (U.ι.appIso W.unop).hom.hom
  let fromRU : ∀ W : (U : Scheme).Opensᵒᵖ,
      (RU.obj.obj W : Type) →+*
        (X.ringCatSheaf.obj.obj (op (U.ι ''ᵁ W.unop)) : Type) :=
    fun W => (U.ι.appIso W.unop).inv.hom
  let asF {W : (U : Scheme).Opensᵒᵖ} (v : (M.val.obj W : Type)) :
      (F.val.obj (op (U.ι ''ᵁ W.unop)) : Type) := v
  have hasF_smul : ∀ (W : (U : Scheme).Opensᵒᵖ) (r : (RU.obj.obj W : Type))
      (v : (M.val.obj W : Type)), asF (r • v) = fromRU W r • asF v := fun _ _ _ => rfl
  have hasF_sum : ∀ (W : (U : Scheme).Opensᵒᵖ) (g : Fin d → (M.val.obj W : Type)),
      asF (∑ i : Fin d, g i) = ∑ i : Fin d, asF (g i) := fun W g =>
    map_sum (AddMonoidHom.mk' (asF (W := W)) fun _ _ => rfl) g Finset.univ
  have htoRU_nat : ∀ {W₁ W₂ : (U : Scheme).Opensᵒᵖ} (inc : W₁ ⟶ W₂)
      (r : X.ringCatSheaf.obj.obj (op (U.ι ''ᵁ W₁.unop))),
      toRU W₂ (X.ringCatSheaf.obj.map
          (homOfLE (U.ι.opensFunctor.map inc.unop).le).op r) =
        RU.obj.map inc (toRU W₁ r) := fun {W₁ W₂} inc r => by
    have hinj : Function.Injective (fromRU W₂) := fun a b hab =>
      (ConcreteCategory.congr_hom (U.ι.appIso W₂.unop).inv_hom_id a).symm.trans
        ((congrArg (toRU W₂) hab).trans
          (ConcreteCategory.congr_hom (U.ι.appIso W₂.unop).inv_hom_id b))
    apply hinj
    have hL : fromRU W₂ (toRU W₂ (X.ringCatSheaf.obj.map
        (homOfLE (U.ι.opensFunctor.map inc.unop).le).op r)) =
        X.ringCatSheaf.obj.map
          (homOfLE (U.ι.opensFunctor.map inc.unop).le).op r :=
      ConcreteCategory.congr_hom (U.ι.appIso W₂.unop).hom_inv_id _
    have hcomm := ConcreteCategory.congr_hom
      (Scheme.Hom.appIso_inv_naturality U.ι inc.unop.op) (toRU W₁ r)
    have hR1 : fromRU W₁ (toRU W₁ r) = r :=
      ConcreteCategory.congr_hom (U.ι.appIso W₁.unop).hom_inv_id r
    exact hL.trans ((congrArg (X.ringCatSheaf.obj.map _).hom hR1.symm).trans hcomm.symm)
  let mkHom : ∀ {Z : (U : Scheme).Modules}, (Fin d → Z.sections) → (M ⟶ Z) := fun {Z} s =>
    { val :=
        { app := fun W => ModuleCat.ofHom (X := M.val.obj W) (Y := Z.val.obj W)
            { toFun := fun v : (M.val.obj W : Type) => ∑ i : Fin d,
                toRU W (e m (hleU W.unop) (asF v) i) • zSec (s i) W
              map_add' := fun v₁ v₂ =>
                (Finset.sum_congr rfl fun i _ => by
                  have h0 : asF (v₁ + v₂) = asF v₁ + asF v₂ := rfl
                  have h1 : e m (hleU W.unop) (asF v₁ + asF v₂) i =
                      e m (hleU W.unop) (asF v₁) i + e m (hleU W.unop) (asF v₂) i :=
                    congrFun (map_add (e m (hleU W.unop)) (asF v₁) (asF v₂)) i
                  rw [h0, h1, map_add, add_smul]).trans Finset.sum_add_distrib
              map_smul' := fun r v => by
                dsimp only [RingHom.id_apply]
                rw [Finset.smul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                change toRU W (e m (hleU W.unop) (asF (r • v)) i) • zSec (s i) W = _
                rw [hasF_smul W r v, LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul,
                  map_mul, mul_smul]
                have hri : toRU W (fromRU W r) = r :=
                  ConcreteCategory.congr_hom (U.ι.appIso W.unop).inv_hom_id r
                rw [hri] }
          naturality := fun {W₁ W₂} inc => ModuleCat.hom_ext (LinearMap.ext fun v => by
            have hle12 : U.ι ''ᵁ W₂.unop ≤ U.ι ''ᵁ W₁.unop :=
              (U.ι.opensFunctor.map inc.unop).le
            change (∑ i : Fin d, toRU W₂
                (e m (hleU W₂.unop) (F.val.map (homOfLE hle12).op (asF v)) i) • zSec (s i) W₂) =
              Z.val.map inc (∑ i : Fin d, toRU W₁
                (e m (hleU W₁.unop) (asF v) i) • zSec (s i) W₁)
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hs2 : Z.val.map inc (zSec (s i) W₁) = zSec (s i) W₂ := (s i).2 inc
            have hen := he_nat m hle12 (hleU W₁.unop) (asF v) i
            rw [hen, PresheafOfModules.map_smul, hs2]
            exact congrArg (· • zSec (s i) W₂) (htoRU_nat inc _)) } }
  have hmk_basis : ∀ {Z : (U : Scheme).Modules} (s : Fin d → Z.sections) (j : Fin d)
      (W : (U : Scheme).Opensᵒᵖ), (mkHom s).val.app W ((basis j).1 W) = zSec (s j) W :=
    fun {Z} s j W => by
      change (∑ i : Fin d, toRU W (e m (hleU W.unop) ((basis j).1 W) i) • zSec (s i) W) =
        zSec (s j) W
      have hterm : ∀ i : Fin d, toRU W (e m (hleU W.unop) ((basis j).1 W) i) • zSec (s i) W =
          if i = j then zSec (s j) W else 0 := fun i => by
        change toRU W (e m (hleU W.unop) ((e m (hleU W.unop)).symm (Pi.single j 1)) i) •
          zSec (s i) W = _
        rw [LinearEquiv.apply_symm_apply]
        by_cases hij : i = j
        · subst hij; rw [Pi.single_eq_same, map_one, if_pos rfl]; exact one_smul _ _
        · rw [Pi.single_eq_of_ne hij, map_zero, if_neg hij]; exact zero_smul _ _
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hM_ext : ∀ {Z : (U : Scheme).Modules} {φ ψ : M ⟶ Z},
      (∀ (i : Fin d) (W : (U : Scheme).Opensᵒᵖ),
        φ.val.app W ((basis i).1 W) = ψ.val.app W ((basis i).1 W)) → φ = ψ :=
    fun {Z} {φ ψ} h => SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W =>
      ModuleCat.hom_ext (LinearMap.ext fun v => by
        have hv : v = ∑ i : Fin d,
            toRU W (e m (hleU W.unop) (asF v) i) • zSec (basis i) W := by
          apply (e m (hleU W.unop)).injective
          ext j
          change e m (hleU W.unop) (asF v) j =
            e m (hleU W.unop) (asF (∑ i : Fin d,
              toRU W (e m (hleU W.unop) (asF v) i) • zSec (basis i) W)) j
          rw [hasF_sum W, map_sum, Finset.sum_apply]
          have hterm : ∀ i : Fin d, e m (hleU W.unop)
              (asF (toRU W (e m (hleU W.unop) (asF v) i) • zSec (basis i) W)) j =
              if j = i then e m (hleU W.unop) (asF v) j else 0 := fun i => by
            rw [hasF_smul W]
            have hri : fromRU W (toRU W (e m (hleU W.unop) (asF v) i)) =
                e m (hleU W.unop) (asF v) i :=
              ConcreteCategory.congr_hom (U.ι.appIso W.unop).hom_inv_id _
            have hb : asF (zSec (basis i) W) = (e m (hleU W.unop)).symm (Pi.single i 1) := rfl
            rw [hri, hb, LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul,
              LinearEquiv.apply_symm_apply]
            by_cases hji : j = i
            · subst hji; rw [Pi.single_eq_same, mul_one, if_pos rfl]
            · rw [Pi.single_eq_of_ne hji, mul_zero, if_neg hji]
          simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        conv_lhs => rw [hv]
        conv_rhs => rw [hv]
        simp only [map_sum, map_smul]
        exact Finset.sum_congr rfl fun i _ => congrArg _ (h i W)))
  let Fr : (U : Scheme).Modules := SheafOfModules.free (R := RU) (Fin d)
  let stdSec : Fin d → Fr.sections := SheafOfModules.freeHomEquiv Fr (𝟙 Fr)
  let homMF : M ⟶ Fr := mkHom stdSec
  let invFM : Fr ⟶ M := (SheafOfModules.freeHomEquiv M).symm basis
  refine { hom := homMF, inv := invFM, hom_inv_id := ?_, inv_hom_id := ?_ }
  · refine hM_ext fun i W => ?_
    change invFM.val.app W (homMF.val.app W ((basis i).1 W)) = (basis i).1 W
    rw [hmk_basis stdSec i W]
    have hnat : SheafOfModules.freeHomEquiv M invFM = basis :=
      (SheafOfModules.freeHomEquiv M).apply_symm_apply basis
    exact congrArg (fun s : M.sections => s.1 W) (congrFun hnat i)
  · apply (SheafOfModules.freeHomEquiv Fr).injective
    funext i
    refine Subtype.ext (funext fun W => ?_)
    have h1 : (SheafOfModules.freeHomEquiv M invFM i).1 W = (basis i).1 W :=
      congrArg (fun s : M.sections => s.1 W)
        (congrFun ((SheafOfModules.freeHomEquiv M).apply_symm_apply basis) i)
    change homMF.val.app W ((SheafOfModules.freeHomEquiv M invFM i).1 W) = (stdSec i).1 W
    rw [h1, hmk_basis stdSec i W]

/-! #### Concrete characteristic-2 counterexample `F = Ω²_{P⁴_K}(3)` over `K = AlgebraicClosure (ZMod 2)` -/

local instance factPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev K2 : Type := AlgebraicClosure (ZMod 2)

lemma charP_K2 : CharP K2 2 :=
  let _ : CharP (ZMod 2) 2 := ZMod.charP 2
  RingHom.charP_iff_charP (algebraMap (ZMod 2) K2) 2 |>.mp (ZMod.charP 2)

lemma h2_K2 (c : K2) : c + c = 0 := by
  have h11 : ((2 : ℕ) : K2) = 0 := (CharP.cast_eq_zero_iff K2 2 2).mpr dvd_rfl
  calc c + c = ((2 : ℕ) : K2) * c := (two_mul c).symm
    _ = 0 * c := by rw [h11]
    _ = 0 := zero_mul c

lemma h2_poly (p : MvPolynomial (Fin 5) K2) : p + p = 0 :=
  MvPolynomial.ext _ _ fun e => by
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_zero]; exact h2_K2 _

lemma h2R (U : ((projSpace K2 4).Opens)ᵒᵖ)
    (r : (projSpace K2 4).ringCatSheaf.obj.obj U) : r + r = 0 :=
  Subtype.ext (funext fun x => HomogeneousLocalization.val_injective _ <| by
    change (r.1 x + r.1 x).val = (0 : HomogeneousLocalization _ _).val
    rw [HomogeneousLocalization.val_add, HomogeneousLocalization.val_zero]
    refine Localization.induction_on (r.1 x).val fun ab => ?_
    rw [Localization.add_mk_self, h2_poly ab.1, Localization.mk_zero])

lemma twistChartLinearEquiv_nat (d : ℤ) (m : Fin 5) {V₁ V₂ : (projSpace K2 4).Opens}
    (hle : V₁ ≤ V₂) (hV₂ : V₂ ≤ chartOpen K2 m)
    (f : (serreTwist K2 4 d).val.obj (op V₂)) :
    twistChartLinearEquiv K2 d m (le_trans hle hV₂)
        ((serreTwist K2 4 d).val.map (homOfLE hle).op f) =
      (projSpace K2 4).ringCatSheaf.obj.map (homOfLE hle).op
        (twistChartLinearEquiv K2 d m hV₂ f) :=
  Subtype.ext (funext fun x => HomogeneousLocalization.val_injective _ <|
    (Classical.choose_spec (exists_twistChartVal2 K2 d m (le_trans hle hV₂) _ x)).trans
      (Classical.choose_spec (exists_twistChartVal2 K2 d m hV₂ f ⟨x.1, hle x.2⟩)).symm)

/-- Coordinate ratio `X_a / X_m ∈ O_X(V)` on `V ≤ chartOpen K2 m`. -/
noncomputable def xCoord (m : Fin 5) {V : (projSpace K2 4).Opens} (hV : V ≤ chartOpen K2 m)
    (a : Fin 5) : (projSpace K2 4).ringCatSheaf.obj.obj (op V) where
  val x := HomogeneousLocalization.mk
    { deg := 1
      num := ⟨MvPolynomial.X a, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
        (MvPolynomial.isHomogeneous_X K2 a)⟩
      den := ⟨MvPolynomial.X m, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
        (MvPolynomial.isHomogeneous_X K2 m)⟩
      den_mem := hV x.2 }
  property x := ⟨V, x.2, 𝟙 V, 1,
    ⟨MvPolynomial.X a, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
      (MvPolynomial.isHomogeneous_X K2 a)⟩,
    ⟨MvPolynomial.X m, (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
      (MvPolynomial.isHomogeneous_X K2 m)⟩,
    fun y => hV y.2, fun _ => rfl⟩

lemma xCoord_self (m : Fin 5) {V : (projSpace K2 4).Opens} (hV : V ≤ chartOpen K2 m) :
    xCoord m hV m = 1 :=
  Subtype.ext (funext fun x => HomogeneousLocalization.val_injective _ <|
    (Localization.mk_self ⟨MvPolynomial.X m, hV x.2⟩).trans
      HomogeneousLocalization.val_one.symm)

lemma xCoord_nat (m : Fin 5) {V₁ V₂ : (projSpace K2 4).Opens} (hle : V₁ ≤ V₂)
    (hV₂ : V₂ ≤ chartOpen K2 m) (a : Fin 5) :
    (projSpace K2 4).ringCatSheaf.obj.map (homOfLE hle).op (xCoord m hV₂ a) =
      xCoord m (le_trans hle hV₂) a :=
  rfl

/-- Multiplication by the homogeneous coordinate `X_a : O(d) ⟶ O(d + 1)`. -/
noncomputable def mulX (a : Fin 5) (d : ℤ) :
    serreTwist K2 4 d ⟶ serreTwist K2 4 (d + 1) where
  val :=
    { app := fun U => ModuleCat.ofHom
        { toFun := fun f =>
            { val := fun x => Localization.mk (MvPolynomial.X a) 1 * f.1 x
              property := fun x => by
                obtain ⟨W, hxW, incW, i, j, _, p, q, hp, hq, hn, hv⟩ := f.2 x
                exact ⟨W, hxW, incW, 1 + i, j, by omega, MvPolynomial.X a * p, q,
                  SetLike.mul_mem_graded ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr
                    (MvPolynomial.isHomogeneous_X K2 a)) hp, hq, hn,
                  fun y => (congrArg _ (hv y)).trans
                    ((Localization.mk_mul _ _ _ _).trans (by simp only [one_mul]))⟩ }
          map_add' := fun f₁ f₂ => Subtype.ext (funext fun x => mul_add _ (f₁.1 x) (f₂.1 x))
          map_smul' := fun r f => Subtype.ext (funext fun x => mul_left_comm _ _ _) }
      naturality := fun _ => rfl }

lemma mulX_chart (a : Fin 5) (d : ℤ) (m : Fin 5) {V : (projSpace K2 4).Opens}
    (hV : V ≤ chartOpen K2 m) (f : (serreTwist K2 4 d).val.obj (op V)) :
    twistChartLinearEquiv K2 (d + 1) m hV ((mulX a d).val.app (op V) f) =
      xCoord m hV a * twistChartLinearEquiv K2 d m hV f :=
  Subtype.ext (funext fun x => HomogeneousLocalization.val_injective _ <| by
    let pt : ProjectiveSpectrum (polyGrading K2 4) := x.1
    have hL := Classical.choose_spec (exists_twistChartVal2 K2 (d + 1) m hV
      ((mulX a d).val.app (op V) f) x)
    have hR : ((xCoord m hV a * twistChartLinearEquiv K2 d m hV f).1 x).val =
        ((xCoord m hV a).1 x).val * ((twistChartLinearEquiv K2 d m hV f).1 x).val :=
      HomogeneousLocalization.val_mul _ _
    have hRf := Classical.choose_spec (exists_twistChartVal2 K2 d m hV f x)
    refine hL.trans (Eq.trans ?_ (hR.trans (congrArg _ hRf)).symm)
    change Localization.mk (MvPolynomial.X m ^ (-(d + 1)).toNat) _ *
        (Localization.mk (MvPolynomial.X a) 1 * f.1 x) =
      Localization.mk (MvPolynomial.X a) ⟨MvPolynomial.X m, hV x.2⟩ *
        (Localization.mk (MvPolynomial.X m ^ (-d).toNat) _ * f.1 x)
    have hpow : (Localization.mk (MvPolynomial.X m ^ (-(d + 1)).toNat)
          ⟨MvPolynomial.X m ^ (d + 1).toNat,
            pt.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV x.2) _⟩ *
        Localization.mk (MvPolynomial.X a) 1 :
        Localization.AtPrime pt.asHomogeneousIdeal.toIdeal) =
      Localization.mk (MvPolynomial.X a) ⟨MvPolynomial.X m, hV x.2⟩ *
        Localization.mk (MvPolynomial.X m ^ (-d).toNat)
          ⟨MvPolynomial.X m ^ d.toNat,
            pt.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV x.2) _⟩ := by
      rw [Localization.mk_mul, Localization.mk_mul, Localization.mk_eq_mk_iff,
        Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul, mul_one]
      have he : (-(d + 1)).toNat + (1 + d.toNat) = (-d).toNat + (d + 1).toNat := by omega
      calc MvPolynomial.X m * MvPolynomial.X m ^ d.toNat *
            (MvPolynomial.X m ^ (-(d + 1)).toNat * MvPolynomial.X a)
          = MvPolynomial.X a *
              (MvPolynomial.X m ^ (-(d + 1)).toNat *
                (MvPolynomial.X m ^ 1 * MvPolynomial.X m ^ d.toNat)) := by ring
        _ = MvPolynomial.X a * MvPolynomial.X m ^ ((-(d + 1)).toNat + (1 + d.toNat)) := by
            simp only [← pow_add]
        _ = MvPolynomial.X a * MvPolynomial.X m ^ ((-d).toNat + (d + 1).toNat) := by rw [he]
        _ = MvPolynomial.X m ^ (d + 1).toNat *
              (MvPolynomial.X a * MvPolynomial.X m ^ (-d).toNat) := by
            rw [pow_add]; ring
    rw [← mul_assoc, hpow, mul_assoc])

lemma mulX_twist_aux (a : Fin 5) (d t : ℤ) (heq1 : d + t + 1 = d + 1 + t) :
    (MonoidalCategory.tensorRight (serreTwist K2 4 t).val).map (mulX a d).val ≫
        serreTwistMulPre K2 (d + 1) t =
      serreTwistMulPre K2 d t ≫
        (mulX a (d + t) ≫ eqToHom (congrArg (serreTwist K2 4) heq1)).val :=
  PresheafOfModules.hom_ext fun U => preTensor_hom_ext fun f g =>
    Subtype.ext (funext fun x => by
      have hval_eq : ∀ {p q : ℤ} (hpq : p = q) (s : (serreTwist K2 4 p).val.obj U),
          ((eqToHom (congrArg (serreTwist K2 4) hpq) :
            serreTwist K2 4 p ⟶ serreTwist K2 4 q).val.app U s).1 x = s.1 x := by
        intro p q hpq s; subst hpq; rfl
      change (Localization.mk (MvPolynomial.X a) 1 * f.1 x) * g.1 x =
        ((eqToHom (congrArg (serreTwist K2 4) heq1) :
          serreTwist K2 4 (d + t + 1) ⟶ serreTwist K2 4 (d + 1 + t)).val.app U
          ((mulX a (d + t)).val.app U (serreTwistMulBilin K2 d t U f g))).1 x
      rw [hval_eq heq1]
      exact mul_assoc _ (f.1 x) (g.1 x))

lemma mulX_twist (a : Fin 5) (d t : ℤ) :
    (twistFunctor K2 t).map (mulX a d) ≫ (twistSerreTwistIso K2 (d + 1) t).hom =
      (twistSerreTwistIso K2 d t).hom ≫
        mulX a (d + t) ≫
          eqToHom (congrArg (serreTwist K2 4) (by omega : d + t + 1 = d + 1 + t)) := by
  have heq1 : d + t + 1 = d + 1 + t := by omega
  let rhsTail : serreTwist K2 4 (d + t) ⟶ serreTwist K2 4 (d + 1 + t) :=
    mulX a (d + t) ≫ eqToHom (congrArg (serreTwist K2 4) heq1)
  apply ((PresheafOfModules.sheafificationAdjunction
      (𝟙 (projSpace K2 4).ringCatSheaf.obj)).homEquiv
      ((MonoidalCategory.tensorRight (serreTwist K2 4 t).val).obj (serreTwist K2 4 d).val)
      (serreTwist K2 4 (d + 1 + t))).injective
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 (projSpace K2 4).ringCatSheaf.obj)
  let fT := (MonoidalCategory.tensorRight (serreTwist K2 4 t).val).map (mulX a d).val
  have hL1 := (Category.assoc (adj.unit.app _) ((twistFunctor K2 t).map (mulX a d)).val
    (twistSerreTwistIso K2 (d + 1) t).hom.val).symm
  have hL2 := congrArg (· ≫ (twistSerreTwistIso K2 (d + 1) t).hom.val) (adj.unit.naturality fT).symm
  have hL3 := Category.assoc fT (adj.unit.app _) (twistSerreTwistIso K2 (d + 1) t).hom.val
  have hL4 := congrArg (fT ≫ ·) (twistSerreTwistIso_unit K2 (d + 1) t)
  have hR1 := (Category.assoc (adj.unit.app _) (twistSerreTwistIso K2 d t).hom.val rhsTail.val).symm
  have hR2 := congrArg (· ≫ rhsTail.val) (twistSerreTwistIso_unit K2 d t)
  exact hL1.trans (hL2.trans (hL3.trans (hL4.trans
    ((mulX_twist_aux a d t heq1).trans (hR1.trans hR2).symm))))

lemma serreTwistMul0_chart (m : Fin 5) {V : (projSpace K2 4).Opens} (hV : V ≤ chartOpen K2 m)
    (f g : (serreTwist K2 4 0).val.obj (op V)) :
    twistChartLinearEquiv K2 0 m hV (serreTwistMulBilin K2 0 0 (op V) f g) =
      twistChartLinearEquiv K2 0 m hV f * twistChartLinearEquiv K2 0 m hV g :=
  Subtype.ext (funext fun x => HomogeneousLocalization.val_injective _ <| by
    have hc1 := Classical.choose_spec (exists_twistChartVal2 K2 0 m hV
      (serreTwistMulBilin K2 0 0 (op V) f g) x)
    have hc2 := Classical.choose_spec (exists_twistChartVal2 K2 0 m hV f x)
    have hc3 := Classical.choose_spec (exists_twistChartVal2 K2 0 m hV g x)
    have hone : (Localization.mk (MvPolynomial.X m ^ (-(0 : ℤ)).toNat)
        ⟨MvPolynomial.X m ^ (0 : ℤ).toNat,
          x.1.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem (hV x.2) _⟩ :
        Localization.AtPrime x.1.asHomogeneousIdeal.toIdeal) = 1 := by
      simp only [neg_zero, Int.toNat_zero, pow_zero]; exact Localization.mk_one
    have hvm : ((twistChartLinearEquiv K2 0 m hV f *
        twistChartLinearEquiv K2 0 m hV g).1 x).val =
        ((twistChartLinearEquiv K2 0 m hV f).1 x).val *
          ((twistChartLinearEquiv K2 0 m hV g).1 x).val :=
      HomogeneousLocalization.val_mul _ _
    have h1' : ((twistChartLinearEquiv K2 0 m hV
        (serreTwistMulBilin K2 0 0 (op V) f g)).1 x).val = f.1 x * g.1 x :=
      hc1.trans (by rw [hone, one_mul]; rfl)
    have h2' : ((twistChartLinearEquiv K2 0 m hV f).1 x).val = f.1 x :=
      hc2.trans (by rw [hone, one_mul])
    have h3' : ((twistChartLinearEquiv K2 0 m hV g).1 x).val = g.1 x :=
      hc3.trans (by rw [hone, one_mul])
    exact h1'.trans (hvm.trans (congrArg₂ (· * ·) h2' h3')).symm)

/-- Abstract chart-and-line-bundle context on a `Type 0` scheme (instantiated with `P^4_{K2}`),
factoring the Koszul and exterior-power assembly cleanly away from `Proj`. -/
structure ProjCtx where
  X : Scheme.{0}
  ch : Fin 5 → X.Opens
  hcov : ∀ W : X.Opens, W ≤ ⨆ m : Fin 5, W ⊓ ch m
  h2 : ∀ (U : X.Opensᵒᵖ) (r : X.ringCatSheaf.obj.obj U), r + r = 0
  O : ℤ → X.Modules
  triv : ∀ (d : ℤ) (m : Fin 5) {V : X.Opens}, V ≤ ch m →
    ((O d).val.obj (op V) : Type) ≃ₗ[X.ringCatSheaf.obj.obj (op V)]
      (X.ringCatSheaf.obj.obj (op V) : Type)
  triv_nat : ∀ (d : ℤ) (m : Fin 5) {V₁ V₂ : X.Opens} (hle : V₁ ≤ V₂) (hV₂ : V₂ ≤ ch m)
    (f : (O d).val.obj (op V₂)),
    triv d m (le_trans hle hV₂) ((O d).val.map (homOfLE hle).op f) =
      X.ringCatSheaf.obj.map (homOfLE hle).op (triv d m hV₂ f)
  xC : ∀ (m : Fin 5) {V : X.Opens}, V ≤ ch m → Fin 5 → X.ringCatSheaf.obj.obj (op V)
  xC_self : ∀ (m : Fin 5) {V : X.Opens} (hV : V ≤ ch m), xC m hV m = 1
  xC_nat : ∀ (m : Fin 5) {V₁ V₂ : X.Opens} (hle : V₁ ≤ V₂) (hV₂ : V₂ ≤ ch m) (a : Fin 5),
    X.ringCatSheaf.obj.map (homOfLE hle).op (xC m hV₂ a) = xC m (le_trans hle hV₂) a
  mX : Fin 5 → ∀ d : ℤ, O d ⟶ O (d + 1)
  mX_chart : ∀ (a : Fin 5) (d : ℤ) (m : Fin 5) {V : X.Opens} (hV : V ≤ ch m)
    (f : (O d).val.obj (op V)),
    triv (d + 1) m hV ((mX a d).val.app (op V) f) = xC m hV a * triv d m hV f
  mul0 : ∀ U : X.Opensᵒᵖ, (O 0).val.obj U → (O 0).val.obj U → (O 0).val.obj U
  mul0_nat : ∀ {U₁ U₂ : X.Opensᵒᵖ} (inc : U₁ ⟶ U₂) (f g : (O 0).val.obj U₁),
    mul0 U₂ ((O 0).val.map inc f) ((O 0).val.map inc g) = (O 0).val.map inc (mul0 U₁ f g)
  mul0_chart : ∀ (m : Fin 5) {V : X.Opens} (hV : V ≤ ch m) (f g : (O 0).val.obj (op V)),
    triv 0 m hV (mul0 (op V) f g) = triv 0 m hV f * triv 0 m hV g

noncomputable def stdCtx : ProjCtx where
  X := projSpace K2 4
  ch := chartOpen K2
  hcov := chartOpen_cover K2
  h2 := h2R
  O := serreTwist K2 4
  triv := twistChartLinearEquiv K2
  triv_nat := twistChartLinearEquiv_nat
  xC := xCoord
  xC_self := xCoord_self
  xC_nat := xCoord_nat
  mX := mulX
  mX_chart := mulX_chart
  mul0 U f g := serreTwistMulBilin K2 0 0 U f g
  mul0_nat _ _ _ := rfl
  mul0_chart := serreTwistMul0_chart

structure TwistPkg (C : ProjCtx) (t : ℤ) where
  F : C.X.Modules ⥤ C.X.Modules
  pzero : F.PreservesZeroMorphisms
  add : F.Additive
  cokDesc : CokDescProp F
  eS : ∀ a : ℤ, F.obj (C.O a) ≅ C.O (a + t)
  mX_twist : ∀ (a : Fin 5) (d : ℤ),
    F.map (C.mX a d) ≫ (eS (d + 1)).hom =
      (eS d).hom ≫ C.mX a (d + t) ≫ eqToHom (congrArg C.O (by omega : d + t + 1 = d + 1 + t))

local instance twistPkg_pzero {C : ProjCtx} {t : ℤ} (P : TwistPkg C t) :
    P.F.PreservesZeroMorphisms := P.pzero

local instance twistPkg_add {C : ProjCtx} {t : ℤ} (P : TwistPkg C t) :
    P.F.Additive := P.add

noncomputable def stdTwistPkg (t : ℤ) : TwistPkg stdCtx t where
  F := tensorSheafFunctor (serreTwist K2 4 t)
  pzero := tensorSheafFunctor_preservesZero (serreTwist K2 4 t)
  add := tensorSheafFunctor_additive (serreTwist K2 4 t)
  cokDesc := tensorSheafCokernel_desc (serreTwist K2 4 t)
  eS a := twistSerreTwistIso K2 a t
  mX_twist a d := mulX_twist a d t

section AbstractKoszul
variable {C : ProjCtx}

lemma mulX_twist' {t : ℤ} (P : TwistPkg C t) (a : Fin 5) (d d' : ℤ)
    (hd1 : d + 1 + t = d' + 1) (hd : d + t = d') :
    P.F.map (C.mX a d) ≫ (P.eS (d + 1)).hom ≫ eqToHom (congrArg C.O hd1) =
      ((P.eS d).hom ≫ eqToHom (congrArg C.O hd)) ≫ C.mX a d' := by
  subst hd
  rw [← Category.assoc, P.mX_twist a d]
  simp only [Category.assoc, eqToHom_refl, eqToHom_trans, Category.comp_id]

lemma twist_eqToHom_iso {s : ℤ} (P : TwistPkg C s) {p q r : ℤ} (hpq : p = q) (hqr : q + s = r) :
    P.F.map (eqToHom (congrArg C.O hpq)) ≫ (P.eS q ≪≫ eqToIso (congrArg C.O hqr)).hom =
      (P.eS p).hom ≫ eqToHom (congrArg C.O (by omega : p + s = r)) := by
  subst hpq
  rw [eqToHom_refl, P.F.map_id, Category.id_comp]
  rfl

/-- Koszul map `d4 t : O(t - 2) ⟶ O(t - 1)^5` and its cokernel `Ksh t = Ω³(t + 2)`. -/
noncomputable def d4 (t : ℤ) :
    C.O (t - 2) ⟶ powSh I5 (C.O (t - 1)) :=
  powMk I5 fun a =>
    C.mX a (t - 2) ≫ eqToHom (congrArg (C.O) (by omega))

lemma d4_chart (t : ℤ) (m : Fin 5) {V : C.X.Opens} (hV : V ≤ C.ch m)
    (f : (C.O (t - 2)).val.obj (op V)) :
    powChartEquiv I5 (C.triv (t - 1) m hV) (((d4 (C := C)) t).val.app (op V) f) =
      d4R (C.xC m hV) (C.triv (t - 2) m hV f) := by
  ext a
  have he : t - 2 + 1 = t - 1 := by omega
  have hcast : ∀ {p q : ℤ} (hpq : p = q) (s : (C.O p).val.obj (op V)),
      C.triv q m hV
        ((eqToHom (congrArg (C.O) hpq) :
          C.O p ⟶ C.O q).val.app (op V) s) =
      C.triv p m hV s := by intro p q hpq s; subst hpq; rfl
  change C.triv (t - 1) m hV
    ((eqToHom (congrArg (C.O) he) :
      C.O (t - 2 + 1) ⟶ C.O (t - 1)).val.app (op V)
      ((C.mX a (t - 2)).val.app (op V) f)) = _
  rw [hcast he, C.mX_chart]; rfl

noncomputable abbrev Ksh (t : ℤ) : C.X.Modules := cokernel ((d4 (C := C)) t)

noncomputable def kshCokerData (t : ℤ) (m : Fin 5) : ChartCokerData ((d4 (C := C)) t) (C.ch m) (I4 m) where
  p {V} hV := (ses1 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).p.comp
    (powChartEquiv I5 (C.triv (t - 1) m hV)).toLinearMap
  sec {V} hV := (powChartEquiv I5 (C.triv (t - 1) m hV)).symm.toLinearMap.comp
    (ses1 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).sec
  p_nat {V₁ V₂} hle hV₂ b i := by
    let φ := C.X.ringCatSheaf.obj.map (homOfLE hle).op
    let hV₁ : V₁ ≤ C.ch m := le_trans hle hV₂
    let b' := (powSh I5 (C.O (t - 1))).val.map (homOfLE hle).op b
    change C.triv (t - 1) m hV₁ (b' i.1) +
        C.xC m hV₁ i.1 * C.triv (t - 1) m hV₁ (b' m) =
      φ (C.triv (t - 1) m hV₂ (b i.1) +
        C.xC m hV₂ i.1 * C.triv (t - 1) m hV₂ (b m))
    exact (congrArg₂ (· + ·) (C.triv_nat (t - 1) m hle hV₂ (b i.1))
      (congrArg₂ (· * ·) (C.xC_nat m hle hV₂ i.1).symm
        (C.triv_nat (t - 1) m hle hV₂ (b m)))).trans
      ((map_add φ.hom _ _).trans (congrArg (_ + ·) (map_mul φ.hom _ _))).symm
  p_comp_f {V} hV a := by
    dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [d4_chart]; exact (ses1 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).p_f _
  p_sec {V} hV c := by
    dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [LinearEquiv.apply_symm_apply]
    exact (ses1 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).p_sec c
  decomp {V} hV b := by
    let eA := C.triv (t - 2) m hV
    let eB := powChartEquiv I5 (C.triv (t - 1) m hV)
    let E := ses1 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)
    refine ⟨eA.symm (eB b m), eB.injective ?_⟩
    dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [map_add, d4_chart, eA.apply_symm_apply, eB.apply_symm_apply]
    exact E.decomp (eB b)

lemma ksh_shortExact (t : ℤ) :
    (ShortComplex.mk ((toAbX C.X).map ((d4 (C := C)) t)) ((toAbX C.X).map (cokernel.π ((d4 (C := C)) t)))
      (((toAbX C.X).map_comp _ _).symm.trans
        ((congrArg _ (cokernel.condition _)).trans ((toAbX C.X).map_zero _ _)))).ShortExact :=
  shortExact_of_chartCokerData C.hcov ((d4 (C := C)) t) ((kshCokerData (C := C)) t) fun m V hV a₁ a₂ h => by
    apply (C.triv (t - 2) m hV).injective
    apply (ses1 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).f_injective
    change d4R _ _ = d4R _ _
    rw [← d4_chart, ← d4_chart, h]

lemma d4_twist_comm (a : ℤ) {s : ℤ} (P : TwistPkg C s) :
    P.F.map ((d4 (C := C)) a) ≫
        (funcPowIso P.F I5 (P.eS (a - 1) ≪≫
          eqToIso (congrArg C.O (by omega : a - 1 + s = a + s - 1)))).hom =
      (P.eS (a - 2) ≪≫ eqToIso (congrArg C.O (by omega : a - 2 + s = a + s - 2))).hom ≫
      (d4 (C := C)) (a + s) :=
  let e1 := P.eS (a - 1) ≪≫ eqToIso (congrArg C.O (by omega : a - 1 + s = a + s - 1))
  powSh_hom_ext fun i => by
    rw [Category.assoc, funcPowIso_hom_proj, ← Category.assoc, ← Functor.map_comp]
    have hp1 : (d4 (C := C)) a ≫ powProj I5 _ i =
        C.mX i (a - 2) ≫ eqToHom (congrArg C.O (by omega)) := rfl
    have hp2 : (d4 (C := C)) (a + s) ≫ powProj I5 _ i =
        C.mX i (a + s - 2) ≫ eqToHom (congrArg C.O (by omega)) := rfl
    rw [hp1, Category.assoc, hp2, Functor.map_comp, Category.assoc]
    have heq_map : P.F.map
          (eqToHom (congrArg C.O (by omega : a - 2 + 1 = a - 1))) ≫ e1.hom =
        (P.eS (a - 2 + 1)).hom ≫
          eqToHom (congrArg C.O (by omega : a - 2 + 1 + s = a + s - 2 + 1)) ≫
          eqToHom (congrArg C.O (by omega : a + s - 2 + 1 = a + s - 1)) :=
      (twist_eqToHom_iso P (by omega) (by omega)).trans
        (congrArg ((P.eS (a - 2 + 1)).hom ≫ ·) (eqToHom_trans _ _).symm)
    rw [heq_map, ← Category.assoc _ _ (eqToHom _), ← Category.assoc,
      mulX_twist' P i (a - 2) (a + s - 2) (by omega) (by omega)]
    simp only [Iso.trans_hom, eqToIso.hom, Category.assoc]

noncomputable def twistKshIso (a : ℤ) {s : ℤ} (P : TwistPkg C s) :
    P.F.obj ((Ksh (C := C)) a) ≅ (Ksh (C := C)) (a + s) :=
  funcCokernelIso P.F P.cokDesc ((d4 (C := C)) a) ((d4 (C := C)) (a + s))
    (P.eS (a - 2) ≪≫ eqToIso (congrArg C.O (by omega)))
    (funcPowIso P.F I5 (P.eS (a - 1) ≪≫ eqToIso (congrArg C.O (by omega))))
    (d4_twist_comm a P)

lemma twistKshIso_π (a : ℤ) {s : ℤ} (P : TwistPkg C s) :
    P.F.map (cokernel.π ((d4 (C := C)) a)) ≫ (twistKshIso a P).hom =
      (funcPowIso P.F I5 (P.eS (a - 1) ≪≫ eqToIso (congrArg C.O (by omega)))).hom ≫
      cokernel.π ((d4 (C := C)) (a + s)) :=
  funcCokernelIso_π P.F P.cokDesc ((d4 (C := C)) a) ((d4 (C := C)) (a + s)) _ _ (d4_twist_comm a P)

lemma twist_eqToHom_chart (m : Fin 5) {V : C.X.Opens} (hV : V ≤ C.ch m)
    {p q : ℤ} (hpq : p = q) (s : (C.O p).val.obj (op V)) :
    C.triv q m hV
      ((eqToHom (congrArg (C.O) hpq) :
        C.O p ⟶ C.O q).val.app (op V) s) =
    C.triv p m hV s := by
  subst hpq; rfl

/-- Koszul map `d3 t : O(t - 1)^5 ⟶ O(t)^{10}`, induced `d3bar t : Ksh t ⟶ O(t)^{10}`,
and `Fsh t := cokernel (d3bar t) = Ω²(t + 3)` (vector bundle of rank 6). -/
noncomputable def d3 (t : ℤ) :
    powSh I5 (C.O (t - 1)) ⟶ powSh I10 (C.O t) :=
  powMk I10 fun u =>
    (powProj I5 _ u.1.1 ≫ C.mX u.1.2 (t - 1) ≫
        eqToHom (congrArg (C.O) (by omega))) +
    (powProj I5 _ u.1.2 ≫ C.mX u.1.1 (t - 1) ≫
        eqToHom (congrArg (C.O) (by omega)))

lemma d3_chart (t : ℤ) (m : Fin 5) {V : C.X.Opens} (hV : V ≤ C.ch m)
    (v : (powSh I5 (C.O (t - 1))).val.obj (op V)) :
    powChartEquiv I10 (C.triv t m hV) (((d3 (C := C)) t).val.app (op V) v) =
      d3R (C.xC m hV)
        (powChartEquiv I5 (C.triv (t - 1) m hV) v) := by
  ext u
  have he : t - 1 + 1 = t := by omega
  change C.triv t m hV
    ((eqToHom (congrArg (C.O) he) : _ ⟶ _).val.app (op V)
        ((C.mX u.1.2 (t - 1)).val.app (op V) (v u.1.1)) +
      (eqToHom (congrArg (C.O) he) : _ ⟶ _).val.app (op V)
        ((C.mX u.1.1 (t - 1)).val.app (op V) (v u.1.2))) = _
  rw [map_add, twist_eqToHom_chart m hV he, twist_eqToHom_chart m hV he, C.mX_chart, C.mX_chart]
  rfl

lemma chart_zero_ext {A B : C.X.Modules} (g : A ⟶ B)
    (h : ∀ (m : Fin 5) (V : C.X.Opens), V ≤ C.ch m →
      ∀ a : A.val.obj (op V), g.val.app (op V) a = 0) : g = 0 :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W =>
    ModuleCat.hom_ext (LinearMap.ext fun a =>
      (TopCat.Sheaf.existsUnique_gluing' ⟨B.val.presheaf, B.isSheaf⟩
        (fun m : Fin 5 => W.unop ⊓ C.ch m) W.unop
        (fun _ => homOfLE inf_le_left) (C.hcov W.unop)
        (fun _ => 0) (fun _ _ => by simp only [map_zero])).unique
        (fun m => (PresheafOfModules.naturality_apply g.val (homOfLE inf_le_left).op a).symm.trans
          (h m _ inf_le_right _))
        (fun _ => map_zero _)))

lemma d4_comp_d3 (t : ℤ) : (d4 (C := C)) t ≫ (d3 (C := C)) t = 0 :=
  chart_zero_ext _ fun m V hV a =>
    (powChartEquiv I10 (C.triv t m hV)).injective <| by
      change powChartEquiv I10 (C.triv t m hV)
        (((d3 (C := C)) t).val.app (op V) (((d4 (C := C)) t).val.app (op V) a)) = _
      rw [LinearEquiv.map_zero, d3_chart, d4_chart]
      exact d3R_comp_d4R (C.h2 (op V)) (C.xC m hV) _

noncomputable def d3bar (t : ℤ) : (Ksh (C := C)) t ⟶ powSh I10 (C.O t) :=
  cokernel.desc ((d4 (C := C)) t) ((d3 (C := C)) t) (d4_comp_d3 t)

lemma d3bar_chart (t : ℤ) (m : Fin 5) {V : C.X.Opens} (hV : V ≤ C.ch m)
    (y : ((Ksh (C := C)) t).val.obj (op V)) :
    powChartEquiv I10 (C.triv t m hV) (((d3bar (C := C)) t).val.app (op V) y) =
      (ses2 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).f
        (((kshCokerData (C := C)) t m).equiv hV y) := by
  obtain ⟨c, rfl⟩ := (((kshCokerData (C := C)) t m).equiv hV).symm.surjective y
  rw [LinearEquiv.apply_symm_apply, ChartCokerData.equiv_symm]
  have hπd : ((d3bar (C := C)) t).val.app (op V) ((cokernel.π ((d4 (C := C)) t)).val.app (op V) _) =
      ((d3 (C := C)) t).val.app (op V) (((kshCokerData (C := C)) t m).sec hV c) :=
    ConcreteCategory.congr_hom
      (congrArg (fun k => k.val.app (op V)) (cokernel.π_desc ((d4 (C := C)) t) ((d3 (C := C)) t) (d4_comp_d3 t))) _
  rw [hπd, d3_chart, d3R_eq_f2_p1 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)]
  exact congrArg (ses2 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).f
    (((kshCokerData (C := C)) t m).p_sec hV c)

noncomputable abbrev Fsh (t : ℤ) : C.X.Modules := cokernel ((d3bar (C := C)) t)

noncomputable def fshCokerData (t : ℤ) (m : Fin 5) : ChartCokerData ((d3bar (C := C)) t) (C.ch m) (I6 m) where
  p {V} hV := (ses2 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).p.comp
    (powChartEquiv I10 (C.triv t m hV)).toLinearMap
  sec {V} hV := (powChartEquiv I10 (C.triv t m hV)).symm.toLinearMap.comp
    (ses2 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).sec
  p_nat {V₁ V₂} hle hV₂ b u := by
    let φ := C.X.ringCatSheaf.obj.map (homOfLE hle).op
    let hV₁ : V₁ ≤ C.ch m := le_trans hle hV₂
    let b' := (powSh I10 (C.O t)).val.map (homOfLE hle).op b
    have he : ∀ u' : I10, C.triv t m hV₁ (b' u') =
        φ (C.triv t m hV₂ (b u')) := fun u' =>
      C.triv_nat t m hle hV₂ (b u')
    change C.triv t m hV₁ (b' u.1) +
        C.xC m hV₁ u.1.1.2 * C.triv t m hV₁ (b' (mk10 u.2.1)) +
        C.xC m hV₁ u.1.1.1 * C.triv t m hV₁ (b' (mk10 u.2.2)) =
      φ (C.triv t m hV₂ (b u.1) +
        C.xC m hV₂ u.1.1.2 * C.triv t m hV₂ (b (mk10 u.2.1)) +
        C.xC m hV₂ u.1.1.1 * C.triv t m hV₂ (b (mk10 u.2.2)))
    refine (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (he u.1)
        (congrArg₂ (· * ·) (C.xC_nat m hle hV₂ u.1.1.2).symm (he (mk10 u.2.1))))
      (congrArg₂ (· * ·) (C.xC_nat m hle hV₂ u.1.1.1).symm (he (mk10 u.2.2)))).trans ?_
    rw [map_add, map_add, map_mul, map_mul]
  p_comp_f {V} hV y := by
    dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [d3bar_chart]; exact (ses2 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).p_f _
  p_sec {V} hV c := by
    dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [LinearEquiv.apply_symm_apply]
    exact (ses2 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).p_sec c
  decomp {V} hV b := by
    let eB := powChartEquiv I10 (C.triv t m hV)
    let E := ses2 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)
    refine ⟨(((kshCokerData (C := C)) t m).equiv hV).symm fun j : I4 m => eB b (mk10 j.2),
      eB.injective ?_⟩
    dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [map_add, d3bar_chart, LinearEquiv.apply_symm_apply, eB.apply_symm_apply]
    exact E.decomp (eB b)

lemma fsh_shortExact (t : ℤ) :
    (ShortComplex.mk ((toAbX C.X).map ((d3bar (C := C)) t)) ((toAbX C.X).map (cokernel.π ((d3bar (C := C)) t)))
      (((toAbX C.X).map_comp _ _).symm.trans
        ((congrArg _ (cokernel.condition _)).trans ((toAbX C.X).map_zero _ _)))).ShortExact :=
  shortExact_of_chartCokerData C.hcov ((d3bar (C := C)) t) ((fshCokerData (C := C)) t) fun m V hV y₁ y₂ h => by
    apply (((kshCokerData (C := C)) t m).equiv hV).injective
    apply (ses2 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).f_injective
    rw [← d3bar_chart, ← d3bar_chart, h]

lemma fsh0_isVectorBundle : OMA.S_mo_386860.IsVectorBundle ((Fsh (C := C)) 0) :=
  isVectorBundle_of_chartFree C.hcov ((Fsh (C := C)) 0) 6
    (fun m {_} hV => (((fshCokerData (C := C)) 0 m).equiv hV).trans
      (LinearEquiv.funCongrLeft (C.X.ringCatSheaf.obj.obj _)
        (C.X.ringCatSheaf.obj.obj _) (i6EquivFin6 m).symm))
    (fun m {_ _} hle hV₂ s i => ((fshCokerData (C := C)) 0 m).equiv_nat hle hV₂ s ((i6EquivFin6 m).symm i))

lemma d3bar0_twist {t : ℤ} (P : TwistPkg C t) :
    P.F.map ((d3bar (C := C)) 0) ≫
        (funcPowIso P.F I10 (P.eS 0 ≪≫ eqToIso (congrArg C.O (zero_add t)))).hom =
      (twistKshIso 0 P ≪≫ eqToIso (congrArg (Ksh (C := C)) (zero_add t))).hom ≫ (d3bar (C := C)) t := by
  let eK := twistKshIso 0 P ≪≫ eqToIso (congrArg (Ksh (C := C)) (zero_add t))
  let e0 := P.eS 0 ≪≫ eqToIso (congrArg C.O (zero_add t))
  let e1 := P.eS (0 - 1) ≪≫ eqToIso (congrArg C.O (by omega : (0 : ℤ) - 1 + t = t - 1))
  have hπK : P.F.map (cokernel.π ((d4 (C := C)) 0)) ≫ eK.hom =
      (funcPowIso P.F I5 e1).hom ≫ cokernel.π ((d4 (C := C)) t) := by
    have hKeq : ∀ (q : ℤ) (hq : q = t),
        (funcPowIso P.F I5 (P.eS (0 - 1) ≪≫
          eqToIso (congrArg C.O (by omega : (0 : ℤ) - 1 + t = q - 1)))).hom ≫
        cokernel.π ((d4 (C := C)) q) ≫ eqToHom (congrArg (Ksh (C := C)) hq) =
        (funcPowIso P.F I5 e1).hom ≫ cokernel.π ((d4 (C := C)) t) := by
      intro q hq; subst hq; simp only [eqToHom_refl, Category.comp_id]; rfl
    calc P.F.map (cokernel.π ((d4 (C := C)) 0)) ≫ eK.hom
        = (P.F.map (cokernel.π ((d4 (C := C)) 0)) ≫ (twistKshIso 0 P).hom) ≫
            eqToHom (congrArg (Ksh (C := C)) (zero_add t)) := (Category.assoc _ _ _).symm
      _ = _ := by rw [twistKshIso_π 0 P, Category.assoc]; exact hKeq (0 + t) (zero_add t)
  have hd3 : P.F.map ((d3 (C := C)) 0) ≫ (funcPowIso P.F I10 e0).hom =
      (funcPowIso P.F I5 e1).hom ≫ (d3 (C := C)) t := powSh_hom_ext fun u => by
    rw [Category.assoc, funcPowIso_hom_proj, ← Category.assoc, ← Functor.map_comp, Category.assoc]
    have hp0 : (d3 (C := C)) 0 ≫ powProj I10 _ u =
        (powProj I5 _ u.1.1 ≫ C.mX u.1.2 (0 - 1) ≫ eqToHom (congrArg C.O (by omega))) +
        (powProj I5 _ u.1.2 ≫ C.mX u.1.1 (0 - 1) ≫ eqToHom (congrArg C.O (by omega))) := rfl
    have hpt : (d3 (C := C)) t ≫ powProj I10 _ u =
        (powProj I5 _ u.1.1 ≫ C.mX u.1.2 (t - 1) ≫ eqToHom (congrArg C.O (by omega))) +
        (powProj I5 _ u.1.2 ≫ C.mX u.1.1 (t - 1) ≫ eqToHom (congrArg C.O (by omega))) := rfl
    rw [hp0, hpt, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
    have hs : ∀ a b : Fin 5,
        P.F.map (powProj I5 _ a ≫ C.mX b (0 - 1) ≫
            eqToHom (congrArg C.O (by omega : (0 : ℤ) - 1 + 1 = 0))) ≫ e0.hom =
        (funcPowIso P.F I5 e1).hom ≫ powProj I5 _ a ≫ C.mX b (t - 1) ≫
            eqToHom (congrArg C.O (by omega : t - 1 + 1 = t)) := fun a b => by
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
        ← Category.assoc (funcPowIso P.F I5 e1).hom, funcPowIso_hom_proj, Category.assoc]
      refine congrArg (P.F.map (powProj I5 _ a) ≫ ·) ?_
      have he0' : P.F.map (eqToHom (congrArg C.O (by omega : (0 : ℤ) - 1 + 1 = 0))) ≫ e0.hom =
          (P.eS (0 - 1 + 1)).hom ≫
            eqToHom (congrArg C.O (by omega : (0 : ℤ) - 1 + 1 + t = t - 1 + 1)) ≫
            eqToHom (congrArg C.O (by omega : t - 1 + 1 = t)) :=
        (twist_eqToHom_iso P (by omega) (zero_add t)).trans
          (congrArg ((P.eS (0 - 1 + 1)).hom ≫ ·) (eqToHom_trans _ _).symm)
      rw [he0', ← Category.assoc _ _ (eqToHom _), ← Category.assoc,
        mulX_twist' P b (0 - 1) (t - 1) (by omega) (by omega)]
      simp only [e1, Iso.trans_hom, eqToIso.hom, Category.assoc]
    exact congrArg₂ (· + ·) (hs u.1.1 u.1.2) (hs u.1.2 u.1.1)
  have hcomp : P.F.map (cokernel.π ((d4 (C := C)) 0)) ≫
        (P.F.map ((d3bar (C := C)) 0) ≫ (funcPowIso P.F I10 e0).hom) =
      P.F.map (cokernel.π ((d4 (C := C)) 0)) ≫ (eK.hom ≫ (d3bar (C := C)) t) := by
    have hL : P.F.map (cokernel.π ((d4 (C := C)) 0)) ≫ P.F.map ((d3bar (C := C)) 0) = P.F.map ((d3 (C := C)) 0) :=
      (P.F.map_comp _ _).symm.trans (congrArg _ (cokernel.π_desc _ _ _))
    have hdt : cokernel.π ((d4 (C := C)) t) ≫ (d3bar (C := C)) t = (d3 (C := C)) t := cokernel.π_desc _ _ _
    rw [← Category.assoc, hL, hd3, ← Category.assoc (P.F.map _), hπK, Category.assoc, hdt]
  exact (P.cokDesc ((d4 (C := C)) 0) _ _ (by
    have h0 : P.F.map ((d4 (C := C)) 0) ≫ P.F.map (cokernel.π ((d4 (C := C)) 0)) = 0 :=
      (P.F.map_comp _ _).symm.trans ((congrArg _ (cokernel.condition _)).trans (P.F.map_zero _ _))
    rw [← Category.assoc, h0, Limits.zero_comp])).unique hcomp rfl

noncomputable def twistFshIso {t : ℤ} (P : TwistPkg C t) :
    P.F.obj ((Fsh (C := C)) 0) ≅ (Fsh (C := C)) t :=
  funcCokernelIso P.F P.cokDesc ((d3bar (C := C)) 0) ((d3bar (C := C)) t)
    (twistKshIso 0 P ≪≫ eqToIso (congrArg (Ksh (C := C)) (zero_add t)))
    (funcPowIso P.F I10 (P.eS 0 ≪≫ eqToIso (congrArg C.O (zero_add t))))
    (d3bar0_twist P)

/-! #### Char-2 divided-power Koszul resolution of `(⋀² (Fsh 0))(-1)` -/

/-- Step 3: `0 → O(-5) ⊕ Ksh(-3) → O(-3)^{15} → D2K_m1 → 0`. -/
noncomputable def alphaX :
    C.O (-5) ⟶ powSh I15 (C.O (-3)) :=
  powMk I15 fun q =>
    C.mX q.1.1 (-5) ≫ eqToHom (congrArg (C.O) (by omega)) ≫
      C.mX q.1.2 (-4) ≫ eqToHom (congrArg (C.O) (by omega))

noncomputable def alphaBRaw :
    powSh I5 (C.O (-3 - 1)) ⟶ powSh I15 (C.O (-3)) :=
  powMk I15 fun q =>
    (powProj I5 _ q.1.1 ≫ C.mX q.1.2 (-3 - 1) ≫
        eqToHom (congrArg (C.O) (by omega))) +
    (powProj I5 _ q.1.2 ≫ C.mX q.1.1 (-3 - 1) ≫
        eqToHom (congrArg (C.O) (by omega)))

lemma alphaX_chart (m : Fin 5) {V : C.X.Opens} (hV : V ≤ C.ch m)
    (r : (C.O (-5)).val.obj (op V)) :
    powChartEquiv I15 (C.triv (-3) m hV) ((alphaX (C := C)).val.app (op V) r) =
      alphaXR (C.xC m hV) (C.triv (-5) m hV r) := by
  ext q
  have h1 : (-5 : ℤ) + 1 = -4 := by omega
  have h2' : (-4 : ℤ) + 1 = -3 := by omega
  change C.triv (-3) m hV
    ((eqToHom (congrArg (C.O) h2') : _ ⟶ _).val.app (op V)
      ((C.mX q.1.2 (-4)).val.app (op V)
        ((eqToHom (congrArg (C.O) h1) : _ ⟶ _).val.app (op V)
          ((C.mX q.1.1 (-5)).val.app (op V) r)))) = _
  rw [twist_eqToHom_chart m hV h2', C.mX_chart, twist_eqToHom_chart m hV h1, C.mX_chart]
  change C.xC m hV q.1.2 * (C.xC m hV q.1.1 * _) =
    C.xC m hV q.1.1 * C.xC m hV q.1.2 * _
  ring

lemma alphaBRaw_chart (m : Fin 5) {V : C.X.Opens} (hV : V ≤ C.ch m)
    (v : (powSh I5 (C.O (-3 - 1))).val.obj (op V)) :
    powChartEquiv I15 (C.triv (-3) m hV) ((alphaBRaw (C := C)).val.app (op V) v) =
      alphaBR (C.xC m hV)
        (powChartEquiv I5 (C.triv (-3 - 1) m hV) v) := by
  ext q
  have h1 : (-3 : ℤ) - 1 + 1 = -3 := by omega
  change C.triv (-3) m hV
    ((eqToHom (congrArg (C.O) h1) : _ ⟶ _).val.app (op V)
        ((C.mX q.1.2 (-3 - 1)).val.app (op V) (v q.1.1)) +
      (eqToHom (congrArg (C.O) h1) : _ ⟶ _).val.app (op V)
        ((C.mX q.1.1 (-3 - 1)).val.app (op V) (v q.1.2))) = _
  rw [map_add, twist_eqToHom_chart m hV h1, twist_eqToHom_chart m hV h1, C.mX_chart, C.mX_chart,
    alphaBR_apply_char2 (C.h2 (op V))]
  rfl

noncomputable def alphaB : (Ksh (C := C)) (-3) ⟶ powSh I15 (C.O (-3)) :=
  cokernel.desc ((d4 (C := C)) (-3)) (alphaBRaw (C := C)) <| chart_zero_ext _ fun m V hV a =>
    (powChartEquiv I15 (C.triv (-3) m hV)).injective <| by
      change powChartEquiv I15 _ ((alphaBRaw (C := C)).val.app (op V) (((d4 (C := C)) (-3)).val.app (op V) a)) = _
      rw [LinearEquiv.map_zero, alphaBRaw_chart, d4_chart]
      exact alphaBR_comp_d4R (C.h2 (op V)) (C.xC m hV) _

noncomputable def alpha :
    prodSh (C.O (-5)) ((Ksh (C := C)) (-3)) ⟶ powSh I15 (C.O (-3)) :=
  prodDesc (alphaX (C := C)) (alphaB (C := C))

lemma alpha_chart (m : Fin 5) {V : C.X.Opens} (hV : V ≤ C.ch m)
    (z : (prodSh (C.O (-5)) ((Ksh (C := C)) (-3))).val.obj (op V)) :
    powChartEquiv I15 (C.triv (-3) m hV) ((alpha (C := C)).val.app (op V) z) =
      (ses3 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).f
        (C.triv (-5) m hV z.1, ((kshCokerData (C := C)) (-3) m).equiv hV z.2) := by
  obtain ⟨c, hc⟩ := (((kshCokerData (C := C)) (-3) m).equiv hV).symm.surjective z.2
  change powChartEquiv I15 _ ((alphaX (C := C)).val.app (op V) z.1 + (alphaB (C := C)).val.app (op V) z.2) = _
  rw [map_add, alphaX_chart, ← hc, LinearEquiv.apply_symm_apply, ChartCokerData.equiv_symm]
  have hπd : (alphaB (C := C)).val.app (op V) ((cokernel.π ((d4 (C := C)) (-3))).val.app (op V) _) =
      (alphaBRaw (C := C)).val.app (op V) (((kshCokerData (C := C)) (-3) m).sec hV c) :=
    ConcreteCategory.congr_hom
      (congrArg (fun k => k.val.app (op V)) (cokernel.π_desc ((d4 (C := C)) (-3)) (alphaBRaw (C := C)) _)) _
  rw [hπd, alphaBRaw_chart]
  dsimp only [kshCokerData, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  rw [LinearEquiv.apply_symm_apply]; rfl

noncomputable abbrev D2K_m1 : C.X.Modules := cokernel (alpha (C := C))

noncomputable def d2kCokerData (m : Fin 5) : ChartCokerData (alpha (C := C)) (C.ch m) (J10 m) where
  p {V} hV := (ses3 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).p.comp
    (powChartEquiv I15 (C.triv (-3) m hV)).toLinearMap
  sec {V} hV := (powChartEquiv I15 (C.triv (-3) m hV)).symm.toLinearMap.comp
    (ses3 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).sec
  p_nat {V₁ V₂} hle hV₂ b q := by
    let φ := C.X.ringCatSheaf.obj.map (homOfLE hle).op
    let hV₁ : V₁ ≤ C.ch m := le_trans hle hV₂
    let b' := (powSh I15 (C.O (-3))).val.map (homOfLE hle).op b
    let e₁ := powChartEquiv I15 (C.triv (-3) m hV₁)
    let e₂ := powChartEquiv I15 (C.triv (-3) m hV₂)
    have he : ∀ q' : I15, e₁ b' q' = φ (e₂ b q') := fun q' =>
      C.triv_nat (-3) m hle hV₂ (b q')
    have hmul : ∀ a : Fin 5, ∀ q' : I15,
        C.xC m hV₁ a * e₁ b' q' = φ (C.xC m hV₂ a * e₂ b q') := fun a q' =>
      (congrArg₂ (· * ·) (C.xC_nat m hle hV₂ a).symm (he q')).trans (map_mul φ.hom _ _).symm
    have hmul2 : ∀ a c : Fin 5, ∀ q' : I15,
        C.xC m hV₁ a * C.xC m hV₁ c * e₁ b' q' =
          φ (C.xC m hV₂ a * C.xC m hV₂ c * e₂ b q') := fun a c q' =>
      (congrArg₂ (· * ·)
        ((congrArg₂ (· * ·) (C.xC_nat m hle hV₂ a).symm (C.xC_nat m hle hV₂ c).symm).trans
          (map_mul φ.hom _ _).symm)
        (he q')).trans (map_mul φ.hom _ _).symm
    by_cases hq : q.1.1.1 = q.1.1.2
    · change (if q.1.1.1 = q.1.1.2 then _ else _) = φ (if q.1.1.1 = q.1.1.2 then _ else _)
      rw [if_pos hq, if_pos hq, map_add]
      exact congrArg₂ (· + ·) (he q.1) (hmul2 q.1.1.1 q.1.1.1 ⟨(m, m), le_rfl⟩)
    · change (if q.1.1.1 = q.1.1.2 then _ else _) = φ (if q.1.1.1 = q.1.1.2 then _ else _)
      rw [if_neg hq, if_neg hq, map_add, map_add, map_add]
      exact congrArg₂ (· + ·)
        (congrArg₂ (· + ·)
          (congrArg₂ (· + ·) (he q.1) (hmul2 q.1.1.1 q.1.1.2 ⟨(m, m), le_rfl⟩))
          (hmul q.1.1.2 (mk15 q.1.1.1 m)))
        (hmul q.1.1.1 (mk15 q.1.1.2 m))
  p_comp_f {V} hV z := by
    dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [alpha_chart]; exact (ses3 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).p_f _
  p_sec {V} hV c := by
    dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [LinearEquiv.apply_symm_apply]
    exact (ses3 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).p_sec c
  decomp {V} hV b := by
    let eB := powChartEquiv I15 (C.triv (-3) m hV)
    let E3 := ses3 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)
    let rc := E3.ret (eB b)
    let z₀ : (prodSh (C.O (-5)) ((Ksh (C := C)) (-3))).val.obj (op V) :=
      ((C.triv (-5) m hV).symm rc.1, (((kshCokerData (C := C)) (-3) m).equiv hV).symm rc.2)
    refine ⟨z₀, eB.injective ?_⟩
    have h1 := alpha_chart m hV z₀
    have h2 : eB (eB.symm (E3.sec (E3.p (eB b)))) = E3.sec (E3.p (eB b)) :=
      eB.apply_symm_apply _
    refine (map_add eB _ _).trans ((congrArg₂ (· + ·) h1 h2).trans ?_)
    dsimp only [z₀]
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact E3.decomp (eB b)

lemma d2k_shortExact :
    (ShortComplex.mk ((toAbX C.X).map (alpha (C := C))) ((toAbX C.X).map (cokernel.π (alpha (C := C))))
      (((toAbX C.X).map_comp _ _).symm.trans
        ((congrArg _ (cokernel.condition _)).trans ((toAbX C.X).map_zero _ _)))).ShortExact :=
  shortExact_of_chartCokerData C.hcov (alpha (C := C)) (d2kCokerData (C := C)) fun m V hV z₁ z₂ h => by
    have h' := (ses3 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).f_injective
      ((alpha_chart m hV z₁).symm.trans ((congrArg _ h).trans (alpha_chart m hV z₂)))
    exact Prod.ext ((C.triv (-5) m hV).injective (congrArg Prod.fst h'))
      ((((kshCokerData (C := C)) (-3) m).equiv hV).injective (congrArg Prod.snd h'))

/-- Step 4: `0 → D2K_m1 → Ksh(-1)^{10} → M_m1 → 0`. -/
noncomputable def betaRaw :
    powSh I15 (C.O (-3)) ⟶ powSh I10 ((Ksh (C := C)) (-1)) :=
  powMk I10 fun u =>
    (powMk I5 fun i =>
      (powProj I15 _ (mk15 i u.1.1) ≫ C.mX u.1.2 (-3) ≫
          eqToHom (congrArg (C.O) (by omega))) +
      (powProj I15 _ (mk15 i u.1.2) ≫ C.mX u.1.1 (-3) ≫
          eqToHom (congrArg (C.O) (by omega)))) ≫
    cokernel.π ((d4 (C := C)) (-1))

lemma betaRaw_chart (m : Fin 5) {V : C.X.Opens} (hV : V ≤ C.ch m)
    (w : (powSh I15 (C.O (-3))).val.obj (op V)) :
    powChartEquiv I10 (((kshCokerData (C := C)) (-1) m).equiv hV) ((betaRaw (C := C)).val.app (op V) w) =
      f4R (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)
        ((ses3 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).p
          (powChartEquiv I15 (C.triv (-3) m hV) w)) := by
  ext u j
  have he : (-3 : ℤ) + 1 = -1 - 1 := by omega
  let rawU : I10 → (powSh I15 (C.O (-3)) ⟶
      powSh I5 (C.O (-1 - 1))) := fun u' =>
    powMk I5 fun i : I5 =>
      (powProj I15 _ (mk15 i u'.1.1) ≫ C.mX u'.1.2 (-3) ≫
          eqToHom (congrArg (C.O) he)) +
      (powProj I15 _ (mk15 i u'.1.2) ≫ C.mX u'.1.1 (-3) ≫
          eqToHom (congrArg (C.O) he))
  have h1 := congrFun (ChartCokerData.equiv_π ((kshCokerData (C := C)) (-1) m) hV
    ((rawU u).val.app (op V) w)) j
  refine h1.trans ?_
  have hvec : powChartEquiv I5 (C.triv (-1 - 1) m hV)
      ((rawU u).val.app (op V) w) =
      betaRawR (C.xC m hV)
        (powChartEquiv I15 (C.triv (-3) m hV) w) u := by
    ext i
    let ew := powChartEquiv I15 (C.triv (-3) m hV) w
    change C.triv (-1 - 1) m hV
      ((eqToHom (congrArg (C.O) he) : _ ⟶ _).val.app (op V)
          ((C.mX u.1.2 (-3)).val.app (op V) (w (mk15 i u.1.1))) +
        (eqToHom (congrArg (C.O) he) : _ ⟶ _).val.app (op V)
          ((C.mX u.1.1 (-3)).val.app (op V) (w (mk15 i u.1.2)))) =
      ∑ a : Fin 5, ew (mk15 i a) * d3e (C.xC m hV) a u
    rw [map_add, twist_eqToHom_chart m hV he, twist_eqToHom_chart m hV he,
      C.mX_chart, C.mX_chart]
    have hsum : (∑ a : Fin 5, ew (mk15 i a) * d3e (C.xC m hV) a u) =
        ew (mk15 i u.1.1) * C.xC m hV u.1.2 + ew (mk15 i u.1.2) * C.xC m hV u.1.1 := by
      have ht : ∀ a : Fin 5, ew (mk15 i a) * d3e (C.xC m hV) a u =
          (if a = u.1.1 then ew (mk15 i u.1.1) * C.xC m hV u.1.2 else 0) +
          (if a = u.1.2 then ew (mk15 i u.1.2) * C.xC m hV u.1.1 else 0) := fun a => by
        dsimp only [d3e]; rw [mul_add]
        refine congrArg₂ (· + ·) ?_ ?_
        · by_cases h1' : a = u.1.1
          · subst h1'; rw [if_pos rfl, if_pos rfl]
          · rw [if_neg h1', if_neg h1', mul_zero]
        · by_cases h2' : a = u.1.2
          · subst h2'; rw [if_pos rfl, if_pos rfl]
          · rw [if_neg h2', if_neg h2', mul_zero]
      have hsum1 : (∑ a : Fin 5,
            (if a = u.1.1 then ew (mk15 i u.1.1) * C.xC m hV u.1.2 else 0)) =
          ew (mk15 i u.1.1) * C.xC m hV u.1.2 :=
        (Finset.sum_ite_eq' Finset.univ u.1.1
          (fun _ => ew (mk15 i u.1.1) * C.xC m hV u.1.2)).trans (if_pos (Finset.mem_univ _))
      have hsum2 : (∑ a : Fin 5,
            (if a = u.1.2 then ew (mk15 i u.1.2) * C.xC m hV u.1.1 else 0)) =
          ew (mk15 i u.1.2) * C.xC m hV u.1.1 :=
        (Finset.sum_ite_eq' Finset.univ u.1.2
          (fun _ => ew (mk15 i u.1.2) * C.xC m hV u.1.1)).trans (if_pos (Finset.mem_univ _))
      refine ((Finset.sum_congr rfl fun a _ => ht a).trans Finset.sum_add_distrib).trans ?_
      rw [hsum1, hsum2]
    rw [hsum]
    change C.xC m hV u.1.2 * ew (mk15 i u.1.1) + C.xC m hV u.1.1 * ew (mk15 i u.1.2) = _
    ring
  dsimp only [kshCokerData, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  rw [hvec]
  exact congrFun (p1_betaRawR_eq_f4R_p3 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV) _ u) j

noncomputable def beta : (D2K_m1 (C := C)) ⟶ powSh I10 ((Ksh (C := C)) (-1)) :=
  cokernel.desc (alpha (C := C)) (betaRaw (C := C)) <| chart_zero_ext _ fun m V hV z =>
    (powChartEquiv I10 (((kshCokerData (C := C)) (-1) m).equiv hV)).injective <| by
      change powChartEquiv I10 _ ((betaRaw (C := C)).val.app (op V) ((alpha (C := C)).val.app (op V) z)) = _
      rw [LinearEquiv.map_zero, betaRaw_chart, alpha_chart,
        (ses3 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).p_f, map_zero]

lemma beta_chart (m : Fin 5) {V : C.X.Opens} (hV : V ≤ C.ch m)
    (y : (D2K_m1 (C := C)).val.obj (op V)) :
    powChartEquiv I10 (((kshCokerData (C := C)) (-1) m).equiv hV) ((beta (C := C)).val.app (op V) y) =
      (ses4 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).f
        (((d2kCokerData (C := C)) m).equiv hV y) := by
  obtain ⟨c, rfl⟩ := (((d2kCokerData (C := C)) m).equiv hV).symm.surjective y
  rw [LinearEquiv.apply_symm_apply, ChartCokerData.equiv_symm]
  have hπd : (beta (C := C)).val.app (op V) ((cokernel.π (alpha (C := C))).val.app (op V) _) =
      (betaRaw (C := C)).val.app (op V) (((d2kCokerData (C := C)) m).sec hV c) :=
    ConcreteCategory.congr_hom
      (congrArg (fun k => k.val.app (op V)) (cokernel.π_desc (alpha (C := C)) (betaRaw (C := C)) _)) _
  rw [hπd, betaRaw_chart]
  exact congrArg (f4R (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV))
    (((d2kCokerData (C := C)) m).p_sec hV c)

noncomputable abbrev M_m1 : C.X.Modules := cokernel (beta (C := C))

noncomputable def mCokerData (m : Fin 5) : ChartCokerData (beta (C := C)) (C.ch m) (J30 m) where
  p {V} hV := (ses4 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).p.comp
    (powChartEquiv I10 (((kshCokerData (C := C)) (-1) m).equiv hV)).toLinearMap
  sec {V} hV := (powChartEquiv I10 (((kshCokerData (C := C)) (-1) m).equiv hV)).symm.toLinearMap.comp
    (ses4 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).sec
  p_nat {V₁ V₂} hle hV₂ g k := by
    let φ := C.X.ringCatSheaf.obj.map (homOfLE hle).op
    let hV₁ : V₁ ≤ C.ch m := le_trans hle hV₂
    let g₁ : I10 → I4 m → _ := powChartEquiv I10
      (((kshCokerData (C := C)) (-1) m).equiv hV₁)
      ((powSh I10 ((Ksh (C := C)) (-1))).val.map (homOfLE hle).op g)
    let g₂ : I10 → I4 m → _ := powChartEquiv I10 (((kshCokerData (C := C)) (-1) m).equiv hV₂) g
    have hg : ∀ (u : I10) (i : I4 m), g₁ u i = φ (g₂ u i) := fun u i =>
      ((kshCokerData (C := C)) (-1) m).equiv_nat hle hV₂ (g u) i
    cases k with
    | inl p =>
      change g₁ (mk10 p.1.2.2) p.1.1 + g₁ (mk10 p.1.1.2) p.1.2 =
        φ (g₂ (mk10 p.1.2.2) p.1.1 + g₂ (mk10 p.1.1.2) p.1.2)
      rw [map_add, hg, hg]
    | inr ui =>
      change g₁ ui.1.1 ui.2 +
          f4R (C.h2 (op V₁)) m (C.xC m hV₁) (C.xC_self m hV₁) (ret4R m g₁) ui.1.1 ui.2 =
        φ (g₂ ui.1.1 ui.2 +
          f4R (C.h2 (op V₂)) m (C.xC m hV₂) (C.xC_self m hV₂) (ret4R m g₂) ui.1.1 ui.2)
      have hret : ∀ q : J10 m, ret4R m g₁ q = φ (ret4R m g₂ q) := fun q => hg _ _
      have hsec3 : ∀ q' : I15,
          (ses3 (C.h2 (op V₁)) m (C.xC m hV₁) (C.xC_self m hV₁)).sec (ret4R m g₁) q' =
          φ ((ses3 (C.h2 (op V₂)) m (C.xC m hV₂) (C.xC_self m hV₂)).sec (ret4R m g₂) q') :=
        fun q' => by
          dsimp only [ses3, LinearMap.coe_mk, AddHom.coe_mk]
          by_cases hq : q'.1.1 ≠ m ∧ q'.1.2 ≠ m
          · rw [dif_pos hq, dif_pos hq]; exact hret ⟨q', hq⟩
          · rw [dif_neg hq, dif_neg hq, map_zero]
      have hbeta : ∀ i : Fin 5,
          betaRawR (C.xC m hV₁)
            ((ses3 (C.h2 (op V₁)) m (C.xC m hV₁) (C.xC_self m hV₁)).sec (ret4R m g₁))
              ui.1.1 i =
          φ (betaRawR (C.xC m hV₂)
            ((ses3 (C.h2 (op V₂)) m (C.xC m hV₂) (C.xC_self m hV₂)).sec (ret4R m g₂))
              ui.1.1 i) := fun i => by
        let s₁ := (ses3 (C.h2 (op V₁)) m (C.xC m hV₁) (C.xC_self m hV₁)).sec (ret4R m g₁)
        let s₂ := (ses3 (C.h2 (op V₂)) m (C.xC m hV₂) (C.xC_self m hV₂)).sec (ret4R m g₂)
        change (∑ a : Fin 5, s₁ (mk15 i a) * d3e (C.xC m hV₁) a ui.1.1) =
          φ (∑ a : Fin 5, s₂ (mk15 i a) * d3e (C.xC m hV₂) a ui.1.1)
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        change s₁ (mk15 i a) * _ = _; rw [map_mul, (show s₁ (mk15 i a) = _ from hsec3 (mk15 i a))]
        refine congrArg (_ * ·) ?_
        dsimp only [d3e]; rw [map_add]
        refine congrArg₂ (· + ·) ?_ ?_
        · by_cases ha1 : a = ui.1.1.1.1
          · rw [if_pos ha1, if_pos ha1, C.xC_nat m hle hV₂]
          · rw [if_neg ha1, if_neg ha1, map_zero]
        · by_cases ha2 : a = ui.1.1.1.2
          · rw [if_pos ha2, if_pos ha2, C.xC_nat m hle hV₂]
          · rw [if_neg ha2, if_neg ha2, map_zero]
      rw [map_add, hg]
      refine congrArg (_ + ·) ?_
      let s₁ := (ses3 (C.h2 (op V₁)) m (C.xC m hV₁) (C.xC_self m hV₁)).sec (ret4R m g₁)
      let s₂ := (ses3 (C.h2 (op V₂)) m (C.xC m hV₂) (C.xC_self m hV₂)).sec (ret4R m g₂)
      change betaRawR (C.xC m hV₁) s₁ ui.1.1 ui.2.1 +
          C.xC m hV₁ ui.2.1 * betaRawR (C.xC m hV₁) s₁ ui.1.1 m =
        φ (betaRawR (C.xC m hV₂) s₂ ui.1.1 ui.2.1 +
          C.xC m hV₂ ui.2.1 * betaRawR (C.xC m hV₂) s₂ ui.1.1 m)
      rw [map_add, map_mul, C.xC_nat m hle hV₂, hbeta, hbeta]
  p_comp_f {V} hV y := by
    dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [beta_chart]; exact (ses4 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).p_f _
  p_sec {V} hV c := by
    dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [LinearEquiv.apply_symm_apply]
    exact (ses4 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).p_sec c
  decomp {V} hV g := by
    let eB := powChartEquiv I10 (((kshCokerData (C := C)) (-1) m).equiv hV)
    refine ⟨(((d2kCokerData (C := C)) m).equiv hV).symm (ret4R m (eB g)), eB.injective ?_⟩
    dsimp only [eB, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [map_add, beta_chart, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact (ses4 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).decomp (eB g)

lemma m_shortExact :
    (ShortComplex.mk ((toAbX C.X).map (beta (C := C))) ((toAbX C.X).map (cokernel.π (beta (C := C))))
      (((toAbX C.X).map_comp _ _).symm.trans
        ((congrArg _ (cokernel.condition _)).trans ((toAbX C.X).map_zero _ _)))).ShortExact :=
  shortExact_of_chartCokerData C.hcov (beta (C := C)) (mCokerData (C := C)) fun m V hV y₁ y₂ h => by
    apply (((d2kCokerData (C := C)) m).equiv hV).injective
    apply (ses4 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).f_injective
    rw [← beta_chart, ← beta_chart, h]

/-- Step 5: `gamma t : Ksh(t)^{10} ⟶ O(t)^{45}`, `WedgeTwoF t := cokernel (gamma t)`,
`0 → M_m1 → O(-1)^{45} → WedgeTwoF(-1) → 0`, `twist (WedgeTwoF 0) (-1) ≅ WedgeTwoF(-1)`, and
`wedgePower (Fsh 0) 2 ≅ WedgeTwoF 0`. -/
noncomputable def gamma (t : ℤ) :
    powSh I10 ((Ksh (C := C)) t) ⟶ powSh I45 (C.O t) :=
  powMk I45 fun q =>
    (powProj I10 _ q.1.2 ≫ (d3bar (C := C)) t ≫ powProj I10 _ q.1.1) +
    (powProj I10 _ q.1.1 ≫ (d3bar (C := C)) t ≫ powProj I10 _ q.1.2)

lemma gamma_chart (t : ℤ) (m : Fin 5) {V : C.X.Opens} (hV : V ≤ C.ch m)
    (g : (powSh I10 ((Ksh (C := C)) t)).val.obj (op V)) :
    powChartEquiv I45 (C.triv t m hV) (((gamma (C := C)) t).val.app (op V) g) =
      gammaBarR (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)
        (powChartEquiv I10 (((kshCokerData (C := C)) t m).equiv hV) g) := by
  ext q
  have hd3c : ∀ u v : I10,
      C.triv t m hV (((d3bar (C := C)) t).val.app (op V) (g v) u) =
      d3R (C.xC m hV) ((ses1 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).sec
        (((kshCokerData (C := C)) t m).equiv hV (g v))) u := fun u v =>
    congrFun (d3bar_chart t m hV (g v)) u
  change C.triv t m hV
    (((d3bar (C := C)) t).val.app (op V) (g q.1.2) q.1.1 + ((d3bar (C := C)) t).val.app (op V) (g q.1.1) q.1.2) = _
  rw [map_add, hd3c, hd3c]; rfl

noncomputable abbrev WedgeTwoF (t : ℤ) : C.X.Modules := cokernel ((gamma (C := C)) t)

noncomputable def twistWedgeTwoFIso {t : ℤ} (P : TwistPkg C t) :
    P.F.obj ((WedgeTwoF (C := C)) 0) ≅ (WedgeTwoF (C := C)) t := by
  let eK := twistKshIso 0 P ≪≫ eqToIso (congrArg (Ksh (C := C)) (zero_add t))
  let e0 := P.eS 0 ≪≫ eqToIso (congrArg C.O (zero_add t))
  refine funcCokernelIso P.F P.cokDesc ((gamma (C := C)) 0) ((gamma (C := C)) t)
    (funcPowIso P.F I10 eK) (funcPowIso P.F I45 e0) (powSh_hom_ext fun q => ?_)
  rw [Category.assoc, funcPowIso_hom_proj, ← Category.assoc, ← Functor.map_comp, Category.assoc]
  have hp0 : (gamma (C := C)) 0 ≫ powProj I45 _ q =
      (powProj I10 _ q.1.2 ≫ (d3bar (C := C)) 0 ≫ powProj I10 _ q.1.1) +
      (powProj I10 _ q.1.1 ≫ (d3bar (C := C)) 0 ≫ powProj I10 _ q.1.2) := rfl
  have hpt : (gamma (C := C)) t ≫ powProj I45 _ q =
      (powProj I10 _ q.1.2 ≫ (d3bar (C := C)) t ≫ powProj I10 _ q.1.1) +
      (powProj I10 _ q.1.1 ≫ (d3bar (C := C)) t ≫ powProj I10 _ q.1.2) := rfl
  rw [hp0, hpt, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
  have hs : ∀ u v : I10,
      P.F.map (powProj I10 _ v ≫ (d3bar (C := C)) 0 ≫ powProj I10 _ u) ≫ e0.hom =
      (funcPowIso P.F I10 eK).hom ≫ powProj I10 _ v ≫ (d3bar (C := C)) t ≫ powProj I10 _ u :=
    fun u v => by
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
        ← funcPowIso_hom_proj P.F I10 e0 u, ← Category.assoc (P.F.map ((d3bar (C := C)) 0)),
        d3bar0_twist P, Category.assoc, ← Category.assoc (funcPowIso P.F I10 eK).hom,
        funcPowIso_hom_proj, Category.assoc]
  exact congrArg₂ (· + ·) (hs q.1.1 q.1.2) (hs q.1.2 q.1.1)

lemma p5_nat (t : ℤ) (m : Fin 5) {V₁ V₂ : C.X.Opens} (hle : V₁ ≤ V₂)
    (hV₂ : V₂ ≤ C.ch m) (b : (powSh I45 (C.O t)).val.obj (op V₂))
    (q : J15 m) :
    (ses5 (C.h2 (op V₁)) m (C.xC m (le_trans hle hV₂)) (C.xC_self m (le_trans hle hV₂))).p
      (powChartEquiv I45 (C.triv t m (le_trans hle hV₂))
        ((powSh I45 (C.O t)).val.map (homOfLE hle).op b)) q =
    C.X.ringCatSheaf.obj.map (homOfLE hle).op
      ((ses5 (C.h2 (op V₂)) m (C.xC m hV₂) (C.xC_self m hV₂)).p
        (powChartEquiv I45 (C.triv t m hV₂) b) q) := by
  let φ := C.X.ringCatSheaf.obj.map (homOfLE hle).op
  let hV₁ : V₁ ≤ C.ch m := le_trans hle hV₂
  let b₁ : I45 → _ := powChartEquiv I45 (C.triv t m hV₁)
    ((powSh I45 (C.O t)).val.map (homOfLE hle).op b)
  let b₂ : I45 → _ := powChartEquiv I45 (C.triv t m hV₂) b
  have hb : ∀ q' : I45, b₁ q' = φ (b₂ q') := fun q' => C.triv_nat t m hle hV₂ (b q')
  have hd3sec1 : ∀ (c₁ : I4 m → _) (c₂ : I4 m → _) (_ : ∀ i, c₁ i = φ (c₂ i)) (u : I10),
      d3R (C.xC m hV₁) ((ses1 (C.h2 (op V₁)) m (C.xC m hV₁) (C.xC_self m hV₁)).sec c₁) u =
      φ (d3R (C.xC m hV₂) ((ses1 (C.h2 (op V₂)) m (C.xC m hV₂) (C.xC_self m hV₂)).sec c₂) u) :=
    fun c₁ c₂ hc u => by
      have hs1 : ∀ a : Fin 5,
          (ses1 (C.h2 (op V₁)) m (C.xC m hV₁) (C.xC_self m hV₁)).sec c₁ a =
          φ ((ses1 (C.h2 (op V₂)) m (C.xC m hV₂) (C.xC_self m hV₂)).sec c₂ a) := fun a => by
        change (if h : a ≠ m then c₁ ⟨a, h⟩ else 0) = φ (if h : a ≠ m then c₂ ⟨a, h⟩ else 0)
        by_cases ham : a ≠ m
        · rw [dif_pos ham, dif_pos ham]; exact hc ⟨a, ham⟩
        · rw [dif_neg ham, dif_neg ham, map_zero]
      let s₁ := (ses1 (C.h2 (op V₁)) m (C.xC m hV₁) (C.xC_self m hV₁)).sec c₁
      let s₂ := (ses1 (C.h2 (op V₂)) m (C.xC m hV₂) (C.xC_self m hV₂)).sec c₂
      change C.xC m hV₁ u.1.2 * s₁ u.1.1 + C.xC m hV₁ u.1.1 * s₁ u.1.2 =
        φ (C.xC m hV₂ u.1.2 * s₂ u.1.1 + C.xC m hV₂ u.1.1 * s₂ u.1.2)
      rw [map_add, map_mul, map_mul]
      exact congrArg₂ (· + ·)
        (congrArg₂ (· * ·) (C.xC_nat m hle hV₂ u.1.2).symm (hs1 u.1.1))
        (congrArg₂ (· * ·) (C.xC_nat m hle hV₂ u.1.1).symm (hs1 u.1.2))
  have hret : ∀ k : J30 m,
      ret5R (C.h2 (op V₁)) m (C.xC m hV₁) (C.xC_self m hV₁) b₁ k =
      φ (ret5R (C.h2 (op V₂)) m (C.xC m hV₂) (C.xC_self m hV₂) b₂ k) := fun k => by
    cases k with
    | inl p => exact hb _
    | inr ui =>
      change b₁ _ + d3R (C.xC m hV₁) ((ses1 (C.h2 (op V₁)) m (C.xC m hV₁) _).sec _) ui.1.1 =
        φ (b₂ _ + d3R (C.xC m hV₂) ((ses1 (C.h2 (op V₂)) m (C.xC m hV₂) _).sec _) ui.1.1)
      rw [map_add, hb]
      refine congrArg (_ + ·) (hd3sec1 _ _ (fun a => ?_) ui.1.1)
      by_cases h : ui.2.1 < a.1
      · rw [dif_pos h, dif_pos h]; exact hb _
      · rw [dif_neg h, dif_neg h, map_zero]
  let r₁ := ret5R (C.h2 (op V₁)) m (C.xC m hV₁) (C.xC_self m hV₁) b₁
  let r₂ := ret5R (C.h2 (op V₂)) m (C.xC m hV₂) (C.xC_self m hV₂) b₂
  have hsec4 : ∀ (u : I10) (i : I4 m),
      (ses4 (C.h2 (op V₁)) m (C.xC m hV₁) (C.xC_self m hV₁)).sec r₁ u i =
      φ ((ses4 (C.h2 (op V₂)) m (C.xC m hV₂) (C.xC_self m hV₂)).sec r₂ u i) := fun u i => by
    dsimp only [ses4, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h1 : u.1.1 = m
    · rw [dif_pos h1, dif_pos h1]
      by_cases hji : u.1.2 < i.1
      · rw [dif_pos hji, dif_pos hji]; exact hret _
      · rw [dif_neg hji, dif_neg hji, map_zero]
    · rw [dif_neg h1, dif_neg h1]
      by_cases h2' : u.1.2 = m
      · rw [dif_pos h2', dif_pos h2']
        by_cases hji : u.1.1 < i.1
        · rw [dif_pos hji, dif_pos hji]; exact hret _
        · rw [dif_neg hji, dif_neg hji, map_zero]
      · rw [dif_neg h2', dif_neg h2']; exact hret _
  let g₁ := (ses4 (C.h2 (op V₁)) m (C.xC m hV₁) (C.xC_self m hV₁)).sec r₁
  let g₂ := (ses4 (C.h2 (op V₂)) m (C.xC m hV₂) (C.xC_self m hV₂)).sec r₂
  let q45 : I45 := ⟨(q.1.1.1, q.1.2.1), q.2⟩
  change b₁ q45 +
      (d3R (C.xC m hV₁) ((ses1 (C.h2 (op V₁)) m (C.xC m hV₁) _).sec (g₁ q45.1.2)) q45.1.1 +
        d3R (C.xC m hV₁) ((ses1 (C.h2 (op V₁)) m (C.xC m hV₁) _).sec (g₁ q45.1.1)) q45.1.2) =
    φ (b₂ q45 +
      (d3R (C.xC m hV₂) ((ses1 (C.h2 (op V₂)) m (C.xC m hV₂) _).sec (g₂ q45.1.2)) q45.1.1 +
        d3R (C.xC m hV₂) ((ses1 (C.h2 (op V₂)) m (C.xC m hV₂) _).sec (g₂ q45.1.1)) q45.1.2))
  rw [map_add, hb, map_add, hd3sec1 _ _ (hsec4 q45.1.2) q45.1.1,
    hd3sec1 _ _ (hsec4 q45.1.1) q45.1.2]

noncomputable def gammabar : (M_m1 (C := C)) ⟶ powSh I45 (C.O (-1)) :=
  cokernel.desc (beta (C := C)) ((gamma (C := C)) (-1)) <| chart_zero_ext _ fun m V hV y =>
    (powChartEquiv I45 (C.triv (-1) m hV)).injective <| by
      change powChartEquiv I45 _ (((gamma (C := C)) (-1)).val.app (op V) ((beta (C := C)).val.app (op V) y)) = _
      rw [LinearEquiv.map_zero, gamma_chart, beta_chart]
      exact gammaBarR_comp_f4R (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV) _

lemma gammabar_chart (m : Fin 5) {V : C.X.Opens} (hV : V ≤ C.ch m)
    (y : (M_m1 (C := C)).val.obj (op V)) :
    powChartEquiv I45 (C.triv (-1) m hV) ((gammabar (C := C)).val.app (op V) y) =
      (ses5 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).f
        (((mCokerData (C := C)) m).equiv hV y) := by
  obtain ⟨c, rfl⟩ := (((mCokerData (C := C)) m).equiv hV).symm.surjective y
  rw [LinearEquiv.apply_symm_apply, ChartCokerData.equiv_symm]
  have hπd : (gammabar (C := C)).val.app (op V) ((cokernel.π (beta (C := C))).val.app (op V) _) =
      ((gamma (C := C)) (-1)).val.app (op V) (((mCokerData (C := C)) m).sec hV c) :=
    ConcreteCategory.congr_hom
      (congrArg (fun k => k.val.app (op V)) (cokernel.π_desc (beta (C := C)) ((gamma (C := C)) (-1)) _)) _
  rw [hπd, gamma_chart]
  dsimp only [mCokerData, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  rw [LinearEquiv.apply_symm_apply]; rfl

noncomputable def gammabarCokerData (m : Fin 5) :
    ChartCokerData (gammabar (C := C)) (C.ch m) (J15 m) where
  p {V} hV := (ses5 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).p.comp
    (powChartEquiv I45 (C.triv (-1) m hV)).toLinearMap
  sec {V} hV := (powChartEquiv I45 (C.triv (-1) m hV)).symm.toLinearMap.comp
    (ses5 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).sec
  p_nat {_ _} hle hV₂ b q := p5_nat (-1) m hle hV₂ b q
  p_comp_f {V} hV y := by
    dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [gammabar_chart]; exact (ses5 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).p_f _
  p_sec {V} hV c := by
    dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [LinearEquiv.apply_symm_apply]
    exact (ses5 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).p_sec c
  decomp {V} hV b := by
    let eB := powChartEquiv I45 (C.triv (-1) m hV)
    refine ⟨(((mCokerData (C := C)) m).equiv hV).symm
        (ret5R (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV) (eB b)), eB.injective ?_⟩
    dsimp only [eB, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [map_add, gammabar_chart, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact (ses5 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).decomp (eB b)

lemma gammabar_shortExact :
    (ShortComplex.mk ((toAbX C.X).map (gammabar (C := C))) ((toAbX C.X).map (cokernel.π (gammabar (C := C))))
      (((toAbX C.X).map_comp _ _).symm.trans
        ((congrArg _ (cokernel.condition _)).trans ((toAbX C.X).map_zero _ _)))).ShortExact :=
  shortExact_of_chartCokerData C.hcov (gammabar (C := C)) (gammabarCokerData (C := C)) fun m V hV y₁ y₂ h => by
    apply (((mCokerData (C := C)) m).equiv hV).injective
    apply (ses5 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).f_injective
    rw [← gammabar_chart, ← gammabar_chart, h]

noncomputable def cokerGammabarIsoWedgeTwoF : cokernel (gammabar (C := C)) ≅ (WedgeTwoF (C := C)) (-1) where
  hom := cokernel.desc (gammabar (C := C)) (cokernel.π ((gamma (C := C)) (-1))) <|
    (cancel_epi (cokernel.π (beta (C := C)))).mp (by
      have h : cokernel.π (beta (C := C)) ≫ (gammabar (C := C)) = (gamma (C := C)) (-1) := cokernel.π_desc _ _ _
      rw [Limits.comp_zero, ← Category.assoc, h, cokernel.condition])
  inv := cokernel.desc ((gamma (C := C)) (-1)) (cokernel.π (gammabar (C := C))) (by
    have h : cokernel.π (beta (C := C)) ≫ (gammabar (C := C)) = (gamma (C := C)) (-1) := cokernel.π_desc _ _ _
    rw [← h, Category.assoc, cokernel.condition, Limits.comp_zero])
  hom_inv_id := (cancel_epi (cokernel.π (gammabar (C := C)))).mp (by
    rw [← Category.assoc, cokernel.π_desc, cokernel.π_desc, Category.comp_id])
  inv_hom_id := (cancel_epi (cokernel.π ((gamma (C := C)) (-1)))).mp (by
    rw [← Category.assoc, cokernel.π_desc, cokernel.π_desc, Category.comp_id])

/-- Chart trivialization `(WedgeTwoF 0)(V) ≃ₗ (J15 m → O_X(V))` on `V ≤ C.ch m`. -/
noncomputable def w2f0CokerData (m : Fin 5) : ChartCokerData ((gamma (C := C)) 0) (C.ch m) (J15 m) where
  p {V} hV := (ses5 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).p.comp
    (powChartEquiv I45 (C.triv 0 m hV)).toLinearMap
  sec {V} hV := (powChartEquiv I45 (C.triv 0 m hV)).symm.toLinearMap.comp
    (ses5 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).sec
  p_nat {_ _} hle hV₂ b q := p5_nat 0 m hle hV₂ b q
  p_comp_f {V} hV g := by
    dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [gamma_chart]
    exact p5_comp_gammaRawR (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)
      (fun u => (ses1 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).sec
        (((kshCokerData (C := C)) 0 m).equiv hV (g u)))
  p_sec {V} hV c := by
    dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [LinearEquiv.apply_symm_apply]
    exact (ses5 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).p_sec c
  decomp {V} hV b := by
    let eB := powChartEquiv I45 (C.triv 0 m hV)
    let E5 := ses5 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)
    let y := ret5R (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV) (eB b)
    let g0 := (ses4 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).sec y
    refine ⟨(powChartEquiv I10 (((kshCokerData (C := C)) 0 m).equiv hV)).symm g0, eB.injective ?_⟩
    dsimp only [eB, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [map_add, gamma_chart, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact E5.decomp (eB b)

/-- Canonical isomorphism `wedgePower (Fsh 0) 2 ≅ WedgeTwoF 0`. -/
noncomputable def wedge2LocalMap (m : Fin 5) {V : C.X.Opens}
    (hV : V ≤ C.ch m) :
    (⋀[C.X.ringCatSheaf.obj.obj (op V)]^2 (((Fsh (C := C)) 0).val.obj (op V) : Type)) →ₗ[
      C.X.ringCatSheaf.obj.obj (op V)] (((WedgeTwoF (C := C)) 0).val.obj (op V) : Type) :=
  (((w2f0CokerData (C := C)) m).equiv hV).symm.toLinearMap.comp <|
    exteriorPower.alternatingMapLinearEquiv <|
      (alt6R (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)).compLinearMap
        (((fshCokerData (C := C)) 0 m).equiv hV).toLinearMap

lemma wedge2LocalMap_π (m : Fin 5) {V : C.X.Opens} (hV : V ≤ C.ch m)
    (b₀ b₁ : (powSh I10 (C.O 0)).val.obj (op V)) :
    (wedge2LocalMap (C := C)) m hV (exteriorPower.ιMulti _ 2
      ![(cokernel.π ((d3bar (C := C)) 0)).val.app (op V) b₀,
        (cokernel.π ((d3bar (C := C)) 0)).val.app (op V) b₁]) =
    (cokernel.π ((gamma (C := C)) 0)).val.app (op V) (fun q : I45 =>
      C.mul0 (op V) (b₀ q.1.1) (b₁ q.1.2) +
      C.mul0 (op V) (b₀ q.1.2) (b₁ q.1.1)) := by
  let eW := ((w2f0CokerData (C := C)) m).equiv hV
  let e10 := powChartEquiv I10 (C.triv 0 m hV)
  let e45 := powChartEquiv I45 (C.triv 0 m hV)
  let E2 := ses2 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)
  let E5 := ses5 (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)
  let w45 : (powSh I45 (C.O 0)).val.obj (op V) := fun q =>
    C.mul0 (op V) (b₀ q.1.1) (b₁ q.1.2) +
    C.mul0 (op V) (b₀ q.1.2) (b₁ q.1.1)
  have hRHS : eW ((cokernel.π ((gamma (C := C)) 0)).val.app (op V) w45) = E5.p (e45 w45) :=
    ChartCokerData.equiv_π ((w2f0CokerData (C := C)) m) hV w45
  apply eW.injective
  let eF := ((fshCokerData (C := C)) 0 m).equiv hV
  let s₀ := (cokernel.π ((d3bar (C := C)) 0)).val.app (op V) b₀
  let s₁ := (cokernel.π ((d3bar (C := C)) 0)).val.app (op V) b₁
  let a6 := alt6R (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)
  have hLHS1 : eW ((wedge2LocalMap (C := C)) m hV (exteriorPower.ιMulti _ 2 ![s₀, s₁])) =
      a6 ![eF s₀, eF s₁] :=
    (eW.apply_symm_apply _).trans
      ((exteriorPower.alternatingMapLinearEquiv_apply_ιMulti
        (a6.compLinearMap eF.toLinearMap) ![s₀, s₁]).trans
        (congrArg a6 (funext fun i => by fin_cases i <;> rfl)))
  have hF0 : eF s₀ = E2.p (e10 b₀) := ChartCokerData.equiv_π ((fshCokerData (C := C)) 0 m) hV b₀
  have hF1 : eF s₁ = E2.p (e10 b₁) := ChartCokerData.equiv_π ((fshCokerData (C := C)) 0 m) hV b₁
  have hvec : (![eF s₀, eF s₁] : Fin 2 → _) = ![E2.p (e10 b₀), E2.p (e10 b₁)] :=
    funext fun i => by fin_cases i; exact hF0; exact hF1
  have h6eq : ∀ {R : Type} [CommRing R] (h2 : ∀ r : R, r + r = 0) (x : Fin 5 → R)
      (hx : x m = 1) (u₀ u₁ : I6 m → R),
      alt6R h2 m x hx ![u₀, u₁] =
        (ses5 h2 m x hx).p (alt10R R h2 ![(ses2 h2 m x hx).sec u₀, (ses2 h2 m x hx).sec u₁]) :=
    fun {R} _ h2 x hx u₀ u₁ =>
      congrArg (fun v : Fin 2 → I10 → R => (ses5 h2 m x hx).p (alt10R R h2 v))
        (show ((fun i : Fin 2 => (ses2 h2 m x hx).sec (![u₀, u₁] i))) =
            ![(ses2 h2 m x hx).sec u₀, (ses2 h2 m x hx).sec u₁] from
          funext fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
  have hLHS : eW ((wedge2LocalMap (C := C)) m hV (exteriorPower.ιMulti _ 2 ![s₀, s₁])) =
      E5.p (alt10R _ (C.h2 (op V)) ![E2.sec (E2.p (e10 b₀)), E2.sec (E2.p (e10 b₁))]) :=
    (hLHS1.trans (congrArg a6 hvec)).trans
      (h6eq (C.h2 (op V)) (C.xC m hV) (C.xC_self m hV) (E2.p (e10 b₀)) (E2.p (e10 b₁)))
  refine hLHS.trans (Eq.trans ?_ hRHS.symm)
  have h0 : E2.p (E2.sec (E2.p (e10 b₀))) = E2.p (e10 b₀) := E2.p_sec _
  have h1 : E2.p (E2.sec (E2.p (e10 b₁))) = E2.p (e10 b₁) := E2.p_sec _
  refine (p5_alt10R_congr (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV) h0 h1).trans ?_
  refine congrArg E5.p (funext fun q => ?_)
  change e10 b₀ q.1.1 * e10 b₁ q.1.2 + e10 b₀ q.1.2 * e10 b₁ q.1.1 =
    C.triv 0 m hV (C.mul0 (op V) (b₀ q.1.1) (b₁ q.1.2) + C.mul0 (op V) (b₀ q.1.2) (b₁ q.1.1))
  rw [map_add, C.mul0_chart m hV, C.mul0_chart m hV]; rfl

lemma wedgePowerMap_ιMulti {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S)
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (f : M →ₛₗ[σ] N) (v : Fin 2 → M) :
    OMA.S_mo_386860.wedgePowerMap σ 2 f (exteriorPower.ιMulti R 2 v) =
      exteriorPower.ιMulti S 2 (f ∘ v) := by
  apply Subtype.ext
  have hι : ∀ x, OMA.S_mo_386860.wedgeRingMap σ f (ExteriorAlgebra.ι R x) =
      ExteriorAlgebra.ι S (f x) :=
    let _ : Algebra R (ExteriorAlgebra S N) :=
      RingHom.toAlgebra' ((algebraMap S (ExteriorAlgebra S N)).comp σ)
        fun r z => Algebra.commutes (σ r) z
    ExteriorAlgebra.lift_ι_apply _ _ _
  change OMA.S_mo_386860.wedgeRingMap σ f (List.ofFn fun i : Fin 2 => ExteriorAlgebra.ι R (v i)).prod =
    (List.ofFn fun i : Fin 2 => ExteriorAlgebra.ι S (f (v i))).prod
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
    List.prod_nil, mul_one, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_cons, List.prod_nil, mul_one, map_mul, hι, hι]

lemma wedge2_ind {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    {p : (⋀[R]^2 M) → Prop}
    (hgen : ∀ s₀ s₁ : M, p (exteriorPower.ιMulti R 2 ![s₀, s₁]))
    (h0 : p 0) (hadd : ∀ u v, p u → p v → p (u + v))
    (hsmul : ∀ (r : R) u, p u → p (r • u)) (z : ⋀[R]^2 M) : p z := by
  have hz : z ∈ (⊤ : Submodule R (⋀[R]^2 M)) := Submodule.mem_top
  rw [← exteriorPower.ιMulti_span] at hz
  refine Submodule.span_induction (fun _ ⟨v, hv⟩ => ?_) h0
    (fun u v _ _ => hadd u v) (fun r u _ => hsmul r u) hz
  have hv' : v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
  rw [← hv, hv']; exact hgen (v 0) (v 1)

lemma wedge2_ext {R : Type} [CommRing R] {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {φ ψ : (⋀[R]^2 M) →ₗ[R] N}
    (h : ∀ s₀ s₁ : M, φ (exteriorPower.ιMulti R 2 ![s₀, s₁]) =
      ψ (exteriorPower.ιMulti R 2 ![s₀, s₁])) : φ = ψ :=
  LinearMap.ext <| wedge2_ind h (by rw [map_zero, map_zero])
    (fun _ _ hu hv => by rw [map_add, map_add, hu, hv])
    (fun _ _ hu => by rw [map_smul, map_smul, hu])

noncomputable def wedge2PObjEquiv {X : Scheme.{0}} (F : X.Modules) (U : X.Opensᵒᵖ) :
    ((OMA.S_mo_386860.wedgePowerPresheaf F 2).obj U : Type) ≃ₗ[X.ringCatSheaf.obj.obj U]
      (⋀[X.ringCatSheaf.obj.obj U]^2 (F.val.obj U : Type)) :=
  LinearEquiv.refl _ _

lemma wedge2P_map_apply {X : Scheme.{0}} (F : X.Modules) {U₁ U₂ : X.Opensᵒᵖ} (inc : U₁ ⟶ U₂)
    (w : ⋀[X.ringCatSheaf.obj.obj U₁]^2 (F.val.obj U₁ : Type)) :
    wedge2PObjEquiv F U₂ ((OMA.S_mo_386860.wedgePowerPresheaf F 2).map inc
      ((wedge2PObjEquiv F U₁).symm w)) =
    OMA.S_mo_386860.wedgePowerMap (X.ringCatSheaf.obj.map inc).hom 2
      (OMA.S_mo_386860.presheafSemiMap F inc) w :=
  rfl

lemma wedge2P_map_gen {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S)
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (f : M →ₛₗ[σ] N) (s₀ s₁ : M) :
    OMA.S_mo_386860.wedgePowerMap σ 2 f (exteriorPower.ιMulti R 2 ![s₀, s₁]) =
      exteriorPower.ιMulti S 2 ![f s₀, f s₁] :=
  (wedgePowerMap_ιMulti σ f ![s₀, s₁]).trans
    (congrArg (exteriorPower.ιMulti S 2)
      (funext fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl))

lemma presheafSemiMap_eq {X : Scheme.{0}} (F : X.Modules) {U₁ U₂ : X.Opensᵒᵖ}
    (inc : U₁ ⟶ U₂) (s : (F.val.obj U₁ : Type)) :
    OMA.S_mo_386860.presheafSemiMap F inc s = F.val.map inc s :=
  rfl

lemma wedge2P_map {X : Scheme.{0}} (F : X.Modules) {U₁ U₂ : X.Opensᵒᵖ}
    (inc : U₁ ⟶ U₂) (s₀ s₁ : (F.val.obj U₁ : Type)) :
    wedge2PObjEquiv F U₂ ((OMA.S_mo_386860.wedgePowerPresheaf F 2).map inc
        ((wedge2PObjEquiv F U₁).symm
          (exteriorPower.ιMulti (X.ringCatSheaf.obj.obj U₁) 2 ![s₀, s₁]))) =
      exteriorPower.ιMulti (X.ringCatSheaf.obj.obj U₂) 2
        ![OMA.S_mo_386860.presheafSemiMap F inc s₀, OMA.S_mo_386860.presheafSemiMap F inc s₁] :=
  (wedge2P_map_apply F inc
    (exteriorPower.ιMulti (X.ringCatSheaf.obj.obj U₁) 2 ![s₀, s₁])).trans
    (wedge2P_map_gen (X.ringCatSheaf.obj.map inc).hom
      (OMA.S_mo_386860.presheafSemiMap F inc) s₀ s₁)

lemma wedge2P_ind_lin {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {A : Type} [AddCommGroup A] [Module R A] (e : A ≃ₗ[R] (⋀[R]^2 M))
    {pred : A → Prop}
    (hgen : ∀ s₀ s₁ : M, pred (e.symm (exteriorPower.ιMulti R 2 ![s₀, s₁])))
    (h0 : pred 0) (hadd : ∀ u v, pred u → pred v → pred (u + v))
    (hsmul : ∀ (r : R) u, pred u → pred (r • u)) (z : A) : pred z := by
  have h := wedge2_ind (p := fun w => pred (e.symm w)) hgen
    (e.symm.map_zero.symm ▸ h0)
    (fun u v hu hv => (e.symm.map_add u v).symm ▸ hadd _ _ hu hv)
    (fun r u hu => (e.symm.map_smul r u).symm ▸ hsmul r _ hu) (e z)
  rwa [e.symm_apply_apply] at h

lemma wedge2P_ind {X : Scheme.{0}} (F : X.Modules) (U : X.Opensᵒᵖ)
    {pred : ((OMA.S_mo_386860.wedgePowerPresheaf F 2).obj U : Type) → Prop}
    (hgen : ∀ s₀ s₁ : (F.val.obj U : Type),
      pred ((wedge2PObjEquiv F U).symm
        (exteriorPower.ιMulti (X.ringCatSheaf.obj.obj U) 2 ![s₀, s₁])))
    (h0 : pred 0) (hadd : ∀ u v, pred u → pred v → pred (u + v))
    (hsmul : ∀ (r : X.ringCatSheaf.obj.obj U) u, pred u → pred (r • u))
    (z : (OMA.S_mo_386860.wedgePowerPresheaf F 2).obj U) : pred z :=
  wedge2P_ind_lin (wedge2PObjEquiv F U) hgen h0 hadd hsmul z

lemma wedge2LocalMap_eq {X : Scheme.{0}} {P : PresheafOfModules X.ringCatSheaf.obj}
    {Q : X.Modules} {U₁ U₂ : X.Opensᵒᵖ} (inc : U₁ ⟶ U₂)
    (L₁ : (P.obj U₂ : Type) →ₗ[X.ringCatSheaf.obj.obj U₂] (Q.val.obj U₂ : Type))
    (L₂ : (P.obj U₁ : Type) →ₗ[X.ringCatSheaf.obj.obj U₁] (Q.val.obj U₁ : Type)) :
    (L₁ (P.map inc 0) = Q.val.map inc (L₂ 0)) ∧
    (∀ u v, L₁ (P.map inc u) = Q.val.map inc (L₂ u) →
      L₁ (P.map inc v) = Q.val.map inc (L₂ v) →
      L₁ (P.map inc (u + v)) = Q.val.map inc (L₂ (u + v))) ∧
    (∀ (r : X.ringCatSheaf.obj.obj U₁) u,
      L₁ (P.map inc u) = Q.val.map inc (L₂ u) →
      L₁ (P.map inc (r • u)) = Q.val.map inc (L₂ (r • u))) :=
  ⟨((congrArg L₁ (map_zero (P.map inc).hom)).trans (map_zero L₁)).trans
      ((congrArg (Q.val.map inc) (map_zero L₂)).trans (map_zero (Q.val.map inc).hom)).symm,
   fun u v hu hv =>
      ((congrArg L₁ (map_add (P.map inc).hom u v)).trans
        ((map_add L₁ _ _).trans (congrArg₂ (· + ·) hu hv))).trans
        ((map_add (Q.val.map inc).hom _ _).symm.trans
          (congrArg (Q.val.map inc) (map_add L₂ u v).symm)),
   fun r u hu =>
      ((congrArg L₁ (PresheafOfModules.map_smul P inc r u)).trans
        ((L₁.map_smul _ _).trans (congrArg _ hu))).trans
        (((congrArg (Q.val.map inc) (L₂.map_smul r u)).trans
          (PresheafOfModules.map_smul Q.val inc r _)).symm)⟩

noncomputable def wedge2LocalMapP (m : Fin 5) {V : C.X.Opens}
    (hV : V ≤ C.ch m) :
    ((OMA.S_mo_386860.wedgePowerPresheaf ((Fsh (C := C)) 0) 2).obj (op V) : Type) →ₗ[
      C.X.ringCatSheaf.obj.obj (op V)] (((WedgeTwoF (C := C)) 0).val.obj (op V) : Type) where
  toFun z := (wedge2LocalMap (C := C)) m hV (wedge2PObjEquiv ((Fsh (C := C)) 0) (op V) z)
  map_add' u v := ((wedge2LocalMap (C := C)) m hV).map_add
    (wedge2PObjEquiv ((Fsh (C := C)) 0) (op V) u) (wedge2PObjEquiv ((Fsh (C := C)) 0) (op V) v)
  map_smul' r u := ((wedge2LocalMap (C := C)) m hV).map_smul r (wedge2PObjEquiv ((Fsh (C := C)) 0) (op V) u)

lemma fsh0_π_surj (m : Fin 5) {V : C.X.Opens} (hV : V ≤ C.ch m)
    (s : ((Fsh (C := C)) 0).val.obj (op V)) :
    ∃ b : (powSh I10 (C.O 0)).val.obj (op V),
      (cokernel.π ((d3bar (C := C)) 0)).val.app (op V) b = s :=
  ⟨((fshCokerData (C := C)) 0 m).sec hV (((fshCokerData (C := C)) 0 m).equiv hV s),
    (((fshCokerData (C := C)) 0 m).equiv hV).symm_apply_apply s⟩

lemma wedge2LocalMap_nat_aux {X : Scheme.{0}} {BF F BG G : X.Modules}
    (πF : BF ⟶ F) (πG : BG ⟶ G) {U₁ U₂ : X.Opensᵒᵖ} (inc : U₁ ⟶ U₂)
    (hsurj : ∀ s : F.val.obj U₁, ∃ b : BF.val.obj U₁, πF.val.app U₁ b = s)
    (L₁ : ((OMA.S_mo_386860.wedgePowerPresheaf F 2).obj U₁ : Type) →ₗ[X.ringCatSheaf.obj.obj U₁]
      (G.val.obj U₁ : Type))
    (L₂ : ((OMA.S_mo_386860.wedgePowerPresheaf F 2).obj U₂ : Type) →ₗ[X.ringCatSheaf.obj.obj U₂]
      (G.val.obj U₂ : Type))
    (loc₁ : (⋀[X.ringCatSheaf.obj.obj U₁]^2 (F.val.obj U₁ : Type)) →ₗ[X.ringCatSheaf.obj.obj U₁]
      (G.val.obj U₁ : Type))
    (loc₂ : (⋀[X.ringCatSheaf.obj.obj U₂]^2 (F.val.obj U₂ : Type)) →ₗ[X.ringCatSheaf.obj.obj U₂]
      (G.val.obj U₂ : Type))
    (hL₁ : ∀ z, L₁ z = loc₁ (wedge2PObjEquiv F U₁ z))
    (hL₂ : ∀ z, L₂ z = loc₂ (wedge2PObjEquiv F U₂ z))
    (pair₁ : BF.val.obj U₁ → BF.val.obj U₁ → BG.val.obj U₁)
    (pair₂ : BF.val.obj U₂ → BF.val.obj U₂ → BG.val.obj U₂)
    (hloc₁ : ∀ b₀ b₁,
      loc₁ (exteriorPower.ιMulti (X.ringCatSheaf.obj.obj U₁) 2
        ![πF.val.app U₁ b₀, πF.val.app U₁ b₁]) = πG.val.app U₁ (pair₁ b₀ b₁))
    (hloc₂ : ∀ b₀ b₁,
      loc₂ (exteriorPower.ιMulti (X.ringCatSheaf.obj.obj U₂) 2
        ![πF.val.app U₂ b₀, πF.val.app U₂ b₁]) = πG.val.app U₂ (pair₂ b₀ b₁))
    (hpair : ∀ b₀ b₁, pair₂ (BF.val.map inc b₀) (BF.val.map inc b₁) = BG.val.map inc (pair₁ b₀ b₁))
    (z : (OMA.S_mo_386860.wedgePowerPresheaf F 2).obj U₁) :
    L₂ ((OMA.S_mo_386860.wedgePowerPresheaf F 2).map inc z) = G.val.map inc (L₁ z) := by
  have hlin := wedge2LocalMap_eq (P := OMA.S_mo_386860.wedgePowerPresheaf F 2) (Q := G) inc L₂ L₁
  refine wedge2P_ind F U₁ (fun s₀ s₁ => ?_) hlin.1 hlin.2.1 hlin.2.2 z
  obtain ⟨b₀, rfl⟩ := hsurj s₀
  obtain ⟨b₁, rfl⟩ := hsurj s₁
  let w₁ := exteriorPower.ιMulti (X.ringCatSheaf.obj.obj U₁) 2 ![πF.val.app U₁ b₀, πF.val.app U₁ b₁]
  have hv : ![OMA.S_mo_386860.presheafSemiMap F inc (πF.val.app U₁ b₀),
      OMA.S_mo_386860.presheafSemiMap F inc (πF.val.app U₁ b₁)] =
      ![πF.val.app U₂ (BF.val.map inc b₀), πF.val.app U₂ (BF.val.map inc b₁)] :=
    funext fun i => match i with
      | ⟨0, _⟩ => (presheafSemiMap_eq F inc _).trans
          (PresheafOfModules.naturality_apply πF.val inc b₀).symm
      | ⟨1, _⟩ => (presheafSemiMap_eq F inc _).trans
          (PresheafOfModules.naturality_apply πF.val inc b₁).symm
  have h1 := (hL₂ _).trans <| (congrArg loc₂ ((wedge2P_map F inc (πF.val.app U₁ b₀)
      (πF.val.app U₁ b₁)).trans
    (congrArg (exteriorPower.ιMulti (X.ringCatSheaf.obj.obj U₂) 2) hv))).trans
    (hloc₂ (BF.val.map inc b₀) (BF.val.map inc b₁))
  have h2 := (congrArg (πG.val.app U₂) (hpair b₀ b₁)).trans
    (PresheafOfModules.naturality_apply πG.val inc (pair₁ b₀ b₁))
  have h3 := congrArg (G.val.map inc)
    ((hL₁ _).trans ((congrArg loc₁ ((wedge2PObjEquiv F U₁).apply_symm_apply w₁)).trans
      (hloc₁ b₀ b₁)))
  exact h1.trans (h2.trans h3.symm)

lemma wedge2LocalMap_nat (m : Fin 5) {V₁ V₂ : C.X.Opens} (hle : V₁ ≤ V₂)
    (hV₂ : V₂ ≤ C.ch m)
    (z : (OMA.S_mo_386860.wedgePowerPresheaf ((Fsh (C := C)) 0) 2).obj (op V₂)) :
    (wedge2LocalMapP (C := C)) m (le_trans hle hV₂)
      ((OMA.S_mo_386860.wedgePowerPresheaf ((Fsh (C := C)) 0) 2).map (homOfLE hle).op z) =
    ((WedgeTwoF (C := C)) 0).val.map (homOfLE hle).op ((wedge2LocalMapP (C := C)) m hV₂ z) :=
  wedge2LocalMap_nat_aux (cokernel.π ((d3bar (C := C)) 0)) (cokernel.π ((gamma (C := C)) 0))
    (homOfLE hle).op (fsh0_π_surj m hV₂)
    ((wedge2LocalMapP (C := C)) m hV₂) ((wedge2LocalMapP (C := C)) m (le_trans hle hV₂))
    ((wedge2LocalMap (C := C)) m hV₂) ((wedge2LocalMap (C := C)) m (le_trans hle hV₂))
    (fun _ => rfl) (fun _ => rfl)
    (fun b₀ b₁ q => C.mul0 (op V₂) (b₀ q.1.1) (b₁ q.1.2) + C.mul0 (op V₂) (b₀ q.1.2) (b₁ q.1.1))
    (fun b₀ b₁ q => C.mul0 (op V₁) (b₀ q.1.1) (b₁ q.1.2) + C.mul0 (op V₁) (b₀ q.1.2) (b₁ q.1.1))
    (wedge2LocalMap_π m hV₂) (wedge2LocalMap_π m (le_trans hle hV₂))
    (fun b₀ b₁ => funext fun q =>
      (congrArg₂ (· + ·) (C.mul0_nat (homOfLE hle).op (b₀ q.1.1) (b₁ q.1.2))
        (C.mul0_nat (homOfLE hle).op (b₀ q.1.2) (b₁ q.1.1))).trans
        (map_add ((C.O 0).val.map (homOfLE hle).op).hom _ _).symm) z

lemma wedge2LocalMap_eq_of_charts (m₁ m₂ : Fin 5) {V : C.X.Opens}
    (h1 : V ≤ C.ch m₁) (h2 : V ≤ C.ch m₂) :
    (wedge2LocalMap (C := C)) m₁ h1 = (wedge2LocalMap (C := C)) m₂ h2 :=
  wedge2_ext fun s₀ s₁ => by
    obtain ⟨b₀, rfl⟩ := fsh0_π_surj m₁ h1 s₀
    obtain ⟨b₁, rfl⟩ := fsh0_π_surj m₁ h1 s₁
    exact (wedge2LocalMap_π m₁ h1 b₀ b₁).trans (wedge2LocalMap_π m₂ h2 b₀ b₁).symm

lemma wedge2LocalMap_agree (m₁ m₂ : Fin 5) {V : C.X.Opens}
    (h1 : V ≤ C.ch m₁) (h2 : V ≤ C.ch m₂)
    (z : (OMA.S_mo_386860.wedgePowerPresheaf ((Fsh (C := C)) 0) 2).obj (op V)) :
    (wedge2LocalMapP (C := C)) m₁ h1 z = (wedge2LocalMapP (C := C)) m₂ h2 z :=
  LinearMap.congr_fun (wedge2LocalMap_eq_of_charts m₁ m₂ h1 h2)
    (wedge2PObjEquiv ((Fsh (C := C)) 0) (op V) z)

lemma glueFromCharts_ex {P : PresheafOfModules C.X.ringCatSheaf.obj}
    {Q : C.X.Modules}
    (loc : ∀ (m : Fin 5) {V : C.X.Opens}, V ≤ C.ch m →
      (P.obj (op V) : Type) →ₗ[C.X.ringCatSheaf.obj.obj (op V)]
        (Q.val.obj (op V) : Type))
    (hnat : ∀ (m : Fin 5) {V₁ V₂ : C.X.Opens} (hle : V₁ ≤ V₂)
      (hV₂ : V₂ ≤ C.ch m) (z : P.obj (op V₂)),
      loc m (le_trans hle hV₂) (P.map (homOfLE hle).op z) =
        Q.val.map (homOfLE hle).op (loc m hV₂ z))
    (hagr : ∀ (m₁ m₂ : Fin 5) {V : C.X.Opens}
      (h1 : V ≤ C.ch m₁) (h2 : V ≤ C.ch m₂) (z : P.obj (op V)),
      loc m₁ h1 z = loc m₂ h2 z)
    (W : C.X.Opens) (z : P.obj (op W)) :
    ∃! w : (Q.val.obj (op W) : Type), ∀ m : Fin 5,
      Q.val.map (homOfLE (inf_le_left : W ⊓ C.ch m ≤ W)).op w =
        loc m inf_le_right (P.map (homOfLE inf_le_left).op z) := by
  obtain ⟨w, hw, hu⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨Q.val.presheaf, Q.isSheaf⟩
    (fun m : Fin 5 => W ⊓ C.ch m) W (fun _ => homOfLE inf_le_left)
    (C.hcov W)
    (fun m => loc m inf_le_right (P.map (homOfLE inf_le_left).op z))
    (fun m₁ m₂ =>
      (hnat m₁ inf_le_left inf_le_right _).symm.trans
        ((congrArg (loc m₁ _)
          (mod_res_comp P inf_le_left inf_le_left inf_le_right inf_le_left z)).trans
          ((hagr m₁ m₂ (le_trans inf_le_left inf_le_right)
            (le_trans inf_le_right inf_le_right) _).trans
            (hnat m₂ inf_le_right inf_le_right _))))
  exact ⟨w, hw, hu⟩

noncomputable def glueFromCharts {P : PresheafOfModules C.X.ringCatSheaf.obj}
    {Q : C.X.Modules}
    (loc : ∀ (m : Fin 5) {V : C.X.Opens}, V ≤ C.ch m →
      (P.obj (op V) : Type) →ₗ[C.X.ringCatSheaf.obj.obj (op V)]
        (Q.val.obj (op V) : Type))
    (hnat : ∀ (m : Fin 5) {V₁ V₂ : C.X.Opens} (hle : V₁ ≤ V₂)
      (hV₂ : V₂ ≤ C.ch m) (z : P.obj (op V₂)),
      loc m (le_trans hle hV₂) (P.map (homOfLE hle).op z) =
        Q.val.map (homOfLE hle).op (loc m hV₂ z))
    (hagr : ∀ (m₁ m₂ : Fin 5) {V : C.X.Opens}
      (h1 : V ≤ C.ch m₁) (h2 : V ≤ C.ch m₂) (z : P.obj (op V)),
      loc m₁ h1 z = loc m₂ h2 z) :
    P ⟶ Q.val where
  app W := ModuleCat.ofHom
    { toFun := fun z => (glueFromCharts_ex loc hnat hagr W.unop z).choose
      map_add' := fun z₁ z₂ => (glueFromCharts_ex loc hnat hagr W.unop (z₁ + z₂)).unique
        (glueFromCharts_ex loc hnat hagr W.unop (z₁ + z₂)).choose_spec.1 fun m =>
          (map_add (Q.val.map (homOfLE inf_le_left).op).hom _ _).trans
            ((congrArg₂ (· + ·) ((glueFromCharts_ex loc hnat hagr W.unop z₁).choose_spec.1 m)
              ((glueFromCharts_ex loc hnat hagr W.unop z₂).choose_spec.1 m)).trans
              ((map_add (loc m inf_le_right) _ _).symm.trans
                (congrArg (loc m inf_le_right)
                  (map_add (P.map (homOfLE inf_le_left).op).hom z₁ z₂).symm)))
      map_smul' := fun r z => (glueFromCharts_ex loc hnat hagr W.unop (r • z)).unique
        (glueFromCharts_ex loc hnat hagr W.unop (r • z)).choose_spec.1 fun m =>
          (PresheafOfModules.map_smul Q.val (homOfLE inf_le_left).op r _).trans
            ((congrArg _ ((glueFromCharts_ex loc hnat hagr W.unop z).choose_spec.1 m)).trans
              (((loc m inf_le_right).map_smul _ _).symm.trans
                (congrArg (loc m inf_le_right)
                  (PresheafOfModules.map_smul P (homOfLE inf_le_left).op r z).symm))) }
  naturality {W₁ W₂} inc := ModuleCat.hom_ext (LinearMap.ext fun z =>
    let z' : P.obj W₂ := P.map inc z
    ((glueFromCharts_ex loc hnat hagr W₂.unop z').unique
      (fun m => by
        let k : W₂.unop ⊓ C.ch m ⟶ W₁.unop ⊓ C.ch m :=
          homOfLE (inf_le_inf_right _ inc.unop.le)
        exact (mod_res_comm Q.val (homOfLE inf_le_left) inc.unop
          k (homOfLE inf_le_left) (glueFromCharts_ex loc hnat hagr W₁.unop z).choose).trans
          ((congrArg _ ((glueFromCharts_ex loc hnat hagr W₁.unop z).choose_spec.1 m)).trans
            ((hnat m k.le inf_le_right _).symm.trans
              (congrArg (loc m inf_le_right)
                (mod_res_comm P k (homOfLE inf_le_left) (homOfLE inf_le_left) inc.unop z)))))
      (glueFromCharts_ex loc hnat hagr W₂.unop z').choose_spec.1).symm)

lemma glueFromCharts_chart {P : PresheafOfModules C.X.ringCatSheaf.obj}
    {Q : C.X.Modules}
    (loc : ∀ (m : Fin 5) {V : C.X.Opens}, V ≤ C.ch m →
      (P.obj (op V) : Type) →ₗ[C.X.ringCatSheaf.obj.obj (op V)]
        (Q.val.obj (op V) : Type))
    (hnat : ∀ (m : Fin 5) {V₁ V₂ : C.X.Opens} (hle : V₁ ≤ V₂)
      (hV₂ : V₂ ≤ C.ch m) (z : P.obj (op V₂)),
      loc m (le_trans hle hV₂) (P.map (homOfLE hle).op z) =
        Q.val.map (homOfLE hle).op (loc m hV₂ z))
    (hagr : ∀ (m₁ m₂ : Fin 5) {V : C.X.Opens}
      (h1 : V ≤ C.ch m₁) (h2 : V ≤ C.ch m₂) (z : P.obj (op V)),
      loc m₁ h1 z = loc m₂ h2 z)
    (m : Fin 5) {V : C.X.Opens} (hV : V ≤ C.ch m) (z : P.obj (op V)) :
    (glueFromCharts loc hnat hagr).app (op V) z = loc m hV z := by
  have hspec : Q.val.map (homOfLE (inf_le_left : V ⊓ C.ch m ≤ V)).op
      ((glueFromCharts loc hnat hagr).app (op V) z) =
      Q.val.map (homOfLE (inf_le_left : V ⊓ C.ch m ≤ V)).op (loc m hV z) :=
    ((glueFromCharts_ex loc hnat hagr V z).choose_spec.1 m).trans
      (hnat m (inf_le_left : V ⊓ C.ch m ≤ V) hV z)
  have hinv : (homOfLE (inf_le_left : V ⊓ C.ch m ≤ V)).op ≫
      (eqToHom (inf_eq_left.mpr hV).symm).op = 𝟙 (op V) := Quiver.Hom.unop_inj rfl
  have h' := congrArg (Q.val.map (eqToHom (inf_eq_left.mpr hV).symm).op) hspec
  rw [← Q.val.map_comp_apply, ← Q.val.map_comp_apply, hinv, Q.val.map_id] at h'
  exact h'

noncomputable def wedge2FPre :
    OMA.S_mo_386860.wedgePowerPresheaf ((Fsh (C := C)) 0) 2 ⟶ ((WedgeTwoF (C := C)) 0).val :=
  glueFromCharts (wedge2LocalMapP (C := C)) (wedge2LocalMap_nat (C := C)) (wedge2LocalMap_agree (C := C))

noncomputable def wedge2LinearCongr {R M N : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    (⋀[R]^2 M) ≃ₗ[R] (⋀[R]^2 N) :=
  let fwd : (⋀[R]^2 M) →ₗ[R] (⋀[R]^2 N) :=
    OMA.S_mo_386860.wedgePowerMap (RingHom.id R) 2 e.toLinearMap
  let bwd : (⋀[R]^2 N) →ₗ[R] (⋀[R]^2 M) :=
    OMA.S_mo_386860.wedgePowerMap (RingHom.id R) 2 e.symm.toLinearMap
  LinearEquiv.ofLinearMap fwd bwd
    (wedge2_ext fun n₀ n₁ => by
      dsimp only [fwd, bwd, LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq]
      rw [wedgePowerMap_ιMulti, wedgePowerMap_ιMulti]
      refine congrArg (exteriorPower.ιMulti R 2) (funext fun i => ?_)
      fin_cases i <;> exact e.apply_symm_apply _)
    (wedge2_ext fun m₀ m₁ => by
      dsimp only [fwd, bwd, LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq]
      rw [wedgePowerMap_ιMulti, wedgePowerMap_ιMulti]
      refine congrArg (exteriorPower.ιMulti R 2) (funext fun i => ?_)
      fin_cases i <;> exact e.symm_apply_apply _)

lemma wedge2LocalMap_bijective (m : Fin 5) (V : C.X.Opens)
    (hV : V ≤ C.ch m) :
    Function.Bijective ((wedge2LocalMap (C := C)) m hV) := by
  let eF := ((fshCokerData (C := C)) 0 m).equiv hV
  let eW := ((w2f0CokerData (C := C)) m).equiv hV
  let a6 := alt6R (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)
  let eM := wedge2I6Equiv (C.h2 (op V)) m (C.xC m hV) (C.xC_self m hV)
  let eTot := (wedge2LinearCongr eF).trans (eM.trans eW.symm)
  have hlin : (wedge2LocalMap (C := C)) m hV = eTot.toLinearMap := wedge2_ext fun s₀ s₁ => by
    have hL : (wedge2LocalMap (C := C)) m hV (exteriorPower.ιMulti _ 2 ![s₀, s₁]) =
        eW.symm (a6 (eF.toLinearMap ∘ ![s₀, s₁])) :=
      congrArg eW.symm (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti
        (a6.compLinearMap eF.toLinearMap) ![s₀, s₁])
    have h1 : wedge2LinearCongr eF (exteriorPower.ιMulti _ 2 ![s₀, s₁]) =
        exteriorPower.ιMulti _ 2 (eF.toLinearMap ∘ ![s₀, s₁]) :=
      wedgePowerMap_ιMulti (RingHom.id _) eF.toLinearMap ![s₀, s₁]
    have h2 : eM (exteriorPower.ιMulti _ 2 (eF.toLinearMap ∘ ![s₀, s₁])) =
        a6 (eF.toLinearMap ∘ ![s₀, s₁]) :=
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti a6 _
    exact hL.trans (congrArg eW.symm ((congrArg eM h1).trans h2)).symm
  rw [hlin]; exact eTot.bijective

noncomputable def wedge2FIso : OMA.S_mo_386860.wedgePower ((Fsh (C := C)) 0) 2 ≅ (WedgeTwoF (C := C)) 0 :=
  sheafifyIsoOfChartBij C.hcov (OMA.S_mo_386860.wedgePowerPresheaf ((Fsh (C := C)) 0) 2) ((WedgeTwoF (C := C)) 0) (wedge2FPre (C := C))
    fun m V hV => by
      have hbij := (wedge2LocalMap_bijective (C := C)) m V hV
      have heq : ∀ z, (wedge2FPre (C := C)).app (op V) z =
          (wedge2LocalMap (C := C)) m hV (wedge2PObjEquiv ((Fsh (C := C)) 0) (op V) z) :=
        glueFromCharts_chart (P := OMA.S_mo_386860.wedgePowerPresheaf ((Fsh (C := C)) 0) 2)
          (Q := (WedgeTwoF (C := C)) 0) (wedge2LocalMapP (C := C)) (wedge2LocalMap_nat (C := C)) (wedge2LocalMap_agree (C := C)) m hV
      exact ⟨fun u v h => (wedge2PObjEquiv ((Fsh (C := C)) 0) (op V)).injective
          (hbij.1 ((heq u).symm.trans (h.trans (heq v)))),
        fun w => let ⟨z, hz⟩ := hbij.2 w
          ⟨(wedge2PObjEquiv ((Fsh (C := C)) 0) (op V)).symm z, (heq _).trans hz⟩⟩

end AbstractKoszul

/-- `O(d)` has `H^k(O(d)) = 0` whenever `1 ≤ k` and (`k = 4 → -4 ≤ d`). -/
lemma serreTwist_H_zero (d : ℤ) (k : ℕ) (hk : 1 ≤ k) (h4 : k = 4 → -4 ≤ d) :
    Subsingleton (Sheaf.H ((toAb K2).obj (serreTwist K2 4 d)) k) := by
  by_cases heq : k = 4
  · subst heq; exact serreTwist_H_four_zero_of_ge K2 d (h4 rfl)
  · exact serreTwist_H_zero_of_ne_four K2 d k hk heq

lemma mod_H_zero_of_iso {X : Scheme.{0}} {A B : X.Modules}
    (e : A ≅ B) (k : ℕ) (hA : Subsingleton (Sheaf.H ((toAbX X).obj A) k)) :
    Subsingleton (Sheaf.H ((toAbX X).obj B) k) :=
  H_succ_zero_of_iso ((toAbX X).mapIso e.symm) k hA

lemma mod_H_nontrivial_of_iso {X : Scheme.{0}} {A B : X.Modules}
    (e : A ≅ B) (k : ℕ) (hA : Nontrivial (Sheaf.H ((toAbX X).obj A) k)) :
    Nontrivial (Sheaf.H ((toAbX X).obj B) k) :=
  H_nontrivial_of_iso ((toAbX X).mapIso e) k hA

lemma H_twistFunctor_sub {K : Type} [Field K] (M : (projSpace K 4).Modules) (t : ℤ) (k : ℕ)
    (h : Subsingleton (Sheaf.H ((toAb K).obj
      ((tensorSheafFunctor (serreTwist K 4 t)).obj M)) k)) :
    Subsingleton (Sheaf.H ((toAb K).obj (OMA.S_mo_386860.twist K 4 M t)) k) :=
  h

lemma H_twistFunctor_nt {K : Type} [Field K] (M : (projSpace K 4).Modules) (t : ℤ) (k : ℕ)
    (h : Nontrivial (Sheaf.H ((toAb K).obj
      ((tensorSheafFunctor (serreTwist K 4 t)).obj M)) k)) :
    Nontrivial (Sheaf.H ((toAb K).obj (OMA.S_mo_386860.twist K 4 M t)) k) :=
  h

/-- `F = Ω²_{P⁴_K}(3)` is Castelnuovo-Mumford `0`-regular. -/
lemma fsh0_isCMRegular : OMA.S_mo_386860.IsCMRegular K2 4 ((Fsh (C := stdCtx)) 0) 0 := fun i hi => by
  let t : ℤ := 0 - (i : ℤ)
  have hK : Subsingleton (Sheaf.H ((toAbX stdCtx.X).obj ((Ksh (C := stdCtx)) t)) (i + 1)) :=
    H_zero_of_shortExact ((ksh_shortExact (C := stdCtx)) t) (i + 1)
      (powSh_H_zero (X := stdCtx.X) I5 (stdCtx.O (t - 1)) (i + 1)
        (serreTwist_H_zero (t - 1) (i + 1) (by omega) (by omega)))
      (serreTwist_H_zero (t - 2) (i + 2) (by omega) (by omega))
  have hF : Subsingleton (Sheaf.H ((toAbX stdCtx.X).obj ((Fsh (C := stdCtx)) t)) i) :=
    H_zero_of_shortExact ((fsh_shortExact (C := stdCtx)) t) i
      (powSh_H_zero (X := stdCtx.X) I10 (stdCtx.O t) i
        (serreTwist_H_zero t i (by omega) (by omega))) hK
  have hFt : Subsingleton (Sheaf.H ((toAb K2).obj
      ((tensorSheafFunctor (serreTwist K2 4 t)).obj ((Fsh (C := stdCtx)) 0))) i) :=
    mod_H_zero_of_iso (X := stdCtx.X) (twistFshIso (stdTwistPkg t)).symm i hF
  exact H_twistFunctor_sub ((Fsh (C := stdCtx)) 0) t i hFt

/-- `H^1(P^4_{K2}, (⋀² F)(-1)) ≠ 0`, so `⋀² F` is not `0`-regular. -/
lemma wedge2F_H1_neg1_nontrivial :
    Nontrivial (Sheaf.H ((toAb K2).obj
      (OMA.S_mo_386860.twist K2 4 (OMA.S_mo_386860.wedgePower ((Fsh (C := stdCtx)) 0) 2)
        ((2 : ℤ) * 0 - (1 : ℤ)))) 1) := by
  have h4 : Nontrivial (Sheaf.H ((toAbX stdCtx.X).obj
      (prodSh (X := stdCtx.X) (stdCtx.O (-5)) ((Ksh (C := stdCtx)) (-3)))) 4) :=
    prodSh_H_nontrivial_left (X := stdCtx.X) (stdCtx.O (-5)) ((Ksh (C := stdCtx)) (-3)) 4
      (serreTwist_H_four_neg5_nontrivial K2)
  have h3_D2K : Nontrivial (Sheaf.H ((toAbX stdCtx.X).obj (D2K_m1 (C := stdCtx))) 3) :=
    H_nontrivial_of_shortExact (d2k_shortExact (C := stdCtx)) 3 h4
      (powSh_H_zero (X := stdCtx.X) I15 (stdCtx.O (-3)) 4
        (serreTwist_H_four_zero_of_ge K2 (-3) (by omega)))
  have h3_Km1 : Subsingleton (Sheaf.H ((toAbX stdCtx.X).obj ((Ksh (C := stdCtx)) (-1))) 3) :=
    H_zero_of_shortExact ((ksh_shortExact (C := stdCtx)) (-1)) 3
      (powSh_H_zero (X := stdCtx.X) I5 (stdCtx.O (-1 - 1)) 3
        (serreTwist_H_zero_of_ne_four K2 (-1 - 1) 3 (by omega) (by omega)))
      (serreTwist_H_four_zero_of_ge K2 (-1 - 2) (by omega))
  have h2_M : Nontrivial (Sheaf.H ((toAbX stdCtx.X).obj (M_m1 (C := stdCtx))) 2) :=
    H_nontrivial_of_shortExact (m_shortExact (C := stdCtx)) 2 h3_D2K
      (powSh_H_zero (X := stdCtx.X) I10 ((Ksh (C := stdCtx)) (-1)) 3 h3_Km1)
  have h1_cok : Nontrivial (Sheaf.H ((toAbX stdCtx.X).obj (cokernel (gammabar (C := stdCtx)))) 1) :=
    H_nontrivial_of_shortExact (gammabar_shortExact (C := stdCtx)) 1 h2_M
      (powSh_H_zero (X := stdCtx.X) I45 (stdCtx.O (-1)) 2
        (serreTwist_H_zero_of_ne_four K2 (-1) 2 (by omega) (by omega)))
  have h1_w2f := mod_H_nontrivial_of_iso (X := stdCtx.X)
    (cokerGammabarIsoWedgeTwoF (C := stdCtx)) 1 h1_cok
  have h1_a := mod_H_nontrivial_of_iso (X := stdCtx.X)
    (twistWedgeTwoFIso (stdTwistPkg (-1))).symm 1 h1_w2f
  have h1_b := mod_H_nontrivial_of_iso (X := stdCtx.X)
    ((tensorSheafFunctor (serreTwist K2 4 (-1))).mapIso (wedge2FIso (C := stdCtx)).symm) 1 h1_a
  have h1_c := H_twistFunctor_nt (OMA.S_mo_386860.wedgePower ((Fsh (C := stdCtx)) 0) 2) (-1) 1 h1_b
  have hcast : ∀ (q : ℤ), q = -1 →
      Nontrivial (Sheaf.H ((toAb K2).obj
        (OMA.S_mo_386860.twist K2 4 (OMA.S_mo_386860.wedgePower ((Fsh (C := stdCtx)) 0) 2) q)) 1) := by
    intro q hq; subst hq; exact h1_c
  exact hcast ((2 : ℤ) * 0 - (1 : ℤ)) (by omega)

end OMA.P_mo_386860

/-- Disproof of the positive-characteristic Castelnuovo-Mumford regularity bound for symmetric and
wedge powers (`mo-386860`): over `K = AlgebraicClosure (ZMod 2)` (`p = 2`), for `n = 4`, `k = 2`,
and `r = 0`, the rank-6 vector bundle `F = Ω²_{P⁴_K}(3)` is `0`-regular, whereas
`H^1(P^4_K, (⋀² F)(-1)) ≠ 0`, so `⋀² F` is not `0`-regular. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386860.main) := fun hmain => by
  have hreg : OMA.S_mo_386860.IsCMRegular OMA.P_mo_386860.K2 4
      (OMA.S_mo_386860.wedgePower ((OMA.P_mo_386860.Fsh (C := OMA.P_mo_386860.stdCtx)) 0) 2)
      ((2 : ℤ) * 0) :=
    (hmain OMA.P_mo_386860.K2 2 Nat.prime_two OMA.P_mo_386860.charP_K2 4 2
      (by omega) (le_refl 2) 0 ((OMA.P_mo_386860.Fsh (C := OMA.P_mo_386860.stdCtx)) 0)
      (OMA.P_mo_386860.fsh0_isVectorBundle (C := OMA.P_mo_386860.stdCtx))
      OMA.P_mo_386860.fsh0_isCMRegular).2
  exact (not_subsingleton_iff_nontrivial.mpr OMA.P_mo_386860.wedge2F_H1_neg1_nontrivial)
    (hreg 1 Nat.one_pos)
