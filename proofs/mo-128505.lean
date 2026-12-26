import OMAStatements.S_mo_128505
import Mathlib

universe u v w

namespace OMA_Helpers
open CategoryTheory CategoryTheory.Limits OMA.S_mo_128505

theorem comonadic {C : Type v} {D : Type w} [Category.{u} C] [Category.{u} D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [HasFiniteLimits C]
    [PreservesFiniteLimits F] [F.ReflectsIsomorphisms] :
    PreservesFiniteLimits adj.toComonad.toFunctor ∧ (Comonad.comparison adj).IsEquivalence ∧
      Nonempty (Comonad.comparison adj ⋙ adj.toComonad.forget ≅ F) := by
  refine ⟨?_, ?_, ⟨Comonad.comparisonForget adj⟩⟩
  · have : PreservesLimitsOfSize.{0, 0} G := adj.rightAdjoint_preservesLimits
    have : PreservesFiniteLimits G := PreservesLimitsOfSize.preservesFiniteLimits G
    exact comp_preservesFiniteLimits G F
  · haveI : Comonad.PreservesLimitOfIsCoreflexivePair F := ⟨fun _ _ f g _ => inferInstance⟩
    haveI : HasCoreflexiveEqualizers C := ⟨fun _ _ f g _ => inferInstance⟩
    exact (Comonad.comonadicOfHasPreservesCoreflexiveEqualizersOfReflectsIsomorphisms adj).eqv

abbrev Q (P : Type u) : (Discrete P ⥤ Type u) ⥤ Over P :=
  evalToOver fun p => (evaluation (Discrete P) (Type u)).obj ⟨p⟩

theorem Q_fst {P : Type u} {X Y : Discrete P ⥤ Type u} (g : (Q P).obj X ⟶ (Q P).obj Y)
    (z : Σ p : P, X.obj ⟨p⟩) : (g.left z : Σ p : P, Y.obj ⟨p⟩).1 = z.1 :=
  congrArg (fun h => h z) (Over.w g)

instance (P : Type u) : (Q P).Faithful where
  map_injective {X Y f g} h := by
    ext ⟨p⟩ x
    have := congrArg (fun k => (k.left (⟨p, x⟩ : Σ p : P, X.obj ⟨p⟩) : Σ p : P, Y.obj ⟨p⟩)) h
    exact eq_of_heq (Sigma.mk.inj this).2

instance (P : Type u) : (Q P).Full where
  map_surjective {X Y} g := by
    refine ⟨Discrete.natTrans fun p => TypeCat.ofHom fun x =>
      cast (congrArg (fun q => Y.obj ⟨q⟩) (Q_fst g ⟨p.as, x⟩))
        (g.left (⟨p.as, x⟩ : Σ p : P, X.obj ⟨p⟩) : Σ p : P, Y.obj ⟨p⟩).2, ?_⟩
    apply Over.OverMorphism.ext
    ext z
    obtain ⟨p, x⟩ := z
    exact Sigma.ext (Q_fst g ⟨p, x⟩).symm (cast_heq _ _)

instance (P : Type u) : (Q P).EssSurj where
  mem_essImage Y := by
    refine ⟨Discrete.functor fun p => {y : Y.left // Y.hom y = p}, ⟨Over.isoMk
      (Equiv.toIso (Equiv.sigmaFiberEquiv (fun y : Y.left => (Y.hom y : P)))) ?_⟩⟩
    ext z
    exact z.2.2

instance (P : Type u) : (Q P).IsEquivalence where

variable {C : Type v} [Category.{u} C] {P : Type u} (pt : P → (C ⥤ Type u))

def fam : C ⥤ (Discrete P ⥤ Type u) where
  obj X := Discrete.functor fun p => (pt p).obj X
  map f := Discrete.natTrans fun p => (pt p.as).map f

noncomputable def famEquiv [HasProducts.{u} C] (R : P → (Type u ⥤ C)) (adj : ∀ p, pt p ⊣ R p)
    (X : C) (Y : Discrete P ⥤ Type u) :
    ((fam pt).obj X ⟶ Y) ≃ (X ⟶ ∏ᶜ fun p => (R p).obj (Y.obj ⟨p⟩)) where
  toFun α := Pi.lift fun p => (adj p).homEquiv X (Y.obj ⟨p⟩) (α.app ⟨p⟩)
  invFun g := Discrete.natTrans fun p =>
    ((adj p.as).homEquiv X (Y.obj ⟨p.as⟩)).symm
      (g ≫ Pi.π (fun p => (R p).obj (Y.obj ⟨p⟩)) p.as)
  left_inv α := by
    apply NatTrans.ext
    funext ⟨p⟩
    exact (congrArg ((adj p).homEquiv X (Y.obj ⟨p⟩)).symm
      (Pi.lift_π (f := fun p => (R p).obj (Y.obj ⟨p⟩))
        (fun p => (adj p).homEquiv X (Y.obj ⟨p⟩) (α.app ⟨p⟩)) p)).trans
      (Equiv.symm_apply_apply ((adj p).homEquiv X (Y.obj ⟨p⟩)) (α.app ⟨p⟩))
  right_inv g := by
    apply Pi.hom_ext
    intro p
    rw [Pi.lift_π]
    exact Equiv.apply_symm_apply ((adj p).homEquiv X (Y.obj ⟨p⟩)) _

noncomputable def famAdj [HasProducts.{u} C] (R : P → (Type u ⥤ C)) (adj : ∀ p, pt p ⊣ R p) :
    Σ G, fam pt ⊣ G :=
  ⟨_, Adjunction.adjunctionOfEquivRight (famEquiv pt R adj) (by
      intro X' X Y f g
      apply Pi.hom_ext
      intro p
      simp only [famEquiv, Equiv.coe_fn_mk, Category.assoc, Pi.lift_π]
      exact (adj p).homEquiv_naturality_left f (g.app ⟨p⟩))⟩

end OMA_Helpers

open CategoryTheory CategoryTheory.Limits OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_128505.main := by
  refine ⟨?_, fun P => ⟨(Q P).asEquivalence⟩, ?_⟩
  · intro C D _ _ J K fStar fPush adj _ _
    exact comonadic adj
  · intro C _ J P pt R hadj hlim hcons
    let adj := (famAdj pt R fun p => (hadj p).some).2.comp (Q P).asEquivalence.toAdjunction
    have hF : PreservesFiniteLimits (fam pt) :=
      preservesFiniteLimits_of_evaluation _ fun p => hlim p.as
    have : PreservesFiniteLimits (fam pt ⋙ (Q P).asEquivalence.functor) :=
      comp_preservesFiniteLimits _ (Q P)
    have : (fam pt).ReflectsIsomorphisms := ⟨fun f hf => hcons f fun p =>
      inferInstanceAs (IsIso (((fam pt).map f).app ⟨p⟩))⟩
    have : (fam pt ⋙ (Q P).asEquivalence.functor).ReflectsIsomorphisms :=
      inferInstanceAs (fam pt ⋙ Q P).ReflectsIsomorphisms
    obtain ⟨h1, h2, ⟨i⟩⟩ := comonadic adj
    exact ⟨adj.toComonad, h1, (Comonad.comparison adj).asEquivalence,
      ⟨i ≪≫ NatIso.ofComponents (fun X => Iso.refl _) (fun f => by
        apply Over.OverMorphism.ext; ext z; rfl)⟩⟩
