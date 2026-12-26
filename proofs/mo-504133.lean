import OMAStatements.S_mo_504133
import Mathlib
-- ID: mo-504133
-- UTC: 2026-12-25T13:16:31Z
-- SHA: d8aee8dc4330fbdf7872d71a0a9b352c53ef1e48
-- Model: GPT-6
open CategoryTheory Limits PreGaloisCategory PointedGaloisObject Functor
open OMA.S_mo_504133
open scoped FintypeCatDiscrete

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_504133.main := by
  intro C inst gal
  classical
  have maps (F G : C ⥤ FintypeCat) [FiberFunctor F] [FiberFunctor G] :
      Nonempty (F ⟶ G) := by
    let D := incl F ⋙ G ⋙ FintypeCat.incl
    have (i : PointedGaloisObject F) : Finite (D.obj i) :=
      inferInstanceAs (Finite (G.obj i.obj))
    have (i : PointedGaloisObject F) : Nonempty (D.obj i) :=
      nonempty_fiber_of_isConnected G i.obj
    obtain ⟨s, hs⟩ := nonempty_sections_of_finite_cofiltered_system D
    let t := (Types.sectionsEquiv D) ⟨s, hs⟩
    let l := (Types.limitEquivSections (D ⋙ uliftFunctor)).symm t
    let m := (colimitCoyonedaHomIsoLimit' (incl F) (G ⋙ FintypeCat.incl)).inv l
    let n := (colimit.isoColimitCocone ⟨cocone F, isColimit F⟩).inv ≫ m
    exact ⟨(FullyFaithful.whiskeringRight (FullyFaithful.ofFullyFaithful FintypeCat.incl) C).preimage n⟩
  have conn (P Q : Point C) : Nonempty (P ⟶ Q) := by
    let := P.isFib
    let := Q.isFib
    obtain ⟨f⟩ := maps P.fib Q.fib
    obtain ⟨g⟩ := maps Q.fib P.fib
    have : IsIso (f ≫ g) := FibreFunctor.end_isIso _ _
    have : IsIso (g ≫ f) := FibreFunctor.end_isIso _ _
    have : IsIso f := by
      exact ⟨⟨g ≫ inv (f ≫ g), by rw [← Category.assoc, IsIso.hom_inv_id], by
        have := mono_of_mono g f
        rw [← cancel_mono g]
        simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]⟩⟩
    exact ⟨asIso f⟩
  let P : Point C := ⟨GaloisCategory.getFiberFunctor C, inferInstance⟩
  let _ := P.isFib
  let e (Q : Point C) : P.fib ≅ Q.fib := (conn P Q).some
  let path (Q : Point C) : P ≅ Q :=
    ⟨e Q, (e Q).symm, by change e Q ≪≫ (e Q).symm = Iso.refl _; simp,
      by change (e Q).symm ≪≫ e Q = Iso.refl _; simp⟩
  refine ⟨conn, ⟨?_⟩, ⟨?_⟩, ?_, ?_⟩
  · intro X Y f g h
    exact P.fib.map_injective (congrArg (fun t => t.app P) h)
  · intro X Y t
    let a : (functorToAction P.fib).obj X ⟶ (functorToAction P.fib).obj Y :=
      ⟨t.app P, fun g => t.naturality (show P ⟶ P from g)⟩
    obtain ⟨f, hf⟩ := (functorToAction P.fib).map_surjective a
    refine ⟨f, ?_⟩
    have h : ((ev C).map f).app P = t.app P := congrArg Action.Hom.hom hf
    apply NatTrans.ext
    funext Q
    apply (((ev C).obj X).mapIso (path Q)).cancel_iso_hom_left _ _ |>.mp
    simp only [mapIso_hom]
    rw [((ev C).map f).naturality, t.naturality, h]
  · intro X Q x
    let _ := Q.isFib
    exact continuousSMul_iff_stabilizer_isOpen.mp (continuousSMul_aut_fiber Q.fib X) x
  · intro V hV
    let A : Action FintypeCat (Aut P.fib) :=
      { V := V.obj P
        ρ := {
          toFun := fun g => V.map (show P ⟶ P from g)
          map_one' := V.map_id P
          map_mul' := fun g h => V.map_comp (show P ⟶ P from h) (show P ⟶ P from g) } }
    have lift (B : Action FintypeCat (Aut P.fib))
        (h : ∀ x : B.V, IsOpen {g : Aut P.fib | (B.ρ g).hom x = x}) :
        ∃ X, Nonempty ((functorToAction P.fib).obj X ≅ B) := by
      have : ContinuousSMul (Aut P.fib) B.V :=
        (continuousSMul_iff_stabilizer_isOpen (M := Aut P.fib) (X := B.V)).mpr h
      exact exists_lift_of_continuous B
    obtain ⟨X, ⟨i⟩⟩ := lift A (hV P)
    let U := (ev C).obj X
    let b : U.obj P ≅ V.obj P := (Action.forget _ _).mapIso i
    have comm (g : P ⟶ P) : U.map g ≫ b.hom = b.hom ≫ V.map g := i.hom.comm g
    refine ⟨X, ⟨NatIso.ofComponents (fun Q => (U.mapIso (path Q)).symm ≪≫ b ≪≫
      V.mapIso (path Q)) ?_⟩⟩
    intro Q R f
    have h := comm ((path Q).hom ≫ f ≫ (path R).inv)
    simp only [map_comp, Category.assoc] at h
    change U.map f ≫ U.map (path R).inv ≫ b.hom ≫ V.map (path R).hom =
      (U.map (path Q).inv ≫ b.hom ≫ V.map (path Q).hom) ≫ V.map f
    apply ((U.mapIso (path Q)).cancel_iso_hom_left _ _).mp
    simp only [mapIso_hom]
    simpa using congrArg (fun t => t ≫ V.map (path R).hom) h
