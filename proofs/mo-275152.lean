import OMAStatements.S_mo_275152
import Mathlib

open CategoryTheory OMA.S_mo_275152

private theorem actionHom_ext {G : Type*} [Group G] {X Y : ActionType G}
    {f g : ActionHom X Y} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

private def functorToAction {G : Type*} [Group G] (F : SingleObj G ⥤ Type _) : ActionType G where
  carrier := F.obj (SingleObj.star G)
  instAct :=
    { smul := fun g x => F.map (g : SingleObj.star G ⟶ SingleObj.star G) x
      one_smul := fun x => by
        have h := congrArg (fun φ : F.obj (SingleObj.star G) ⟶ F.obj (SingleObj.star G) => φ x)
          (F.map_id (SingleObj.star G))
        exact h
      mul_smul := fun g₁ g₂ x => by
        have h := congrArg (fun φ : F.obj (SingleObj.star G) ⟶ F.obj (SingleObj.star G) => φ x)
          (F.map_comp (X := SingleObj.star G) (Y := SingleObj.star G) (Z := SingleObj.star G)
            (g₂ : SingleObj.star G ⟶ SingleObj.star G) (g₁ : SingleObj.star G ⟶ SingleObj.star G))
        exact h }

private def actionFunctorEquiv (G : Type*) [Group G] :
    ActionType G ≌ (SingleObj G ⥤ Type _) where
  functor :=
    { obj := actionToFunctor
      map := fun φ =>
        { app := fun _ => TypeCat.ofHom φ.toFun
          naturality := fun _ _ g => by
            ext x
            exact φ.map_smul' g x }
      map_id := fun _ => NatTrans.ext (funext fun _ => rfl)
      map_comp := fun _ _ => NatTrans.ext (funext fun _ => rfl) }
  inverse :=
    { obj := functorToAction
      map := fun η =>
        { toFun := η.app (SingleObj.star G)
          map_smul' := fun g x => by
            have h := congrArg (fun φ => φ x)
              (η.naturality (X := SingleObj.star G) (Y := SingleObj.star G)
                (g : SingleObj.star G ⟶ SingleObj.star G))
            exact h }
      map_id := fun _ => actionHom_ext rfl
      map_comp := fun _ _ => actionHom_ext rfl }
  unitIso := NatIso.ofComponents (fun X =>
    { hom := { toFun := id, map_smul' := fun _ _ => rfl }
      inv := { toFun := id, map_smul' := fun _ _ => rfl }
      hom_inv_id := actionHom_ext rfl
      inv_hom_id := actionHom_ext rfl })
    (fun _ => actionHom_ext rfl)
  counitIso := NatIso.ofComponents (fun F =>
    NatIso.ofComponents (fun x => by
      cases x
      exact
        { hom := TypeCat.ofHom id
          inv := TypeCat.ofHom id
          hom_inv_id := rfl
          inv_hom_id := rfl })
      (fun {x y} g => by cases x; cases y; ext a; rfl))
    (fun _ => NatTrans.ext (funext fun x => by cases x; rfl))
  functor_unitIso_comp _ := NatTrans.ext (funext fun x => by cases x; rfl)

theorem OMA.solution : type_of% @OMA.S_mo_275152.main := by
  intro G _
  refine ⟨⟨actionFunctorEquiv G⟩, ?_, ?_⟩
  · intro X T
    refine ⟨?_, ?_⟩
    · exact ⟨{
        toFun := fun f => ⟨fun t => (f t).1, fun g t => (f t).2 g⟩
        invFun := fun f t => ⟨f.1 t, fun g => f.2 g t⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }⟩
    · letI := X.instAct
      exact ⟨{
        toFun := fun f => ⟨fun x => f (Quotient.mk (MulAction.orbitRel G X.carrier) x), fun g x => by
          apply congrArg f
          exact Quotient.sound ⟨g, rfl⟩⟩
        invFun := fun f => Quotient.lift f.1 (by
          rintro a b ⟨g, rfl⟩
          exact f.2 g b)
        left_inv := fun f => by
          funext q
          refine Quotient.inductionOn q fun x => rfl
        right_inv := fun _ => rfl }⟩
  · intro X
    refine ⟨?_, ?_⟩
    · intro x g
      refine ⟨⟨@SMul.smul _ _ X.instAct.toSMul g x, ⟨g, rfl⟩⟩, rfl, ?_⟩
      rintro ⟨y, ⟨g', hg'⟩⟩ hg
      have hgg : g' = g := hg
      subst hgg
      subst hg'
      rfl
    · intro x y f₁ f₂ h
      exact Subtype.ext h
