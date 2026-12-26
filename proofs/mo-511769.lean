import OMAStatements.S_mo_511769
import Mathlib

open OMA.S_mo_511769 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_511769.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B C D _ _ _ _ fL fR adjF gL gR adjG u v α β
    constructor
    · rintro rfl X
      dsimp only [bcMate]
      have hc := adjF.counit.naturality (α.app (gR.obj X) ≫ u.map (adjG.counit.app X))
      dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hc
      have ht := adjF.left_triangle_components (v.obj (gR.obj X))
      rw [fL.map_comp, Category.assoc, hc, ← Category.assoc,
        show fL.map (adjF.unit.app (v.obj (gR.obj X))) ≫
          adjF.counit.app (fL.obj (v.obj (gR.obj X))) = 𝟙 _ from ht]
      dsimp only [Functor.id_obj]
      exact Category.id_comp _
    · intro h
      apply NatTrans.ext; funext X
      have hX := h X
      dsimp only [bcMate]
      have h1 := congrArg (fun φ => adjF.unit.app (v.obj (gR.obj X)) ≫ fR.map φ) hX
      have hu := adjF.unit.naturality (β.app X)
      dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hu
      rw [fR.map_comp, ← Category.assoc, ← hu, Category.assoc,
        adjF.right_triangle_components, Category.comp_id] at h1
      exact h1
  · intro A C _ _ fL fR adjF X
    dsimp only [bcMate, NatTrans.id_app, Functor.id_obj, Functor.id_map, Functor.comp_obj,
      Category.id_comp]
    rw [Category.id_comp]
    exact adjF.right_triangle_components X
  · intro A B C D _ _ _ _ fL fR adjF gL gR adjG u v α X
    exact (adjF.homEquiv_unit _ _ _).symm
  · intro A B C _ _ _ fL fR adjF u v
    constructor
    · intro α1 α2 h12
      apply NatTrans.ext; funext X
      have hX := congrArg (fun β => fL.map (β.app X) ≫ adjF.counit.app (u.obj X)) h12
      have htri : ∀ α : v ⋙ fL ⟶ 𝟭 B ⋙ u,
          fL.map ((bcMate adjF (Adjunction.id (C := B)) (u := u) (v := v) α).app X) ≫
            adjF.counit.app (u.obj X) = α.app X := by
        intro α
        dsimp only [bcMate]
        have hid : Adjunction.id.counit.app X = 𝟙 X := rfl
        rw [hid]
        dsimp only [Functor.id_obj]
        rw [u.map_id, show α.app X ≫ 𝟙 (u.obj X) = α.app X from Category.comp_id (α.app X)]
        have hc := adjF.counit.naturality (α.app X)
        dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hc
        have ht := adjF.left_triangle_components (v.obj X)
        rw [fL.map_comp, Category.assoc, hc, ← Category.assoc,
          show fL.map (adjF.unit.app (v.obj X)) ≫
            adjF.counit.app (fL.obj (v.obj X)) = 𝟙 _ from ht]
        exact Category.id_comp _
      rw [htri α1, htri α2] at hX
      exact hX
    · intro β
      let α : v ⋙ fL ⟶ 𝟭 B ⋙ u :=
        { app := fun X => fL.map (β.app X) ≫ adjF.counit.app (u.obj X)
          naturality := fun X Y k => by
            dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map]
            have hb := β.naturality k
            dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hb
            have hc := adjF.counit.naturality (u.map k)
            dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hc
            rw [← Category.assoc, ← fL.map_comp, hb, fL.map_comp, Category.assoc, hc,
              Category.assoc] }
      refine ⟨α, ?_⟩
      apply NatTrans.ext; funext X
      dsimp only [bcMate, α]
      have hid : Adjunction.id.counit.app X = 𝟙 X := rfl
      rw [hid]
      dsimp only [Functor.id_obj]
      rw [u.map_id, show (fL.map (β.app X) ≫ adjF.counit.app (u.obj X)) ≫ 𝟙 (u.obj X) =
        fL.map (β.app X) ≫ adjF.counit.app (u.obj X) from Category.comp_id _]
      have hu := adjF.unit.naturality (β.app X)
      dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hu
      rw [fR.map_comp, ← Category.assoc, ← hu, Category.assoc,
        adjF.right_triangle_components, Category.comp_id]
