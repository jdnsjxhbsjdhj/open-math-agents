import OMAStatements.S_mo_447314
import Mathlib

open CategoryTheory Opposite OMA.S_mo_447314

private theorem hlift_adj.{u₁, v₁, u₂, v₂} {A : Type u₁} {B : Type u₂}
    [Category.{v₁} A] [Category.{v₂} B]
    (L : A ⥤ B) (R : B ⥤ A) (adj : L ⊣ R)
    {K K' : A} (f : K ⟶ K') {U V : B} (p : U ⟶ V) :
    (∀ (u : L.obj K ⟶ U) (v : L.obj K' ⟶ V), u ≫ p = L.map f ≫ v →
      ∃ h : L.obj K' ⟶ U, L.map f ≫ h = u ∧ h ≫ p = v) ↔
    (∀ (u : K ⟶ R.obj U) (v : K' ⟶ R.obj V), u ≫ R.map p = f ≫ v →
      ∃ h : K' ⟶ R.obj U, f ≫ h = u ∧ h ≫ R.map p = v) := by
  constructor
  · intro hL u v huv
    have hsq : (adj.homEquiv K U).symm u ≫ p = L.map f ≫ (adj.homEquiv K' V).symm v := by
      rw [← adj.homEquiv_naturality_right_symm, ← adj.homEquiv_naturality_left_symm, huv]
    rcases hL _ _ hsq with ⟨h, h1, h2⟩
    refine ⟨adj.homEquiv K' U h, ?_, ?_⟩
    · rw [← adj.homEquiv_naturality_left, h1, Equiv.apply_symm_apply]
    · rw [← adj.homEquiv_naturality_right, h2, Equiv.apply_symm_apply]
  · intro hR u v huv
    have hsq : adj.homEquiv K U u ≫ R.map p = f ≫ adj.homEquiv K' V v := by
      rw [← adj.homEquiv_naturality_right, ← adj.homEquiv_naturality_left, huv]
    rcases hR _ _ hsq with ⟨h, h1, h2⟩
    refine ⟨(adj.homEquiv K' U).symm h, ?_, ?_⟩
    · rw [← adj.homEquiv_naturality_left_symm, h1, Equiv.symm_apply_apply]
    · rw [← adj.homEquiv_naturality_right_symm, h2, Equiv.symm_apply_apply]

theorem OMA.solution : type_of% @OMA.S_mo_447314.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V _ M C X F
    have hrec : ∀ (α : EnrRepNat X F) (Y : C.Obj),
        α.app Y = (M.rUnit (C.hom X Y)).inv ≫
          M.tenMap (𝟙 (C.hom X Y)) (C.id X ≫ α.app X) ≫ F.act X Y := fun α Y => by
      have h1 : M.tenMap (𝟙 (C.hom X Y)) (C.id X ≫ α.app X) =
          M.tenMap (𝟙 (C.hom X Y)) (C.id X) ≫ M.tenMap (𝟙 (C.hom X Y)) (α.app X) := by
        rw [← M.tenMap_comp, Category.comp_id]
      rw [h1, Category.assoc, ← α.nat X Y]
      rw [← Category.assoc (M.tenMap (𝟙 (C.hom X Y)) (C.id X)), C.comp_id]
      simp [Category.assoc]
    constructor
    · intro α β h
      cases α with | mk a₁ n₁ =>
      cases β with | mk a₂ n₂ =>
      have happ : a₁ = a₂ := funext fun Y => by
        have e1 := hrec ⟨a₁, n₁⟩ Y
        have e2 := hrec ⟨a₂, n₂⟩ Y
        dsimp only at e1 e2 h
        exact e1.trans ((by rw [h] : _ = _).trans e2.symm)
      subst happ; rfl
    · intro x
      let α : EnrRepNat X F :=
        { app := fun Y => (M.rUnit (C.hom X Y)).inv ≫ M.tenMap (𝟙 (C.hom X Y)) x ≫ F.act X Y
          nat := fun Y Z => by
            calc C.comp X Y Z ≫ (M.rUnit (C.hom X Z)).inv ≫
                    M.tenMap (𝟙 (C.hom X Z)) x ≫ F.act X Z
                = (C.comp X Y Z ≫ (M.rUnit (C.hom X Z)).inv) ≫
                    M.tenMap (𝟙 (C.hom X Z)) x ≫ F.act X Z := (Category.assoc _ _ _).symm
              _ = ((M.rUnit (M.ten (C.hom Y Z) (C.hom X Y))).inv ≫
                    M.tenMap (C.comp X Y Z) (𝟙 M.I)) ≫
                    M.tenMap (𝟙 (C.hom X Z)) x ≫ F.act X Z := by
                    congr 1
                    have hr := M.rUnit_nat (C.comp X Y Z)
                    calc C.comp X Y Z ≫ (M.rUnit (C.hom X Z)).inv
                        = (M.rUnit _).inv ≫ ((M.rUnit _).hom ≫ C.comp X Y Z) ≫ (M.rUnit _).inv := by simp
                      _ = (M.rUnit _).inv ≫ (M.tenMap (C.comp X Y Z) (𝟙 M.I) ≫ (M.rUnit _).hom) ≫ (M.rUnit _).inv := by rw [hr]
                      _ = (M.rUnit _).inv ≫ M.tenMap (C.comp X Y Z) (𝟙 M.I) := by simp [Category.assoc]
              _ = (M.rUnit (M.ten (C.hom Y Z) (C.hom X Y))).inv ≫
                    M.tenMap (𝟙 (M.ten (C.hom Y Z) (C.hom X Y))) x ≫
                    M.tenMap (C.comp X Y Z) (𝟙 (F.obj X)) ≫ F.act X Z := by
                    rw [Category.assoc, ← Category.assoc (M.tenMap (C.comp X Y Z) _), ← M.tenMap_comp,
                      Category.comp_id, Category.id_comp]
                    rw [← Category.assoc (M.tenMap (𝟙 _) x), ← M.tenMap_comp,
                      Category.id_comp, Category.comp_id]
              _ = (M.rUnit (M.ten (C.hom Y Z) (C.hom X Y))).inv ≫
                    M.tenMap (𝟙 (M.ten (C.hom Y Z) (C.hom X Y))) x ≫
                    (M.assoc (C.hom Y Z) (C.hom X Y) (F.obj X)).hom ≫
                    M.tenMap (𝟙 (C.hom Y Z)) (F.act X Y) ≫ F.act Y Z := by
                    rw [F.act_comp X Y Z]
              _ = (M.rUnit (M.ten (C.hom Y Z) (C.hom X Y))).inv ≫
                    (M.assoc (C.hom Y Z) (C.hom X Y) M.I).hom ≫
                    M.tenMap (𝟙 (C.hom Y Z)) (M.tenMap (𝟙 (C.hom X Y)) x) ≫
                    M.tenMap (𝟙 (C.hom Y Z)) (F.act X Y) ≫ F.act Y Z := by
                    rw [← Category.assoc (M.tenMap (𝟙 _) x)]
                    have han := M.assoc_nat (𝟙 (C.hom Y Z)) (𝟙 (C.hom X Y)) x
                    rw [M.tenMap_id] at han
                    rw [han, Category.assoc]
              _ = M.tenMap (𝟙 (C.hom Y Z))
                    ((M.rUnit (C.hom X Y)).inv ≫ M.tenMap (𝟙 (C.hom X Y)) x ≫ F.act X Y) ≫
                    F.act Y Z := by
                    rw [← Category.assoc, ← Category.assoc, M.rUnit_assoc (C.hom Y Z) (C.hom X Y)]
                    rw [Category.assoc, ← Category.assoc (M.tenMap (𝟙 (C.hom Y Z)) _),
                      ← M.tenMap_comp, Category.comp_id]
                    rw [← Category.assoc (M.tenMap (𝟙 (C.hom Y Z)) _),
                      ← M.tenMap_comp, Category.comp_id, Category.assoc] }
      refine ⟨α, ?_⟩
      dsimp only [α]
      rw [← Category.assoc, ← Category.assoc]
      have h1 : C.id X ≫ (M.rUnit (C.hom X X)).inv ≫ M.tenMap (𝟙 (C.hom X X)) x =
          (M.lUnit M.I).inv ≫ M.tenMap (C.id X) x := by
        have hr := M.rUnit_nat (C.id X)
        have hstep : C.id X ≫ (M.rUnit (C.hom X X)).inv =
            (M.rUnit M.I).inv ≫ M.tenMap (C.id X) (𝟙 M.I) := by
          calc C.id X ≫ (M.rUnit (C.hom X X)).inv
              = (M.rUnit M.I).inv ≫ ((M.rUnit M.I).hom ≫ C.id X) ≫ (M.rUnit _).inv := by simp
            _ = (M.rUnit M.I).inv ≫ (M.tenMap (C.id X) (𝟙 M.I) ≫ (M.rUnit _).hom) ≫ (M.rUnit _).inv := by rw [hr]
            _ = (M.rUnit M.I).inv ≫ M.tenMap (C.id X) (𝟙 M.I) := by simp [Category.assoc]
        have heq_inv : (M.rUnit M.I).inv = (M.lUnit M.I).inv := by
          calc (M.rUnit M.I).inv
              = (M.rUnit M.I).inv ≫ (M.lUnit M.I).hom ≫ (M.lUnit M.I).inv := by simp
            _ = (M.rUnit M.I).inv ≫ (M.rUnit M.I).hom ≫ (M.lUnit M.I).inv := by rw [← M.rUnit_I_eq_lUnit_I]
            _ = (M.lUnit M.I).inv := by simp [Category.assoc]
        rw [← Category.assoc, hstep, heq_inv, Category.assoc, ← M.tenMap_comp,
          Category.comp_id, Category.id_comp]
      have h2 : M.tenMap (C.id X) x = M.tenMap (𝟙 M.I) x ≫ M.tenMap (C.id X) (𝟙 (F.obj X)) := by
        rw [← M.tenMap_comp, Category.id_comp, Category.comp_id]
      calc ((C.id X ≫ (M.rUnit (C.hom X X)).inv) ≫ M.tenMap (𝟙 (C.hom X X)) x) ≫ F.act X X
          = (C.id X ≫ (M.rUnit (C.hom X X)).inv ≫ M.tenMap (𝟙 (C.hom X X)) x) ≫ F.act X X := by
            simp only [Category.assoc]
        _ = ((M.lUnit M.I).inv ≫ M.tenMap (C.id X) x) ≫ F.act X X := by rw [h1]
        _ = (M.lUnit M.I).inv ≫ M.tenMap (𝟙 M.I) x ≫ M.tenMap (C.id X) (𝟙 (F.obj X)) ≫ F.act X X := by
            rw [h2]; simp only [Category.assoc]
        _ = (M.lUnit M.I).inv ≫ M.tenMap (𝟙 M.I) x ≫ (M.lUnit (F.obj X)).hom := by
            rw [F.act_id X]
        _ = (M.lUnit M.I).inv ≫ (M.lUnit M.I).hom ≫ x := by
            rw [M.lUnit_nat x]
        _ = x := by simp
  · intro C _ X Y
    constructor
    · intro f g h
      exact yoneda.map_injective h
    · intro α
      exact ⟨yoneda.preimage α, yoneda.map_preimage α⟩
  · intro A B _ _ L R adj CofA AcCofA FibB AcFibB hCof hAcCof
    constructor
    · intro X Y q hq W Z f hf
      exact (hlift_adj L R adj f q).mpr ((hCof f).mp hf (R.map q) ⟨_, _, q, hq, ⟨Iso.refl _⟩⟩)
    · intro X Y q hq W Z f hf
      exact (hlift_adj L R adj f q).mpr ((hAcCof f).mp hf (R.map q) ⟨_, _, q, hq, ⟨Iso.refl _⟩⟩)
  · intro C D _ _ L R adj K K' f U V p
    exact hlift_adj L R adj f p
