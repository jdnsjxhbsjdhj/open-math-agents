import OMAStatements.S_mo_512336
import Mathlib

open OMA.S_mo_512336
open CategoryTheory Opposite

namespace OMA512336

lemma part1 (C : Type u) [Category.{v} C] (H : C ⥤ AddCommGrpCat.{v})
    (Coh : C → AddCommGrpCat.{v}) (pd : ∀ X : C, Coh X ≅ H.obj X) :
    (∀ X : C, gysin H Coh pd (𝟙 X) = 𝟙 (Coh X)) ∧
    (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
      gysin H Coh pd (f ≫ g) = gysin H Coh pd f ≫ gysin H Coh pd g) :=
  ⟨fun X => by simp [gysin], fun f g => by simp [gysin, Category.assoc]⟩

private lemma conj_cancel {A B C D : AddCommGrpCat.{v}} (p : A ≅ B) (q : C ≅ D) (f : A ⟶ C) :
    p.hom ≫ (p.inv ≫ f ≫ q.hom) ≫ q.inv = f := by
  simp [Category.assoc]

lemma part2 (C : Type u) [Category.{v} C] (H₁ H₂ : C ⥤ AddCommGrpCat.{v})
    (Coh₁ Coh₂ : C → AddCommGrpCat.{v})
    (pd₁ : ∀ X : C, Coh₁ X ≅ H₁.obj X) (pd₂ : ∀ X : C, Coh₂ X ≅ H₂.obj X) :
    ∃ e : (H₁ ⟶ H₂) ≃ (gysinFunctor H₁ Coh₁ pd₁ ⟶ gysinFunctor H₂ Coh₂ pd₂),
      ∀ β X, (e β).app X = (pd₁ X).hom ≫ β.app X ≫ (pd₂ X).inv := by
  let toF : (H₁ ⟶ H₂) → (gysinFunctor H₁ Coh₁ pd₁ ⟶ gysinFunctor H₂ Coh₂ pd₂) :=
    fun β =>
      { app := fun X => (pd₁ X).hom ≫ β.app X ≫ (pd₂ X).inv
        naturality := fun {X Y} f => by
          dsimp only [gysinFunctor, gysin]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
          have hnat := β.naturality f
          rw [← Category.assoc (H₁.map f), hnat, Category.assoc] }
  let invF : (gysinFunctor H₁ Coh₁ pd₁ ⟶ gysinFunctor H₂ Coh₂ pd₂) → (H₁ ⟶ H₂) :=
    fun α =>
      { app := fun X => (pd₁ X).inv ≫ α.app X ≫ (pd₂ X).hom
        naturality := fun {X Y} f => by
          have hnat := α.naturality f
          dsimp only [gysinFunctor, gysin] at hnat
          have h := congrArg (fun t => (pd₁ X).inv ≫ t ≫ (pd₂ Y).hom) hnat
          simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at h ⊢
          exact h }
  refine ⟨{ toFun := toF
            invFun := invF
            left_inv := fun β => by
              apply NatTrans.ext; funext X
              change (pd₁ X).inv ≫ ((pd₁ X).hom ≫ β.app X ≫ (pd₂ X).inv) ≫ (pd₂ X).hom = β.app X
              simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
            right_inv := fun α => by
              apply NatTrans.ext; funext X
              exact conj_cancel (pd₁ X) (pd₂ X) (α.app X) },
    fun _ _ => rfl⟩

lemma part3 (C : Type u) [Category.{v} C] (K : C) (G F : Cᵒᵖ ⥤ Type v)
    (hrep : Nonempty (yoneda.obj K ≅ G)) :
    Nonempty ((G ⟶ F) ≃ F.obj (op K)) := by
  obtain ⟨iso⟩ := hrep
  let e1 : (G ⟶ F) ≃ (yoneda.obj K ⟶ F) :=
    { toFun := fun η => iso.hom ≫ η
      invFun := fun θ => iso.inv ≫ θ
      left_inv := fun η => by simp
      right_inv := fun θ => by simp }
  exact ⟨e1.trans (yonedaEquiv (F := F) (X := K))⟩

lemma part4 (n m dX dY : ℤ) :
    (n + (m - n)) + (dY - dX) = (n + (dY - dX)) + (m - n) ∧
    (dX ≠ dY → ¬ (m = n + (dY - dX) ∧ m = n)) :=
  ⟨by ring, fun hne ⟨h1, h2⟩ => hne (by omega)⟩

end OMA512336

theorem OMA.solution : type_of% @OMA.S_mo_512336.main :=
  ⟨OMA512336.part1, OMA512336.part2, OMA512336.part3, OMA512336.part4⟩
