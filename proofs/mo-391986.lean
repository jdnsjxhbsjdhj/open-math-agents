import OMAStatements.S_mo_391986
import Mathlib

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace OMA_Helpers

universe v₁ v₂ u₁ u₂

lemma isIso_of_pairing {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    {A A' B B' : D} (cA : 𝟙_ D ⟶ A ⊗ A') (eA : A' ⊗ A ⟶ 𝟙_ D)
    (cB : 𝟙_ D ⟶ B ⊗ B') (eB : B' ⊗ B ⟶ 𝟙_ D)
    (hA : cA ▷ A ≫ (α_ _ _ _).hom ≫ A ◁ eA = (λ_ A).hom ≫ (ρ_ A).inv)
    (hB : cB ▷ B ≫ (α_ _ _ _).hom ≫ B ◁ eB = (λ_ B).hom ≫ (ρ_ B).inv)
    (f : A ⟶ B) (g : A' ⟶ B') (hc : cA ≫ (f ⊗ₘ g) = cB) (he : (g ⊗ₘ f) ≫ eB = eA) :
    IsIso f := by
  refine ⟨(λ_ B).inv ≫ cA ▷ B ≫ (α_ _ _ _).hom ≫ A ◁ (g ▷ B) ≫ A ◁ eB ≫ (ρ_ A).hom, ?_, ?_⟩
  · have h1 : f ≫ (λ_ B).inv ≫ cA ▷ B ≫ (α_ _ _ _).hom ≫ A ◁ (g ▷ B) ≫ A ◁ eB ≫ (ρ_ A).hom
        = (λ_ A).inv ≫ (cA ▷ A ≫ (α_ _ _ _).hom ≫ A ◁ ((g ⊗ₘ f) ≫ eB)) ≫ (ρ_ A).hom := by
      rw [MonoidalCategory.leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
      simp [tensorHom_def']
    rw [h1, he, hA]
    simp
  · have h2 : ((λ_ B).inv ≫ cA ▷ B ≫ (α_ _ _ _).hom ≫ A ◁ (g ▷ B) ≫ A ◁ eB ≫ (ρ_ A).hom) ≫ f
        = (λ_ B).inv ≫ ((cA ≫ (f ⊗ₘ g)) ▷ B ≫ (α_ _ _ _).hom ≫ B ◁ eB) ≫ (ρ_ B).hom := by
      simp only [Category.assoc, ← MonoidalCategory.rightUnitor_naturality]
      rw [whisker_exchange_assoc]
      simp [tensorHom_def']
    rw [h2, hc, hB]
    simp

lemma map_zigzag {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    (X Y : C) [ExactPairing X Y] :
    (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ▷ F.obj X ≫ (α_ _ _ _).hom ≫
      F.obj X ◁ (μ F Y X ≫ F.map (ε_ X Y) ≫ η F) = (λ_ (F.obj X)).hom ≫ (ρ_ (F.obj X)).inv := by
  have h := congrArg F.map (ExactPairing.evaluation_coevaluation X Y)
  have h' := congrArg (fun k => ε F ▷ F.obj X ≫ μ F _ _ ≫ k ≫ δ F _ _ ≫ F.obj X ◁ η F) h
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_rightUnitor_inv, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerRight_ε_η_assoc,
    Functor.Monoidal.whiskerLeft_ε_η, Category.comp_id] at h'
  simpa only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc] using h'

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_391986.main := by
  intro C D _ _ _ _ _ F G _ _ τ _
  have key : ∀ X : C, IsIso (τ.app X) := by
    intro X
    refine OMA_Helpers.isIso_of_pairing _ _ _ _ (OMA_Helpers.map_zigzag F X (HasRightDual.rightDual X))
      (OMA_Helpers.map_zigzag G X (HasRightDual.rightDual X)) (τ.app X) (τ.app _) ?_ ?_
    · rw [← cancel_mono (μ G _ _)]
      simp only [Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]
      rw [← NatTrans.IsMonoidal.tensor, Functor.Monoidal.δ_μ_assoc, τ.naturality,
        NatTrans.IsMonoidal.unit_assoc]
    · rw [← NatTrans.IsMonoidal.tensor_assoc, ← τ.naturality_assoc]
      congr 2
      rw [← cancel_mono (ε G)]
      simp only [Category.assoc, Functor.Monoidal.η_ε, Category.comp_id]
      rw [← NatTrans.IsMonoidal.unit (τ := τ), Functor.Monoidal.η_ε_assoc]
  haveI : IsIso τ := NatIso.isIso_of_isIso_app τ
  haveI : NatTrans.IsMonoidal (asIso τ).hom := by rw [asIso_hom]; infer_instance
  exact ⟨(asIso τ).inv, (asIso τ).hom_inv_id, (asIso τ).inv_hom_id, inferInstance⟩
