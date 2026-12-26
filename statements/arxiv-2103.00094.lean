import Mathlib

/-!
# Descent of the coequalizer condition at the tensor unit

Kevin Coulembier, Pavel Etingof, Victor Ostrik, and Bregje Pauwels,
*Monoidal Abelian Envelopes with a quotient property*, Lemma 2.3.4.
https://arxiv.org/abs/2103.00094

For a morphism to the tensor unit, membership in the class of exact covers
means that the morphism is nonzero and coequalizes its two unit-adjusted
tensorings, with the universal property of a coequalizer. The lemma descends
this property along an epimorphism.
-/

namespace OMA.S_arxiv_2103_00094

open CategoryTheory MonoidalCategory Limits

universe u v w

def leftLeg {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {U : C} (f : U ⟶ 𝟙_ C) : U ⊗ U ⟶ U :=
  (f ▷ U) ≫ (λ_ U).hom

def rightLeg {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {U : C} (f : U ⟶ 𝟙_ C) : U ⊗ U ⟶ U :=
  (U ◁ f) ≫ (ρ_ U).hom

def ExactCover {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
    {U : C} (f : U ⟶ 𝟙_ C) : Prop :=
  f ≠ 0 ∧ leftLeg f ≫ f = rightLeg f ≫ f ∧
    ∀ {Y : C} (a : U ⟶ Y), leftLeg f ≫ a = rightLeg f ≫ a →
      ∃! b : 𝟙_ C ⟶ Y, f ≫ b = a

theorem main : ∀ (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [EssentiallySmall C] [MonoidalCategory C] [RigidCategory C]
    [Preadditive C] [HasFiniteBiproducts C] [IsIdempotentComplete C]
    [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (_ : Function.Bijective (fun a : k => a • 𝟙 (𝟙_ C)))
    {U V : C} (p : V ⟶ U) [Epi p] (f : U ⟶ 𝟙_ C),
    ExactCover (p ≫ f) → ExactCover f := by
  sorry

end OMA.S_arxiv_2103_00094
