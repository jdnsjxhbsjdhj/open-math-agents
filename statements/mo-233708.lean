import Mathlib

/- Coherence of comparison isomorphisms for functors defined by a universal property, the mechanism behind 2-functoriality of pushforward functors defined up to choices. If G, G' and G'' are right adjoints of the same functor F, there is a comparison isomorphism from G to G' compatible with the units, a unit-compatible transformation is unique, and unit-compatible comparisons automatically satisfy the cocycle identity. The equivariant derived category and its resolutions are not formalized. -/
namespace OMA.S_mo_233708

open CategoryTheory

universe v₁ v₂ u₁ u₂

theorem main : ∀ (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]
    (F : C ⥤ D) (G G' G'' : D ⥤ C) (adj : F ⊣ G) (adj' : F ⊣ G') (adj'' : F ⊣ G''),
    (∃ α : G ≅ G', ∀ X : C, adj.unit.app X ≫ α.hom.app (F.obj X) = adj'.unit.app X) ∧
    (∀ α α' : G ⟶ G',
      (∀ X : C, adj.unit.app X ≫ α.app (F.obj X) = adj'.unit.app X) →
      (∀ X : C, adj.unit.app X ≫ α'.app (F.obj X) = adj'.unit.app X) → α = α') ∧
    (∀ (α : G ⟶ G') (β : G' ⟶ G'') (γ : G ⟶ G''),
      (∀ X : C, adj.unit.app X ≫ α.app (F.obj X) = adj'.unit.app X) →
      (∀ X : C, adj'.unit.app X ≫ β.app (F.obj X) = adj''.unit.app X) →
      (∀ X : C, adj.unit.app X ≫ γ.app (F.obj X) = adj''.unit.app X) → α ≫ β = γ) := by
  sorry

end OMA.S_mo_233708
