import Mathlib

/-!
# Transporting a functor formalism along pointwise equivalences

Source: https://mathoverflow.net/questions/487957

The post starts from a lax symmetric monoidal functor F on correspondences with values in categories, and from equivalences D_X : F(X) -> G(X)
given only object by object (Serre duality). It asks how the assignment f ↦ D_Y ∘ F(f) ∘ D_X^{-1} is made into a functor with all its
coherences and a lax symmetric monoidal structure. The answer is transport of structure: no compatibility between the D_X and F is needed.

1. Coherences. For every bicategory B, every pseudofunctor F from B to Cat and every family of equivalences D_X, the assignment above on objects,
1-morphisms and 2-morphisms underlies a pseudofunctor G, and the D_X are the components of a pseudonatural transformation from F to G.

2. Symmetric monoidal structure. For a lax symmetric monoidal functor F between ordinary symmetric monoidal categories and a family of isomorphisms
e_X : F(X) -> G(X), the transported functor has exactly one lax symmetric monoidal structure for which e is a monoidal transformation.
With values in the category of categories and isomorphism classes of functors, the D_X are such a family.
-/

open CategoryTheory Bicategory MonoidalCategory

namespace OMA.S_mo_487957

universe w v u v₁ u₁ v₂ u₂ v₃ u₃

/-- The assignment X ↦ G₀ X, f ↦ (D_X^{-1} then F f then D_Y), with the corresponding action on 2-morphisms. -/
def transported {B : Type u₁} [Bicategory.{w, v₁} B] (F : B ⥤ᵖ Cat.{v, u}) (G₀ : B → Cat.{v, u}) (D : ∀ X, CategoryTheory.Equivalence (F.obj X) (G₀ X)) :
    PrelaxFunctor B Cat.{v, u} where
  obj := G₀
  map {X Y} f := ((D X).inverse ⋙ (F.map f).toFunctor ⋙ (D Y).functor).toCatHom
  map₂ {X Y _ _} α := (Functor.whiskerLeft (D X).inverse (Functor.whiskerRight (F.map₂ α).toNatTrans (D Y).functor)).toCatHom₂

theorem main :
    (∀ {B : Type u₁} [Bicategory.{w, v₁} B] (F : B ⥤ᵖ Cat.{v, u}) (G₀ : B → Cat.{v, u}) (D : ∀ X, CategoryTheory.Equivalence (F.obj X) (G₀ X)),
      ∃ G : B ⥤ᵖ Cat.{v, u}, G.toPrelaxFunctor = transported F G₀ D ∧
        ∃ η : F.StrongTrans G, ∀ X, η.app X ≍ (D X).functor.toCatHom) ∧
    (∀ {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C] [SymmetricCategory C]
      {A : Type u₃} [Category.{v₃} A] [MonoidalCategory A] [SymmetricCategory A]
      (F : C ⥤ A) [F.LaxBraided] (G₀ : C → A) (e : ∀ X, F.obj X ≅ G₀ X),
      ∃! l : (F.copyObj G₀ e).LaxBraided, letI := l; NatTrans.IsMonoidal (F.isoCopyObj G₀ e).hom) := by
  sorry

end OMA.S_mo_487957
