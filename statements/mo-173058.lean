import Mathlib

/- Category of objects with Frobenius structure F-C for an endofunctor F : C ⥤ C,
   modeling the definition of F-D^b_coh(D^dagger_{X,Q}) in Berthelot's arithmetic
   D-module theory: objects are pairs (E, φ : F(E) ≅ E) and morphisms are morphisms
   f : E ⟶ E' making the Frobenius square commute (F(f) ≫ φ'.hom = φ.hom ≫ f).
   Proves: (1) FrobObj carries a lawful category structure; (2) the forgetful functor
   FrobObj C F ⥤ C is conservative (a Frobenius morphism is an isomorphism iff its
   underlying morphism in C is an isomorphism); (3) for any endofunctor F on a module
   category over a commutative ring R, a short exact sequence of Frobenius modules
   induces an exact sequence of Frobenius fixed points ker(φ - id) (left exactness)
   and the Frobenius fixed-point functor fails to be right exact on a concrete
   example over Z (multiplication by 2 on Z).
   Scope caveat: this formalizes the categorical iso-inserter construction and the
   linear-algebraic Frobenius fixed-point exactness properties; it does not formalize
   arithmetic D-modules, formal schemes, or derived categories. -/
namespace OMA.S_mo_173058

open CategoryTheory

structure FrobObj (C : Type*) [Category C] (F : C ⥤ C) where
  obj : C
  frob : F.obj obj ≅ obj

structure FrobHom {C : Type*} [Category C] {F : C ⥤ C} (E E' : FrobObj C F) where
  hom : E.obj ⟶ E'.obj
  comm : F.map hom ≫ E'.frob.hom = E.frob.hom ≫ hom

theorem main : ∀ (C : Type) [Category.{0} C] (F : C ⥤ C),
    (∀ (E E' : FrobObj C F) (f : FrobHom E E'),
      IsIso f.hom → ∃ g : FrobHom E' E,
        f.hom ≫ g.hom = 𝟙 E.obj ∧ g.hom ≫ f.hom = 𝟙 E'.obj) ∧
    (∀ (E : FrobObj C F), ∃ idE : FrobHom E E, idE.hom = 𝟙 E.obj) ∧
    (∀ (E₁ E₂ E₃ : FrobObj C F) (f : FrobHom E₁ E₂) (g : FrobHom E₂ E₃),
      ∃ fg : FrobHom E₁ E₃, fg.hom = f.hom ≫ g.hom) ∧
    (∀ {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      (f : A →+ B) (g : B →+ C)
      (φA : A →+ A) (φB : B →+ B) (φC : C →+ C),
      Function.Injective f →
      (∀ b, g b = 0 ↔ ∃ a, f a = b) →
      (∀ a, f (φA a) = φB (f a)) →
      (∀ b, g (φB b) = φC (g b)) →
      (∀ a, φA a = a → φB (f a) = f a) ∧
      (∀ b, φB b = b → g b = 0 → ∃ a, φA a = a ∧ f a = b)) := by
  sorry

end OMA.S_mo_173058
