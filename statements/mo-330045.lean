import Mathlib

/-!
# Localization of a monoidal category at an absolute point

Source: https://mathoverflow.net/questions/330045
Credit: @Kay0k1

The post recalls that the algebra K of compact operators is an absolute point of noncommutative geometry, since A ⊗ K and A
are the same noncommutative space for all A, and that KK is a localization of the category of C*-algebras at K.  It asks for a
monoidal category in which an absolute point plays the role of K, and what the localization at it looks like.
main describes the localization in every monoidal category C.

* A point is an object E with a map e from the unit object to E, as the corner embedding of ℂ in K.
* It is absolute if the two maps E ⟶ E ⊗ E given by e are isomorphisms.
* unitMap e X is the map X ⟶ X ⊗ E given by e, and X is stable if this map is an isomorphism.
* inverted E is the class of maps f such that f ⊗ E is an isomorphism.

The last part says when nothing happens: this is the case of an absolute point which is the unit of the tensor product.
-/

namespace OMA.S_mo_330045

open CategoryTheory MonoidalCategory

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] {E : C}

/-- The point e : 1 ⟶ E is absolute, that is, idempotent. -/
def IsAbsolute (e : 𝟙_ C ⟶ E) : Prop := IsIso (e ▷ E) ∧ IsIso (E ◁ e)

/-- The map X ⟶ X ⊗ E given by the point. -/
def unitMap (e : 𝟙_ C ⟶ E) (X : C) : X ⟶ X ⊗ E := (ρ_ X).inv ≫ X ◁ e

/-- The objects X for which X ⟶ X ⊗ E is an isomorphism. -/
def Stable (e : 𝟙_ C ⟶ E) : ObjectProperty C := fun X => IsIso (unitMap e X)

/-- The maps which become isomorphisms after the tensor product with E. -/
def inverted (E : C) : MorphismProperty C := (MorphismProperty.isomorphisms C).inverseImage (tensorRight E)

theorem main :
    ∀ (C : Type 1) [Category.{0} C] [MonoidalCategory C] (E : C) (e : 𝟙_ C ⟶ E), IsAbsolute e →
      -- X ⊗ E is stable for each X, and e itself is inverted, so that E becomes the unit object
      (∀ X, Stable e (X ⊗ E)) ∧ inverted E e ∧
      -- X ⊗ E is the universal stable object under X
      (∀ X Y, Stable e Y → Function.Bijective fun g : X ⊗ E ⟶ Y => unitMap e X ≫ g) ∧
      -- the tensor product with E, as a functor to stable objects, is the localization of C at the inverted maps
      (∃ L : C ⥤ (Stable e).FullSubcategory, Nonempty (L ⋙ (Stable e).ι ≅ tensorRight E) ∧
        L.IsLocalization (inverted E)) ∧
      -- a functor inverts these maps if and only if it does not distinguish X from X ⊗ E
      (∀ (D : Type 1) [Category.{0} D] (F : C ⥤ D),
        (inverted E).IsInvertedBy F ↔ ∀ X, IsIso (F.map (unitMap e X))) ∧
      -- all objects are stable if and only if the point is the unit object
      ((∀ X, Stable e X) ↔ IsIso e) := by
  sorry

end OMA.S_mo_330045
