import Mathlib

/-!
# Functorial cones: impossible in triangulated categories of motives, available for diagrams

Source: https://mathoverflow.net/questions/187353

The question asks what the theory of motives could gain from derivators, whose motivation is the lack of a functorial cone
in a triangulated category. `main` makes this motivation precise. A functorial cone on a pretriangulated category C is a
functor from the arrow category of C to C with natural maps completing every arrow to a distinguished triangle.

`main` states: (1) if C has a functorial cone then every morphism f of C is von Neumann regular, f = f r f for some r;
(2) hence C has none if some object has endomorphism ring ℤ, as the unit object of integral motives does; (3) nor if there is
a nonzero f : X ⟶ Y while all maps Y ⟶ X vanish, which is the shape of a nonsplit extension of Tate motives, also with
rational coefficients; (4) the derived category of abelian groups has none; (5) on the other hand, for every abelian
category A the cone is a functor on arrows of cochain complexes, that is on coherent diagrams, with values in distinguished
triangles of the derived category D(A).
-/

namespace OMA.S_mo_187353

open CategoryTheory Limits Pretriangulated

/-- A functorial cone on a pretriangulated category: a functor on the arrow category with natural maps which complete every
arrow to a distinguished triangle. -/
structure FunctorialCone (C : Type*) [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] where
  /-- the cone of an arrow -/
  cone : Arrow C ⥤ C
  /-- the map from the target of an arrow to its cone -/
  incl : Arrow.rightFunc ⟶ cone
  /-- the connecting map from the cone to the shifted source -/
  conn : cone ⟶ Arrow.leftFunc ⋙ shiftFunctor C (1 : ℤ)
  dist : ∀ f : Arrow C, Triangle.mk f.hom (incl.app f) (conn.app f) ∈ distTriang C

/-- The first arrow of a triangle, as a functor. -/
def firstArrow (C : Type*) [Category C] [HasShift C ℤ] : Triangle C ⥤ Arrow C where
  obj T := Arrow.mk T.mor₁
  map φ := Arrow.homMk φ.hom₁ φ.hom₂ φ.comm₁.symm

theorem main :
    (∀ (C : Type) [Category.{0} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
      [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C],
      (Nonempty (FunctorialCone C) → ∀ (X Y : C) (f : X ⟶ Y), ∃ r : Y ⟶ X, f ≫ r ≫ f = f) ∧
      (∀ U : C, Nonempty (End U ≃+* ℤ) → IsEmpty (FunctorialCone C)) ∧
      (∀ (X Y : C) (f : X ⟶ Y), f ≠ 0 → (∀ g : Y ⟶ X, g = 0) → IsEmpty (FunctorialCone C))) ∧
    (∀ [HasDerivedCategory.{1} (ModuleCat.{0} ℤ)],
      IsEmpty (FunctorialCone (DerivedCategory (ModuleCat.{0} ℤ)))) ∧
    ∀ (A : Type 1) [Category.{0} A] [Abelian A] [HasDerivedCategory.{1} A],
      ∃ G : Arrow (CochainComplex A ℤ) ⥤ Triangle (DerivedCategory A),
        (∀ φ, G.obj φ ∈ distTriang (DerivedCategory A)) ∧
        Nonempty (G ⋙ firstArrow (DerivedCategory A) ≅ (DerivedCategory.Q (C := A)).mapArrow) := by
  sorry

end OMA.S_mo_187353
