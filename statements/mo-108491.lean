import Mathlib

/- MathOverflow 108491. In the proof of Proposition 3.4.2 of Beilinson, Ginzburg and Soergel one has a
distinguished triangle i_* a_{p+1}^! K -> a_p^! K -> u_* j_p^! K and concludes from the vanishing of the two
outer components of a morphism that the middle component a_p^! f vanishes. Part one: in every pretriangulated
category with a nonzero object this implication is false as stated. Part two: if the first term of the source
triangle has no maps to the shifted third term of the target triangle (automatic in a recollement), the middle
map always factors as T.mor2 then h then T'.mor1 through the third term of the source and the first term of
the target, so it vanishes as soon as that Hom group vanishes. Part three: the orthogonality used in part two,
Hom(i_* X, u_* Y) = 0, holds whenever u^* is left adjoint to u_* and u^* kills the image of i_*. -/
namespace OMA.S_mo_108491

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v

theorem main :
    (∀ (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
      [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (X : C), ¬ IsZero X →
      ∃ (T T' : Triangle C), T ∈ distinguishedTriangles (C := C) ∧ T' ∈ distinguishedTriangles (C := C) ∧
        T.obj₂ = X ∧ T'.obj₂ = X ∧ ∃ φ : T ⟶ T', φ.hom₁ = 0 ∧ φ.hom₃ = 0 ∧ φ.hom₂ ≠ 0) ∧
    (∀ (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
      [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (T T' : Triangle C),
      T ∈ distinguishedTriangles (C := C) → T' ∈ distinguishedTriangles (C := C) →
      (∀ m : T.obj₁ ⟶ (shiftFunctor C (-1 : ℤ)).obj T'.obj₃, m = 0) →
      ∀ f : T.obj₂ ⟶ T'.obj₂, T.mor₁ ≫ f = 0 → f ≫ T'.mor₂ = 0 →
        (∃ h : T.obj₃ ⟶ T'.obj₁, f = T.mor₂ ≫ h ≫ T'.mor₁) ∧
        ((∀ h : T.obj₃ ⟶ T'.obj₁, h = 0) → f = 0)) ∧
    (∀ (C D E : Type u) [Category.{v} C] [Category.{v} D] [Category.{v} E]
      [Preadditive C] [Preadditive D] (L : C ⥤ D) (R : D ⥤ C) [R.Additive] (adj : L ⊣ R)
      (I : E ⥤ C), (∀ X : E, IsZero (L.obj (I.obj X))) →
      ∀ (X : E) (Y : D) (g : I.obj X ⟶ R.obj Y), g = 0) := by
  sorry

end OMA.S_mo_108491
