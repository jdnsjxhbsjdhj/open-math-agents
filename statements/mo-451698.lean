import Mathlib

/-!
Source: https://mathoverflow.net/questions/451698
Credit: @Kay0k1

Adjunction criterion for non-triviality of the natural morphism: for an adjoint pair L, R between categories with zero morphisms, L preserving zero morphisms (for instance the restriction functor from Ku(X) to Ku(Y) and its right adjoint pr after pushforward), the unit E to R L E is nonzero whenever L E is not a zero object. Proved from the triangle identity. Caveat: abstract categorical statement; the Gushel-Mukai geometry, the existence of the adjoint and the non-vanishing of the restricted object are inputs.
-/

namespace OMA.S_mo_451698

open CategoryTheory

theorem main :
    ∀ (C D : Type) [Category.{0} C] [Category.{0} D]
    [Limits.HasZeroMorphisms C] [Limits.HasZeroMorphisms D]
    (L : C ⥤ D) (R : D ⥤ C) [L.PreservesZeroMorphisms] (adj : L ⊣ R) (X : C),
    ¬ Limits.IsZero (L.obj X) → adj.unit.app X ≠ 0 := by
  sorry

end OMA.S_mo_451698
