import Mathlib

/-!
# Derived tensor by perfect complex preserves exact triangle in singularity category?

Source: https://mathoverflow.net/questions/479363

Let `R` be a commutative Noetherian ring and let `D_sg(R)` be the singularity category of `R`,
i.e., the Verdier localization of `D^b(mod R)` by the thick subcategory of perfect complexes.
The question asks: if `X → Y → Z ⇝` is an exact (distinguished) triangle in `D_sg(R)` and `G` is
a perfect complex, do we have an induced exact triangle
`X ⊗^L_R G → Y ⊗^L_R G → Z ⊗^L_R G ⇝` in `D_sg(R)`?

The answer is **yes**. The reason is purely triangulated: the derived tensor product
`- ⊗^L_R G` is a triangulated (exact) functor on `D^b(mod R)` that preserves perfect complexes.
Any triangulated functor `F : C ⥤ C` on a triangulated category `C` that preserves a triangulated
subcategory `P` sends morphisms in `P.trW` (those whose cone lies in `P`) to `P.trW`, hence
descends along the Verdier localization `P.trW.Q : C ⥤ P.trW.Localization` to a triangulated
functor `F' : P.trW.Localization ⥤ P.trW.Localization` satisfying
`P.trW.Q ⋙ F' ≅ F ⋙ P.trW.Q` compatibly with shifts. In particular, `F'` sends distinguished
triangles in `P.trW.Localization` to distinguished triangles in `P.trW.Localization`.

Formalization notes:
* Mathlib (v4.33.1) does not yet define perfect complexes or the derived tensor product on
  `D^b(mod R)`. This statement formalizes the exact general Verdier-quotient theorem underlying
  the problem using Mathlib's `CategoryTheory.Triangulated.Localization` and
  `ObjectProperty.trW`.
-/

namespace OMA.S_mo_479363

open CategoryTheory Limits Pretriangulated

universe v u

/-- Any triangulated functor `F : C ⥤ C` preserving a triangulated subcategory `P` descends to
a triangulated functor `F'` on the Verdier quotient `P.trW.Localization` (compatibly with the
localization functor and shifts), and therefore preserves distinguished triangles in the Verdier
quotient. -/
theorem main :
    ∀ {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
      [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive]
      [Pretriangulated C] [IsTriangulated C]
      (P : ObjectProperty C) [P.IsTriangulated]
      (F : C ⥤ C) [F.CommShift ℤ] [F.IsTriangulated],
      (∀ X : C, P X → P (F.obj X)) →
      ∃ (F' : P.trW.Localization ⥤ P.trW.Localization)
        (_ : F'.CommShift ℤ)
        (_ : F'.IsTriangulated)
        (e : P.trW.Q ⋙ F' ≅ F ⋙ P.trW.Q),
        NatTrans.CommShift e.hom ℤ ∧
        ∀ T : Triangle P.trW.Localization,
          T ∈ distTriang P.trW.Localization →
            F'.mapTriangle.obj T ∈ distTriang P.trW.Localization := by
  sorry

end OMA.S_mo_479363
