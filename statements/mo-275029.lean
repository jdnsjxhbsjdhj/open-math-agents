import Mathlib

/-!
# Fully Faithful Additive Realization Functors: Conservativity and Zero Reflection

Source: https://mathoverflow.net/questions/275029 (question body on whether the
Hodge realization functor `R_σ : TM_k → TH_ℚ` of mixed Tate motives is exact
and fully faithful).

For any preadditive categories `C, D` and additive, full, faithful functor
`F : C ⥤ D` (`[F.Additive] [F.Full] [F.Faithful]`):
1. `F` reflects and preserves zero morphisms: `F.map f = 0 ↔ f = 0`.
2. `F` is conservative (reflects and preserves isomorphisms):
   `CategoryTheory.IsIso (F.map f) ↔ CategoryTheory.IsIso f`.
3. `F.map` induces a bijection on every Hom-set `Quiver.Hom X Y ≃ Quiver.Hom (F.obj X) (F.obj Y)`.

What is not formalized: proving that Levine's Hodge realization functor
`R_σ : TM_k → TH_ℚ` is exact and fully faithful.

Credit: @yhay81
-/

namespace OMA.S_mo_275029

theorem main : ∀ (C D : Type) [CategoryTheory.Category.{0} C] [CategoryTheory.Category.{0} D] [CategoryTheory.Preadditive C] [CategoryTheory.Preadditive D] (F : CategoryTheory.Functor C D) [F.Additive] [CategoryTheory.Functor.Full F] [CategoryTheory.Functor.Faithful F] (X Y : C), (∀ f : Quiver.Hom X Y, F.map f = 0 ↔ f = 0) ∧ (∀ f : Quiver.Hom X Y, CategoryTheory.IsIso (F.map f) ↔ CategoryTheory.IsIso f) ∧ Function.Bijective (F.map : Quiver.Hom X Y → Quiver.Hom (F.obj X) (F.obj Y)) := by sorry

end OMA.S_mo_275029
