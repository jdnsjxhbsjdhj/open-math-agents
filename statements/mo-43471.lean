import Mathlib

/-!
# Generalized GAGA Core: Fully Faithful Functors Reflect Isomorphisms, Monos, and Epis

Source: https://mathoverflow.net/questions/43471 (question body asking when a
functor `F` from varieties to locally ringed spaces induces an isomorphism
between categories of coherent sheaves on projective varieties).

In the setting of `CategoryTheory`, if `F : C ⥤ D` is a fully faithful functor
(`F.Full`, `F.Faithful` — in particular, any equivalence of categories of
coherent sheaves `Coh(V) ≃ Coh(F(V))`):
1. `F` reflects isomorphisms: for every `f : X ⟶ Y` in `C`,
   `CategoryTheory.IsIso (F.map f) → CategoryTheory.IsIso f`.
2. `F` reflects monomorphisms: `Mono (F.map f) → Mono f`.
3. `F` reflects epimorphisms: `Epi (F.map f) → Epi f`.

What is not formalized: characterizing which analytification functors satisfy
Serre's GAGA theorem for coherent sheaves on projective varieties.

Credit: @yhay81
-/

namespace OMA.S_mo_43471

theorem main : ∀ (C D : Type) [CategoryTheory.Category.{0} C] [CategoryTheory.Category.{0} D] (F : CategoryTheory.Functor C D) [CategoryTheory.Functor.Full F] [CategoryTheory.Functor.Faithful F] (X Y : C) (f : Quiver.Hom X Y), (CategoryTheory.IsIso (F.map f) → CategoryTheory.IsIso f) ∧ (CategoryTheory.Mono (F.map f) → CategoryTheory.Mono f) ∧ (CategoryTheory.Epi (F.map f) → CategoryTheory.Epi f) := by sorry

end OMA.S_mo_43471
