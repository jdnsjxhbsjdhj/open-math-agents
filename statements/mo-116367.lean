import Mathlib

/-!
# Grothendieck topologies on a weak groupoid, such as the Morita groupoid

Source: https://mathoverflow.net/questions/116367

The post views a Morita category (objects C*-algebras, morphisms bimodules) as a weak groupoid, expects that a topology on
the space of objects gives a Grothendieck topology on this category, and wants to compare sheaves on this site with
spectral triples. `main` determines all Grothendieck topologies on a groupoid C, and so decides what this can give when
the morphisms are the invertible ones (Morita equivalences up to isomorphism). (1) A covering sieve of X is the maximal one
or the empty one. (2) The topologies correspond exactly to the classes Z of objects closed under isomorphism: Z consists
of the objects covered by the empty sieve. (3) A presheaf is a sheaf iff it has exactly one section on every object of Z.
(4) So if no object is covered by the empty sieve, every sieve that covers is maximal and every presheaf is a sheaf.
Hence such a site only remembers a set of Morita classes, and no topology on the space of objects.
The groupoid is arbitrary (objects and morphisms in `Type 1`, which includes algebras with underlying set in `Type`).
-/

namespace OMA.S_mo_116367

open CategoryTheory

theorem main : ∀ (C : Type 1) [Groupoid.{1} C],
    (∀ (J : GrothendieckTopology C) (X : C) (S : Sieve X), S ∈ J X ↔ S = ⊤ ∨ (S = ⊥ ∧ ⊥ ∈ J X)) ∧
    ((∀ (J : GrothendieckTopology C) (X Y : C), Nonempty (X ⟶ Y) → ⊥ ∈ J X → ⊥ ∈ J Y) ∧
      ∀ Z : Set C, (∀ X Y : C, Nonempty (X ⟶ Y) → X ∈ Z → Y ∈ Z) →
        ∃! J : GrothendieckTopology C, ∀ X : C, ⊥ ∈ J X ↔ X ∈ Z) ∧
    (∀ (J : GrothendieckTopology C) (P : Cᵒᵖ ⥤ Type 1),
      Presieve.IsSheaf J P ↔ ∀ X : C, ⊥ ∈ J X → ∃! _s : P.obj (Opposite.op X), True) ∧
    (∀ J : GrothendieckTopology C, (∀ X : C, ⊥ ∉ J X) →
      (∀ (X : C) (S : Sieve X), S ∈ J X → S = ⊤) ∧ ∀ P : Cᵒᵖ ⥤ Type 1, Presieve.IsSheaf J P) := by
  sorry

end OMA.S_mo_116367
