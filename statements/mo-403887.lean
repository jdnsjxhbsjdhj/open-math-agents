import Mathlib

/-!
# Coherence for bicategories

Source: https://mathoverflow.net/questions/403887

The post asks for a written account of the coherence theorem for bicategories, phrased with surface
diagrams, and of the tricategorical coherence theorem phrased with volume diagrams. This statement
records the algebraic coherence theorem for bicategories that surface diagrams encode. First part:
in the free bicategory on any graph, any two parallel 2-cells are equal. Second part: consequently,
for every bicategory C and every interpretation F of the graph in C, any two parallel formal
2-cells built from associators, unitors, whiskering and composition have the same image in C.
The diagrammatic calculus itself and the tricategorical case are not formalized.
-/

namespace OMA.S_mo_403887

open CategoryTheory

theorem main :
    (∀ (V : Type) [Quiver.{1} V] (a b : FreeBicategory V) (f g : a ⟶ b) (η θ : f ⟶ g), η = θ) ∧
    (∀ (V : Type) [Quiver.{1} V] (C : Type) [Bicategory.{0, 0} C] (F : Prefunctor V C)
      (a b : FreeBicategory V) (f g : a ⟶ b) (η θ : f ⟶ g),
      (FreeBicategory.lift F).map₂ η = (FreeBicategory.lift F).map₂ θ) := by
  sorry

end OMA.S_mo_403887
