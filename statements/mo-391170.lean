import Mathlib

/- Topological and Zariski-closure reformulation of the Bombieri-Lang non-density condition. For any topological space X and subset S (standing in for X(L) with the Zariski topology), S is not dense if and only if there exists a proper closed subset Z containing S; closure S is the unique minimal such closed subset; finite unions of proper closed subsets remain proper when X is irreducible; and proper closed bounds pull back along continuous surjections. This formalizes the structural framework around the closed algebraic set X_L discussed in the post, without constructing X_L arithmetically or proving Bombieri-Lang for varieties of general type. -/
namespace OMA.S_mo_391170

theorem main : ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (S : Set X) (f : X → Y) (Z1 Z2 : Set X) (W : Set Y),
    (¬ Dense S ↔ ∃ Z : Set X, IsClosed Z ∧ S ⊆ Z ∧ Z ≠ Set.univ) ∧
    (¬ Dense S → IsClosed (closure S) ∧ S ⊆ closure S ∧ closure S ≠ Set.univ ∧
      ∀ Z : Set X, IsClosed Z → S ⊆ Z → closure S ⊆ Z) ∧
    (IrreducibleSpace X → IsClosed Z1 → IsClosed Z2 → Z1 ≠ Set.univ → Z2 ≠ Set.univ →
      Z1 ∪ Z2 ≠ Set.univ) ∧
    (Continuous f → Function.Surjective f → IsClosed W → W ≠ Set.univ →
      f '' S ⊆ W → IsClosed (f ⁻¹' W) ∧ S ⊆ f ⁻¹' W ∧ f ⁻¹' W ≠ Set.univ) := by
  sorry

end OMA.S_mo_391170
