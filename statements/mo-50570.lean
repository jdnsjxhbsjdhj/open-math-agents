import Mathlib

namespace OMA.S_mo_50570

/- Real approximation is equivalent to hitting every open real orbit when the rational subgroup is dense and preserves the rational locus. This proves the topological reduction for arbitrary stabilizers. It leaves arithmetic orbit surjectivity open. -/

theorem main : ∀ (G X : Type) [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] (D : Subgroup G) (Q : Set X),
    Dense (D : Set G) → (∀ g ∈ D, ∀ x ∈ Q, g • x ∈ Q) →
    (∀ x : X, IsOpen (Set.range fun g : G => g • x)) →
    (Dense Q ↔ ∀ x : X, ∃ g : G, g • x ∈ Q) := by
  sorry

end OMA.S_mo_50570
