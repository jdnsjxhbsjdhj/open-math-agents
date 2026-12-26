import Mathlib

/- Discrete monodromy model for a parametrized object over a connected groupoid. Evaluation at a base point identifies parallel sections for a transitive group action with stabilizer fixed values. Transport is strict and set valued. Stabilization is outside the result. -/
namespace OMA.S_mo_461945

theorem main : ∀ (G X A : Type) [Group G] [MulAction G X] [MulAction G A]
    (x : X), (∀ y : X, ∃ g : G, g • x = y) →
    ∀ a : A, (∀ g : G, g • x = x → g • a = a) ↔
      ∃! s : X → A, s x = a ∧ ∀ (g : G) (y : X), s (g • y) = g • s y := by
  sorry

end OMA.S_mo_461945
