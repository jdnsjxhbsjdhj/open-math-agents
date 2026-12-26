import Mathlib

/- Discrete G-set model for the splitting property of covers. Every equivariant surjection onto X splits equivariantly exactly when X is free. The argument chooses orbit representatives. It does not construct a smooth scheme or address higher homotopy. -/
namespace OMA.S_mo_372250


theorem main : ∀ (G X : Type) [Group G] [MulAction G X],
    (∀ g : G, ∀ x : X, g • x = x → g = 1) ↔
    (∀ (Y : Type) [MulAction G Y] (p : Y → X), Function.Surjective p →
      (∀ (g : G) y, p (g • y) = g • p y) →
      ∃ s : X → Y, Function.RightInverse s p ∧ ∀ (g : G) x, s (g • x) = g • s x) := by
  sorry

end OMA.S_mo_372250
