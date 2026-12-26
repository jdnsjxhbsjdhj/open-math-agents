import Mathlib

namespace OMA.S_mo_361463

/- Topological step in equivariant blowups. Continuous lifts equivariant over the base and agreeing with an action on a dense open part satisfy the group laws everywhere by Hausdorffness. The strict transform defined by closure off an invariant center is stable for any invariant subset, including reducible ones. Existence of lifts and functorial smooth centers is external. -/
theorem main :
    ∀ (G X Y : Type) [Group G] [MulAction G X] [TopologicalSpace Y] [T2Space Y]
      (π : Y → X) (L : G → Y → Y) (C Z : Set X),
      (∀ g, Continuous (L g)) → (∀ g y, π (L g y) = g • π y) →
      (∀ (g : G) x, g • x ∈ C ↔ x ∈ C) → (∀ (g : G) x, x ∈ Z → g • x ∈ Z) →
      Dense {y | π y ∉ C} →
      (∀ y z, π y ∉ C → π y = π z → y = z) →
      (∀ y, L 1 y = y) ∧ (∀ g h y, L g (L h y) = L (g*h) y) ∧
      ∀ g, Set.MapsTo (L g) (closure (π ⁻¹' (Z \ C))) (closure (π ⁻¹' (Z \ C))) := by
  sorry

end OMA.S_mo_361463
