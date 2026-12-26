import Mathlib

/- In what sense an orbifold is a Deligne Mumford stack, at the level of presenting groupoids. A global quotient chart of a finite group acting on a Hausdorff space gives an action groupoid with etale source and target maps, proper diagonal (source, target) with finite fibres, and finite stabilizers. Conversely every topological groupoid with etale source and proper diagonal has finite isotropy groups. Stackification and the algebraic structure sheaf are not formalized. -/
namespace OMA.S_mo_418169

theorem main : (∀ (G X : Type) [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
      [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X],
      IsLocalHomeomorph (fun a : G × X => a.2) ∧
      IsLocalHomeomorph (fun a : G × X => a.1 • a.2) ∧
      IsProperMap (fun a : G × X => (a.2, a.1 • a.2)) ∧
      (∀ z : X × X, {a : G × X | (a.2, a.1 • a.2) = z}.Finite) ∧
      (∀ x : X, Finite (MulAction.stabilizer G x))) ∧
    (∀ (R X : Type) [TopologicalSpace R] [TopologicalSpace X] (s t : R → X),
      IsLocalHomeomorph s → IsProperMap (fun r => (s r, t r)) →
      ∀ x y : X, {r : R | s r = x ∧ t r = y}.Finite) := by
  sorry

end OMA.S_mo_418169
