import Mathlib

/- Monodromy model for marked geometric structures. Between transitive G-sets a pointed equivariant forgetful map exists uniquely exactly for stabilizer inclusion. This applies to finite fibers but does not characterize which decorations are intrinsic to a surface. -/
namespace OMA.S_mo_94425

theorem main : ∀ (G X Y : Type) [Group G] [MulAction G X] [MulAction G Y]
    (x : X) (y : Y), (∀ z : X, ∃ g : G, g • x = z) →
    ((∀ g : G, g • x = x → g • y = y) ↔
      ∃! f : X → Y, f x = y ∧ ∀ (g : G) (z : X), f (g • z) = g • f z) := by
  sorry

end OMA.S_mo_94425
