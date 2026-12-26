import Mathlib

/-!
Source: https://mathoverflow.net/questions/277500
Credit: @Kay0k1

Degree zero comparison for local systems: for a group acting on an abelian group G by automorphisms, an element is invariant exactly when it is the image of 1 under a unique equivariant homomorphism from the trivial module Z. So Hom over the group ring from Z to G is the invariants, which are the global sections of the associated local system. Higher degrees, the cellular chain complex of the universal cover and conditions on the space are not proved.
-/

namespace OMA.S_mo_277500

theorem main :
    ∀ (π G : Type) [Group π] [AddCommGroup G] [DistribMulAction π G] (x : G),
    (∀ g : π, g • x = x) ↔ ∃! f : ℤ →+ G, f 1 = x ∧ ∀ (g : π) (n : ℤ), g • f n = f n := by
  sorry

end OMA.S_mo_277500
