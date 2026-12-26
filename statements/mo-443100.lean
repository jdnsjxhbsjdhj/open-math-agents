import Mathlib

/- Finite-level Kummer realization of a point. For an invariant point with a division lift, its displacement is a torsion cocycle. It is a torsion coboundary exactly when the point has an invariant division lift. This does not construct mixed motives. -/
namespace OMA.S_mo_443100

theorem main : ∀ (G A : Type) [Group G] [AddCommGroup A] [DistribMulAction G A]
    (n : ℕ) (x y : A), n • y = x → (∀ g : G, g • x = x) →
    (∀ g : G, n • (g • y - y) = 0) ∧
    (∀ g h : G, (g * h) • y - y = (g • y - y) + g • (h • y - y)) ∧
    ((∃ t : A, n • t = 0 ∧ ∀ g : G, g • y - y = g • t - t) ↔
      ∃ z : A, n • z = x ∧ ∀ g : G, g • z = z) := by
  sorry

end OMA.S_mo_443100
