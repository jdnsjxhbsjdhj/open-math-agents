import Mathlib

/- Strict descent of a group action along a surjective homomorphism, modeling passage from a decomposition group to the residue Galois group. A unique descended action exists exactly when inertia acts trivially. This concerns the given action only. It does not rule out other descent data or construct a derived functor. -/
namespace OMA.S_mo_470667

theorem main : ∀ (G H A : Type) [Group G] [Group H] [Group A]
    (q : G →* H) (ρ : G →* A), Function.Surjective q →
    ((∀ g, q g = 1 → ρ g = 1) ↔ ∃! τ : H →* A, ∀ g, τ (q g) = ρ g) := by
  sorry

end OMA.S_mo_470667
