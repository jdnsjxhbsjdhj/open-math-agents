import Mathlib

namespace OMA.S_mo_376384

/- Finite constant group case of Q1. For a finite group G every point of Spec of the integer function ring over an integral domain is evaluation at a unique group element. This identifies points only, without the infinite Galois limit or class field theory. -/
theorem main : ∀ (G R : Type) [Group G] [Fintype G] [CommRing R] [IsDomain R]
    (φ : (G → ℤ) →+* R), ∃! g : G, ∀ f : G → ℤ, φ f = (f g : R) := by sorry

end OMA.S_mo_376384
