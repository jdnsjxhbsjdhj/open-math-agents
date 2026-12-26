import Mathlib

namespace OMA.S_mo_479671

/- Infinitesimal representation calculation with a fixed unital algebra map.
Multiplicativity of the dual-number lift is equivalent to the Hochschild
one-cocycle identity. Two such lifts intertwine by an infinitesimal change
of basis exactly for an inner difference. This concerns tangent directions,
without computing singular cohomology or the stable limit. -/

variable {B : Type} [Ring B]

def product (u v : B × B) : B × B :=
  (u.1 * v.1, u.1 * v.2 + u.2 * v.1)

theorem main : ∀ (k A B : Type) [Field k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] (ρ : A →ₐ[k] B) (D E : A →ₗ[k] B) (b : B),
    ((∀ x y, (ρ (x*y), D (x*y)) = product (ρ x, D x) (ρ y, D y)) ↔
      ∀ x y, D (x*y) = ρ x * D y + D x * ρ y) ∧
    ((∀ x, product (1,b) (ρ x, D x) = product (ρ x, E x) (1,b)) ↔
      ∀ x, E x - D x = b * ρ x - ρ x * b) := by
  sorry

end OMA.S_mo_479671
