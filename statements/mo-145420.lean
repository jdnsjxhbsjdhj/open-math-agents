import Mathlib

/- Pointwise tangent space on a fixed contact plane. The linearized complex structure constraint is equivalent to being an infinitesimal conjugation. This excludes global integrability, Levi conditions and manifold topology. -/
namespace OMA.S_mo_145420

theorem main : ∀ (R : Type) [Ring R] (J A : R),
    J * J = -1 → Function.Injective (fun x : R => x + x) →
    (∀ x : R, ∃ y : R, y + y = x) →
    (J * A + A * J = 0 ↔ ∃ B : R, A = B * J - J * B) := by sorry

end OMA.S_mo_145420
