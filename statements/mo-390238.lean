import Mathlib

namespace OMA.S_mo_390238

/- On group basis elements, twisted cyclicity of a linear functional on the group algebra is equivalent to twisted conjugacy invariance of its coefficient function. This describes the dual trace relations, without constructing the categorical trace. -/

theorem main : ∀ (G : Type) [Group G] (F : G ≃* G) (f : G → ℂ),
    (∀ x y, f (x * y) = f (y * F x)) ↔
    (∀ x z, f (x * z * (F x)⁻¹) = f z) := by sorry

end OMA.S_mo_390238
