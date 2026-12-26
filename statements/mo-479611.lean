import Mathlib

namespace OMA.S_mo_479611


-- For a Tate period q the rank one pairing q^(mn) is multiplicative in both inputs and its valuation has trivial radicals when ord q is positive. The analytic Tate quotient is assumed as context, not constructed.
theorem main : ∀ (G : Type) [CommGroup G] (q : G) (v : G → ℤ),
    (∀ a : ℤ, v (q ^ a) = a * v q) → 0 < v q →
    (∀ a b c : ℤ, q ^ ((a+b)*c) = q ^ (a*c) * q ^ (b*c)) ∧
    (∀ a b c : ℤ, q ^ (a*(b+c)) = q ^ (a*b) * q ^ (a*c)) ∧
    (∀ a : ℤ, (∀ b : ℤ, v (q ^ (a*b)) = 0) ↔ a = 0) ∧
    (∀ b : ℤ, (∀ a : ℤ, v (q ^ (a*b)) = 0) ↔ b = 0) := by sorry

end OMA.S_mo_479611
