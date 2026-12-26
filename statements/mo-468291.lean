import Mathlib

/-!
Source: https://mathoverflow.net/questions/468291
Credit: @Kay0k1

Eckmann–Hilton for based homotopy classes in a topological group. Assuming interchange with concatenation and a common unit, pointwise multiplication coincides with concatenation and conjugation by any class acts trivially. No computation for a specific symplectic manifold.
-/

namespace OMA.S_mo_468291

theorem main :
  ∀ {G : Type} [Group G] (point : G → G → G),
    (∀ a, point 1 a = a) → (∀ a, point a 1 = a) →
    (∀ a b c d, point (a*b) (c*d) = point a c * point b d) →
    ∀ a b, point a b = a*b ∧ a*b = b*a ∧ point (point a b) a⁻¹ = b := by
  sorry

end OMA.S_mo_468291
