import Mathlib

namespace OMA.S_mo_257511

/- Ramified rank-two matrix model with uniformizer acting by (x,y) ↦ (p y,x) and fixed by coefficient Frobenius. Classifies commuting linearized Frobenius matrices and computes their determinant. Gives a height-one candidate for E = u² − p and an obstruction to the inert swap. No identification with a geometric Kisin module. -/

theorem main : ∀ (R : Type) [CommRing R] (p u : R),
    (∀ a b c d : R, (∀ x y : R,
      (a * (p*y) + b*x, c * (p*y) + d*x) =
      (p * (c*x+d*y), a*x+b*y)) ↔ b = p*c ∧ d = a) ∧
    (∀ a c : R, a*a - (p*c)*c = a^2 - p*c^2) ∧
    (∀ x y : R, (u*(u*x+p*y)-p*(x+u*y), -(u*x+p*y)+u*(x+u*y)) =
      ((u^2-p)*x, (u^2-p)*y)) ∧
    (∀ E : R, p*E ≠ 1 → ¬ (∀ x y : R, (x, E*(p*y)) = (p*(E*x),y))) := by
  sorry

end OMA.S_mo_257511
