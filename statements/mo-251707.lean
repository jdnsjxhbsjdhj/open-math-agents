import Mathlib

/- Conditional height reduction on the projective line. Given the Vojta proximity estimate outside a finite set and a degree dependent discriminant bound, every violation of the coefficient 2d plus epsilon has explicitly bounded height or is exceptional. Northcott finiteness is assumed. Neither input estimate is proved. -/
namespace OMA.S_mo_251707

theorem main : ∀ (X : Type) (h m D : X → ℝ) (d : ℕ) (ε C B : ℝ) (E : Set X),
    0 < ε → E.Finite → (∀ T, {x | h x ≤ T}.Finite) →
    (∀ x ∉ E, m x - 2 * h x ≤ D x + ε / 2 * h x + C) →
    (∀ x, D x ≤ (2 * (d : ℝ) - 2) * h x + B) →
    {x | (2 * (d : ℝ) + ε) * h x < m x}.Finite := by
  sorry

end OMA.S_mo_251707
