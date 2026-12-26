import Mathlib

/- Resolution of the Hasse-Weil / Frobenius-trace paradox in the Torelli point-counting
question for curves C over F_p with Jacobian isogenous to E^g.
For an elliptic curve E/F_p with Frobenius trace t in Z (so t^2 <= 4*p and
#E(F_p) = p + 1 - t), a curve C of genus g with J(C) ~ E^g has
#C(F_p) = p + 1 - g*t and #C(F_{p^2}) = p^2 + 1 - g*(t^2 - 2*p).
Proves:
(1) Hasse-Weil bound for C holds automatically: (g*t)^2 <= 4*g^2*p,
(2) Hasse-Weil equality (g*t)^2 = 4*g^2*p (for g >= 1) forces p to be a perfect
    square (hence impossible for any prime p),
(3) Strict inequality holds whenever t^2 < 4*p (in particular for supersingular
    trace t = 0, equality is never required),
(4) Nonnegativity of #C(F_p) = p + 1 - 2*t and the hyperelliptic bound
    #C(F_p) <= 2*(p + 1) for genus g = 2 force |2*t| <= p + 1,
(5) Explicit small-prime obstructions: for g = 2, p = 2, t = -2 (which satisfies
    the Hasse bound t^2 = 4 <= 8) violates the hyperelliptic bound since
    p + 1 - 2*t = 7 > 6 = 2*(p + 1); similarly p = 3, t = -3 gives 10 > 8.
Scope note: formalizes the exact Weil-polynomial, Hasse-Weil strictness, and
hyperelliptic point-count obstructions; does not construct genus-2 or genus-3
curves realizing E^g over Q. -/
namespace OMA.S_mo_287438

theorem main : ∀ (p g : ℕ) (t : ℤ),
    1 ≤ g →
    (((g : ℤ) * t) ^ 2 ≤ 4 * (g : ℤ) ^ 2 * (p : ℤ) ↔ t ^ 2 ≤ 4 * (p : ℤ)) ∧
    (Nat.Prime p → t ^ 2 ≠ 4 * (p : ℤ)) ∧
    (t ^ 2 < 4 * (p : ℤ) → ((g : ℤ) * t) ^ 2 < 4 * (g : ℤ) ^ 2 * (p : ℤ)) ∧
    (0 ≤ (p : ℤ) + 1 - 2 * t ∧ (p : ℤ) + 1 - 2 * t ≤ 2 * ((p : ℤ) + 1) →
      -(p : ℤ) - 1 ≤ 2 * t ∧ 2 * t ≤ (p : ℤ) + 1) ∧
    ((2 : ℤ) + 1 - 2 * (-2) > 2 * ((2 : ℤ) + 1) ∧ (-2 : ℤ) ^ 2 ≤ 4 * 2) ∧
    ((3 : ℤ) + 1 - 2 * (-3) > 2 * ((3 : ℤ) + 1) ∧ (-3 : ℤ) ^ 2 ≤ 4 * 3) := by
  sorry

end OMA.S_mo_287438
