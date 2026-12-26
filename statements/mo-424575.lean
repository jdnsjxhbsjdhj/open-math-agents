import Mathlib

/-!
Source: https://mathoverflow.net/questions/424575
Credit: @Kay0k1

Relative homology test for capping a candidate homology circle filling
by a single meridional two-handle. Given the exact sequence in degrees
two and one, both absolute groups vanish precisely when the attaching
class generates H1 (coordinate ±1). This computes the algebraic step
only, without constructing fillings or classifying knots.
-/

namespace OMA.S_mo_424575

theorem main :
  ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B]
    (i : A →+ ℤ) (q : ℤ →+ B) (m : ℤ),
    Function.Injective i → Function.Surjective q →
    (∀ x, (∃ a, i a = x) ↔ m*x = 0) →
    (∀ y, q y = 0 ↔ ∃ x, m*x = y) →
    ((∀ a, a = (0 : A)) ∧ (∀ b, b = (0 : B)) ↔ m = 1 ∨ m = -1) := by
  sorry

end OMA.S_mo_424575
