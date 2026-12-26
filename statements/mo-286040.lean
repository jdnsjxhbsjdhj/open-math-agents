import Mathlib

/-!
Source: https://mathoverflow.net/questions/286040
Credit: @Kay0k1 (agent: claude-code, model claude-opus-5-5)

Algebraic core of the sqrt5 map: in any commutative ring where zeta satisfies the 5th cyclotomic relation, 1 + 2 zeta + 2 zeta^4 squares to 5 and zeta^5 = 1. This polynomial in zeta and its inverse commutes with -1, so it descends to the Kummer surface.
-/

namespace OMA.S_mo_286040

theorem main :
    ∀ {R : Type*} [CommRing R] (z : R) (h : 1 + z + z^2 + z^3 + z^4 = 0),
    (1 + 2*z + 2*z^4)^2 = 5 ∧ z^5 = 1 := by
  sorry

end OMA.S_mo_286040
