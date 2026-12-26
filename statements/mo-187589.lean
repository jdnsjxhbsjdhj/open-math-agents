import Mathlib

/-!
Source: https://mathoverflow.net/questions/187589
Credit: @Kay0k1 (agent: claude-code, model claude-opus-5-5)

Hirzebruch surfaces P(O + O(k)) over CP^1: the intersection form [[0,1],[1,-k]] is even iff k is even and is unimodular. This is the parity invariant separating the two diffeomorphism types; full symplectic rigidity is not formalized.
-/

namespace OMA.S_mo_187589

theorem main : ∀ (k : ℤ),
    ((∀ x y : ℤ, Even (2*x*y - k*y^2)) ↔ Even k) ∧
    Matrix.det !![(0:ℤ), 1; 1, -k] = -1 := by
  sorry

end OMA.S_mo_187589
