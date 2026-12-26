import Mathlib

/-!
Source: https://mathoverflow.net/questions/316819
Credit: @Kay0k1

Six-dimensional cup-product test in rank two. For a symmetric integral triple form, a nonsingular real Lefschetz pairing forces one of three explicit integral classes to have nonsingular pairing and one of four to have nonzero cube. This rules out two elementary obstructions in that case, without deciding projective realization.
-/

namespace OMA.S_mo_316819

theorem main :
  ∀ a b c d : ℤ,
    (∃ x y : ℝ, (a*x + b*y)*(c*x + d*y) - (b*x + c*y)^2 ≠ 0) →
    (a*c-b^2 ≠ 0 ∨ b*d-c^2 ≠ 0 ∨ (a+b)*(c+d)-(b+c)^2 ≠ 0) ∧
    (a ≠ 0 ∨ d ≠ 0 ∨ a+3*b+3*c+d ≠ 0 ∨ a-3*b+3*c-d ≠ 0) := by
  sorry

end OMA.S_mo_316819
