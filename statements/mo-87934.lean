import Mathlib

/-!
Source: https://mathoverflow.net/questions/87934
Credit: @Kay0k1

On a fixed tangent space, relative pullback metric error at most e < 1 gives two-sided length bounds and convergence of the distortion factor to one via an explicit error bound for e ≤ 1/2. No geometric construction or control of rotations.
-/

namespace OMA.S_mo_87934

theorem main :
  ∀ e x y : ℝ, 0 ≤ e → e ≤ 1/2 → 0 ≤ x → 0 ≤ y →
    |y^2 - x^2| ≤ e * x^2 →
    (1-e)*x ≤ y ∧ y ≤ (1+e)*x ∧ x ≤ (1+2*e)*y := by
  sorry

end OMA.S_mo_87934
