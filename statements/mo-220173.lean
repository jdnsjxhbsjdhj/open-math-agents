import Mathlib

/-!
Source: https://mathoverflow.net/questions/220173
Credit: @Kay0k1

For the complex pair of pants x+y=1, the largest two normalized logarithmic weights differ by at most log(2)/s. This gives one-sided tropical convergence in the torus chart, without a global almost toric degeneration.
-/

namespace OMA.S_mo_220173

theorem main :
  ∀ (x y : ℂ) (s : ℝ), x + y = 1 → x ≠ 0 → y ≠ 0 → 0 < s →
    let a := Real.log ‖x‖ / s
    let b := Real.log ‖y‖ / s
    let e := Real.log 2 / s
    a ≤ max b 0 + e ∧ b ≤ max a 0 + e ∧ 0 ≤ max a b + e := by
  sorry

end OMA.S_mo_220173
