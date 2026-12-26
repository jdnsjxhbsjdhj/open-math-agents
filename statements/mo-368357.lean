import Mathlib

/-!
Source: https://mathoverflow.net/questions/368357
Credit: @Kay0k1

Local order-four quotient of the disk, on the positive real ray x = t².
The potential -log(1-sqrt(x)) pulls back under z = w⁴ to the disk
potential -log(1-|w|²). Prove uniform boundedness near zero, the exact
coordinate derivative and its unboundedness. This is a local conical
model, not an intrinsic gradient estimate or a global example on the
semiample canonical model of the question.
-/

namespace OMA.S_mo_368357

theorem main :
  let φ := fun x : ℝ => -Real.log (1 - Real.sqrt x)
  (∀ t : ℝ, 0 < t → t ≤ 1/2 →
    0 ≤ φ (t^2) ∧ φ (t^2) ≤ Real.log 2 ∧
    HasDerivAt φ (1 / (2*t*(1-t))) (t^2)) ∧
  ∀ B δ : ℝ, 0 < B → 0 < δ → ∃ x : ℝ, 0 < x ∧ x < δ ∧ B < deriv φ x := by
  sorry

end OMA.S_mo_368357
