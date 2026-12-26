import Mathlib

/- Small denominator convergence step. A polynomial reciprocal bound on positive distances preserves absolute summability of geometrically decaying coefficients after division, including eventual bounds. No derivation of the bound from logarithms, nonlinear iteration or neighborhood equivalence. -/
namespace OMA.S_mo_325408


theorem main : ∀ (a d : ℕ → ℝ) (q C : ℝ) (k : ℕ), 0 ≤ q → q < 1 → 0 ≤ C →
    (∀ᶠ n in Filter.atTop, 0 < d n ∧ 1 / d n ≤ C * (n : ℝ)^k ∧ |a n| ≤ q^n) →
    Summable (fun n => |a n / d n|) := by
  sorry

end OMA.S_mo_325408
