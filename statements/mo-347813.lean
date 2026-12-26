import Mathlib

/- Local contact three-space model only. The hyperbola xy = c smoothing the projected axes lifts to the logarithmic front, and the lift is unique up to vertical translation on the positive branch. No global identification with the GPS construction is assumed or proved. -/
namespace OMA.S_mo_347813


theorem main : ∀ (c : ℝ), c ≠ 0 →
    (∀ x : ℝ, 0 < x → x * (c / x) = c ∧
      HasDerivAt (fun t => c * Real.log t) (c / x) x) ∧
    ∀ z : ℝ → ℝ, (∀ x : ℝ, 0 < x → HasDerivAt z (c / x) x) →
      ∃ k : ℝ, ∀ x : ℝ, 0 < x → z x = c * Real.log x + k := by
  sorry

end OMA.S_mo_347813
