import Mathlib

namespace OMA.S_mo_225450

/- Changing compact subgroups at finitely many places rescales the real normalization by a positive rational product of intersection index ratios. Local volumes are given by coset counts times intersection volume. This computes relative normalization only, leaving the absolute Killing metric constant undetermined. -/
theorem main : ∀ (P : Type) (s : Finset P) (i j : P → ℕ) (v : P → ℝ)
    (hi : ∀ p, 0 < i p) (hj : ∀ p, 0 < j p) (hv : ∀ p, 0 < v p)
    (c d : ℝ), c * (∏ p ∈ s, (j p : ℝ) * v p) =
      d * (∏ p ∈ s, (i p : ℝ) * v p) →
    ∃ q : ℚ, 0 < q ∧ q = (∏ p ∈ s, (j p : ℚ) / i p) ∧ d = c * (q : ℝ) := by sorry

end OMA.S_mo_225450
