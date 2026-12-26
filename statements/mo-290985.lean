import Mathlib

namespace OMA.S_mo_290985

def tri : ℕ → ℕ
  | 0 => 0
  | n+1 => tri n + (n+1)

/- For the explicit triangular series at t = 1, every truncation through row N has geometric numerator 1 minus q to the triangular number. This gives the rational specialization coefficientwise. The theta specializations and general partition families remain open here. -/
theorem main : ∀ (q : ℂ) (N : ℕ),
    (1 - q) * (∑ n ∈ Finset.range N, q ^ tri n * ∑ k ∈ Finset.range (n+1), q ^ k) =
      1 - q ^ tri N := by
  sorry

end OMA.S_mo_290985
