import Mathlib

/-!
Source: https://mathoverflow.net/questions/181191
Credit: @Kay0k1

Principal-parts proof reduced to finite-dimensional obstruction theory. If every unobstructed principal part of order ≤ g+1 lifts to a meromorphic function and constants have zero principal part, some lift is nonconstant. The analytic exactness and genus dimension are hypotheses.
-/

namespace OMA.S_mo_181191

theorem main :
  ∀ (g : ℕ) (H M : Type) [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H],
    Module.finrank ℂ H = g →
    ∀ (δ : (Fin (g+1) → ℂ) →ₗ[ℂ] H) (pp : M → Fin (g+1) → ℂ)
      (constant : M → Prop),
    (∀ m, constant m → pp m = 0) →
    (∀ p, δ p = 0 → ∃ m, pp m = p) →
    ∃ m, ¬ constant m ∧ pp m ≠ 0 := by
  sorry

end OMA.S_mo_181191
