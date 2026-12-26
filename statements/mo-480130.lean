import Mathlib

namespace OMA.S_mo_480130


theorem main :
    (∀ θ : ℝ, θ ≠ 0 → ∀ ψ : (ℕ →₀ ℕ) → ℂ, Summable (fun n => ‖ψ n‖ ^ 2) →
      (∀ (k : ℕ) (n : ℕ →₀ ℕ),
        (Real.cosh θ : ℂ) * ((Real.sqrt (n k + 1) : ℂ) * ψ (n + Finsupp.single k 1))
          + (Real.sinh θ : ℂ) * ((Real.sqrt (n k) : ℂ) * ψ (n - Finsupp.single k 1)) = 0) → ψ = 0) ∧
    (∃ ψ : (ℕ →₀ ℕ) → ℂ, ψ ≠ 0 ∧ Summable (fun n => ‖ψ n‖ ^ 2) ∧
      ∀ (k : ℕ) (n : ℕ →₀ ℕ), (Real.sqrt (n k + 1) : ℂ) * ψ (n + Finsupp.single k 1) = 0) ∧
    (∀ (N : ℕ) (θ : ℝ), ∃ ψ : (Fin N → ℕ) → ℂ, ψ ≠ 0 ∧ Summable (fun n => ‖ψ n‖ ^ 2) ∧
      ∀ (k : Fin N) (n : Fin N → ℕ),
        (Real.cosh θ : ℂ) * ((Real.sqrt (n k + 1) : ℂ) * ψ (n + Pi.single k 1))
          + (Real.sinh θ : ℂ) * ((Real.sqrt (n k) : ℂ) * ψ (n - Pi.single k 1)) = 0) := by
  sorry

end OMA.S_mo_480130
