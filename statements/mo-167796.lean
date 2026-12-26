import Mathlib

namespace OMA.S_mo_167796

-- Moment countermodels for interval counts. No distributional limit for primes is claimed.
def symmetricLaw (μ d p : ℝ) : Prop :=
  0 < p ∧ 2*p ≤ 1 ∧ 0 ≤ μ-d ∧
  p*(μ-d) + (1-2*p)*μ + p*(μ+d) = μ ∧
  p*((μ-d)-μ)^2 + (1-2*p)*(μ-μ)^2 + p*((μ+d)-μ)^2 = μ

theorem main :
    ∀ (ε : ℝ), 0 < ε → ∀ n : ℕ, 1 < (n : ℝ) → 1 < ε * n →
      symmetricLaw ((n : ℝ)^2) n (1/2) ∧
      (n : ℝ) < ε * (n : ℝ)^2 ∧
      symmetricLaw ((n : ℝ)^2) ((n : ℝ)^2) (1/(2*(n : ℝ)^2)) := by
  sorry

end OMA.S_mo_167796
