import Mathlib

namespace OMA.S_mo_479065

/- Arithmetic part of the Hasse coefficient test for y² = x³ - x. In the binomial expansion of x^n times (x² - 1)^n with n = (p - 1)/2, a nonzero contribution modulo p at degree p - 1 occurs exactly for primes congruent to one modulo four. The elliptic ordinarity criterion and density are external. -/

theorem main :
    ∀ (p n : ℕ), p.Prime → p = 2*n+1 →
      ((∃ j : ℕ, j ≤ n ∧ n+2*j = p-1 ∧ ¬ p ∣ n.choose j) ↔ p % 4 = 1) := by
  sorry

end OMA.S_mo_479065
