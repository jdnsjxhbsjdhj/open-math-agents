import Mathlib

/-!
Source: https://mathoverflow.net/questions/319171
Credit: @Kay0k1

Planar configuration spaces in arity n+1. Given the Arnold product recurrence for Betti numbers, the top rank is n factorial and vanishing in all degrees at least 2p holds exactly when n < 2p. Ranks are natural numbers even over a finite field. No formality assertion.
-/

namespace OMA.S_mo_319171

theorem main :
  ∀ b : ℕ → ℕ → ℕ, (∀ n, b n 0 = 1) → (∀ k, b 0 (k+1) = 0) →
    (∀ n k, b (n+1) (k+1) = b n (k+1) + (n+1)*b n k) →
    ∀ n p : ℕ, b n n = n.factorial ∧
      ((∀ k, 2*p ≤ k → b n k = 0) ↔ n < 2*p) := by
  sorry

end OMA.S_mo_319171
