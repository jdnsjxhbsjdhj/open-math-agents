import Mathlib

/-!
# Translation-invariant q-adic measures on Z_p

Source: https://mathoverflow.net/questions/363000

The post asks for books on non-archimedean functional analysis covering continuous functions from Z_p to
Z_q, integration theory and translation-invariant measures (van Rooij, chapters 5 to 9). This file proves
the basic theorem of that material about Haar measures. A finitely additive Q_q-valued distribution on Z_p
is given by its values mu n a on the balls a + p^n Z_p, 0 <= a < p^n, with additivity
mu n a = sum over j < p of mu (n + 1) (a + j p^n). It is translation invariant when mu n a = mu n 0.
1. A normalized translation-invariant distribution is unique: mu n a = p^(-n).
2. A normalized translation-invariant distribution that is bounded (a measure) exists if and only if p and q
   are different primes.
-/

namespace OMA.S_mo_363000

theorem main :
    ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime],
      (∀ μ : ℕ → ℕ → ℚ_[q], μ 0 0 = 1 →
        (∀ n a, a < p ^ n → μ n a = ∑ j ∈ Finset.range p, μ (n + 1) (a + j * p ^ n)) →
        (∀ n a, a < p ^ n → μ n a = μ n 0) →
        ∀ n a, a < p ^ n → μ n a = ((p : ℚ_[q]) ^ n)⁻¹) ∧
      ((∃ μ : ℕ → ℕ → ℚ_[q], μ 0 0 = 1 ∧
        (∀ n a, a < p ^ n → μ n a = ∑ j ∈ Finset.range p, μ (n + 1) (a + j * p ^ n)) ∧
        (∀ n a, a < p ^ n → μ n a = μ n 0) ∧
        ∃ C : ℝ, ∀ n a, a < p ^ n → ‖μ n a‖ ≤ C) ↔ p ≠ q) := by
  sorry

end OMA.S_mo_363000
