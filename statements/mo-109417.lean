import Mathlib

/-!
# Bhargava `n`-Selmer Average `σ₁(n)` and Rank-Distribution Arithmetic

Source: https://mathoverflow.net/questions/109417 (question body citing
Bhargava's conjecture that the average size of `S_n(E/ℚ)` is `∑_{d | n} d`,
and Silverberg's deduction of `50%` rank `0` / `50%` rank `1`).

1. Divisor-sum function `σ₁(n) := ∑ d ∈ n.divisors, d`:
   - Small Selmer averages: `σ₁(2) = 3`, `σ₁(3) = 4`, `σ₁(4) = 7`, `σ₁(5) = 6`,
     `σ₁(6) = 12`.
   - Multiplicativity: `n.Coprime m → σ₁(n * m) = σ₁(n) * σ₁(m)`.
   - Prime-power formula: `p.Prime → (p - 1) * σ₁(p ^ k) = p ^ (k + 1) - 1`.
2. Rank-distribution deduction: for nonnegative real densities
   `p₀, p₁, p₂ₑ, p₂ₒ : ℝ` satisfying `p₀ + p₁ + p₂ₑ + p₂ₒ = 1`,
   `p₀ + p₂ₑ = 1 / 2`, `p₁ + p₂ₒ = 1 / 2`, and `p₂ₑ + p₂ₒ = 0`, we have
   `p₀ = 1 / 2` and `p₁ = 1 / 2` (and `p₂ₑ = 0`, `p₂ₒ = 0`).

What is not formalized: Bhargava's conjecture for `n > 5`, the parity
conjecture, or equidistribution of root numbers of elliptic curves over `ℚ`.

Credit: @yhay81
-/

namespace OMA.S_mo_109417

theorem main : (let s1 : ℕ → ℕ := fun n ↦ ∑ d ∈ n.divisors, d; s1 2 = 3 ∧ s1 3 = 4 ∧ s1 4 = 7 ∧ s1 5 = 6 ∧ s1 6 = 12 ∧ (∀ n m : ℕ, n.Coprime m → s1 (n * m) = s1 n * s1 m) ∧ (∀ (p k : ℕ), p.Prime → (p - 1) * s1 (p ^ k) = p ^ (k + 1) - 1)) ∧ (∀ p0 p1 p2e p2o : ℝ, 0 ≤ p2e → 0 ≤ p2o → p0 + p1 + p2e + p2o = 1 → p0 + p2e = 1 / 2 → p1 + p2o = 1 / 2 → p2e + p2o = 0 → p0 = 1 / 2 ∧ p1 = 1 / 2 ∧ p2e = 0 ∧ p2o = 0) := by sorry

end OMA.S_mo_109417
