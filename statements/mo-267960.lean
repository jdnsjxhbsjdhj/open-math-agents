import Mathlib

/-!
# Mestre's Sum Summand Identity and Sharp Hasse Bounds

Source: https://mathoverflow.net/questions/267960 (question body defining
Mestre's sum `S(E, N) = ∑_{p < N} ((2 - a_p) / |E(𝔽_p)|) * log p`).

For a real number `p ≥ 2` and a Frobenius trace `a : ℝ` satisfying Hasse's
bound `|a| ≤ 2 * √p`, setting `N := p + 1 - a` (modeling `|E(𝔽_p)|`):
1. `(√p - 1)² ≤ N ≤ (√p + 1)²` and `0 < N`.
2. Exact rewrite identity: `(2 - a) / N = 1 - (p - 1) / N`.
3. Antitonicity: if `a₁ ≤ a₂ ≤ 2 * √p`, then
   `(2 - a₂) / (p + 1 - a₂) ≤ (2 - a₁) / (p + 1 - a₁)`.
4. Sharp Hasse bounds:
   `-2 / (√p - 1) ≤ (2 - a) / N ≤ 2 / (√p + 1)`.

What is not formalized: Hasse's theorem on elliptic curves over `𝔽_p`, Nagao's
conjecture, or the Rosen–Silverman theorem on rational elliptic surfaces.

Credit: @yhay81
-/

namespace OMA.S_mo_267960

theorem main : ∀ (p a : ℝ), 2 ≤ p → |a| ≤ 2 * Real.sqrt p → let N := p + 1 - a; ((Real.sqrt p - 1) ^ 2 ≤ N ∧ N ≤ (Real.sqrt p + 1) ^ 2 ∧ 0 < N) ∧ ((2 - a) / N = 1 - (p - 1) / N) ∧ (∀ a₁ a₂ : ℝ, a₁ ≤ a₂ → a₂ ≤ 2 * Real.sqrt p → (2 - a₂) / (p + 1 - a₂) ≤ (2 - a₁) / (p + 1 - a₁)) ∧ (-2 / (Real.sqrt p - 1) ≤ (2 - a) / N ∧ (2 - a) / N ≤ 2 / (Real.sqrt p + 1)) := by sorry

end OMA.S_mo_267960
