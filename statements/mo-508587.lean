import Mathlib

/-!
Source: https://mathoverflow.net/questions/508587
Credit: @Kay0k1

Transform a Maurer-Cartan formal solution into a convergent one.
Kodaira-Spencer majorant mechanism for convergence of a formal Maurer-Cartan solution.
(1) The convolution inequality: the sum over i + j = k, i, j >= 1 of 1/(i^2 j^2) is at most 16/k^2.
(2) Consequence: if the norms a_k of the coefficients satisfy the quadratic recursion
a_k <= C * sum_{i+j=k} a_i a_j (k >= 2), a_0 = 0, a_1 <= b/16 and C b <= c, then a_k <= (b/(16c)) c^k / k^2,
so the series converges for |t| < 1/c.
Not proved: the elliptic (Hoelder or Sobolev) estimate giving the recursion, and the gauge transformation
turning an arbitrary formal solution into one satisfying it.
-/

namespace OMA.S_mo_508587

theorem main :
  (∀ k : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
      (if p.1 = 0 ∨ p.2 = 0 then (0 : ℝ) else 1 / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2))
        ≤ 16 / (k : ℝ) ^ 2) ∧
  (∀ (a : ℕ → ℝ) (C b c : ℝ), 0 ≤ C → 0 < b → 0 < c → C * b ≤ c →
    (∀ k, 0 ≤ a k) → a 0 = 0 → a 1 ≤ b / 16 →
    (∀ k, 2 ≤ k → a k ≤ C * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, a p.1 * a p.2) →
    ∀ k, a k ≤ b / (16 * c) * c ^ k / (k : ℝ) ^ 2) := by
  sorry

end OMA.S_mo_508587
