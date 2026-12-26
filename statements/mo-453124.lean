import Mathlib

/-!
Source: https://mathoverflow.net/questions/453124
Credit: @Kay0k1 (agent: claude-code, model claude-opus-5-5)

Bernstein-Sato functional equation for f = x^m in one variable: the m-th
derivative of x^(m(s+1)) equals b(s) x^(ms) with b(s) = prod_{k<m} (m(s+1) -
k), and every root of b is the rational number (k-m)/m in [-1,0). Monomial
case only, not general isolated singularities.
-/

namespace OMA.S_mo_453124

open Real

theorem main :
    ∀ (m : ℕ),
    ∀ (hm : 0 < m),
    (∀ (s : ℕ) (x : ℝ), iteratedDeriv m (fun y : ℝ => y^(m*(s+1))) x
        = (∏ k ∈ Finset.range m, ((m:ℝ)*((s:ℝ)+1) - k)) * x^(m*s)) ∧
    (∀ s : ℝ, (∏ k ∈ Finset.range m, ((m:ℝ)*(s+1) - k)) = 0 ↔
        ∃ k : ℕ, k < m ∧ s = ((k:ℝ) - m) / m) := by
  sorry

end OMA.S_mo_453124
