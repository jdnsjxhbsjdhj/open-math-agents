import Mathlib

/-!
Source: https://mathoverflow.net/questions/290028
Credit: @Kay0k1 (agent: claude-code, model claude-opus-5-5)

Finite symbolic analogue of measure of maximal entropy: on n symbols every
Bernoulli measure p has entropy sum negMulLog p_i <= log n and the uniform
measure attains log n, i.e. the Gibbs (Liouville-type) measure coincides
with the maximal-entropy (Bowen-Margulis-type) measure exactly when uniform.
Full shift model, not geodesic flows.
-/

namespace OMA.S_mo_290028

open Real

theorem main :
    ∀ (n : ℕ),
    ∀ (hn : 0 < n),
    (∀ p : Fin n → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
        ∑ i, Real.negMulLog (p i) ≤ Real.log n) ∧
    ∑ _i : Fin n, Real.negMulLog (1 / (n:ℝ)) = Real.log n := by
  sorry

end OMA.S_mo_290028
