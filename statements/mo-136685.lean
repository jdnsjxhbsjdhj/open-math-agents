import Mathlib

/-!
Source: https://mathoverflow.net/questions/136685
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the question asks whether sublinearity of the G-expectation is what blocks a Malliavin integration by parts formula. Formalized core: a sublinear expectation (subadditive, positively homogeneous) is symmetric, E(-X) = -E(X), if and only if it is linear. A duality formula E[F delta(u)] = E[<DF,u>] valid for all F is linear in F on both sides, so it forces exactly this symmetry on its range; hence it can only hold on the linear part of a sublinear expectation. Also exhibited: a monotone, constant preserving sublinear expectation on R^2 (max of two linear scenarios, the two-point model of volatility uncertainty) that is not symmetric. Not formalized: G-Brownian motion itself or a Malliavin derivative on the G-expectation space.
-/

namespace OMA.S_mo_136685

theorem main :
  (∀ (V : Type) [AddCommGroup V] [Module ℝ V] (E : V → ℝ),
    (∀ x y, E (x + y) ≤ E x + E y) →
    (∀ (c : ℝ) x, 0 ≤ c → E (c • x) = c * E x) →
    ((∀ x, E (-x) = -E x) ↔
      ((∀ x y, E (x + y) = E x + E y) ∧ ∀ (c : ℝ) x, E (c • x) = c * E x))) ∧
  (∃ E : ℝ × ℝ → ℝ,
    (∀ x y, E (x + y) ≤ E x + E y) ∧
    (∀ (c : ℝ) x, 0 ≤ c → E (c • x) = c * E x) ∧
    (∀ x y : ℝ × ℝ, x.1 ≤ y.1 → x.2 ≤ y.2 → E x ≤ E y) ∧
    E (1, 1) = 1 ∧ ¬ ∀ x, E (-x) = -E x) := by
  sorry

end OMA.S_mo_136685
