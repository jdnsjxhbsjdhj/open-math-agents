import Mathlib

/-!
Source: https://mathoverflow.net/questions/471418
Credit: @Kay0k1

Exact algebraic reformulation, sharp term bounds, summability, absolute
convergence, and rigorous positive enclosure for the infinite product
  ∏' k : ℕ, (1 - ((k + 2)^(1/3) - (k + 1)^(1/3))^3)
(reindexed with k : ℕ corresponding to index k + 1 ≥ 1).
Does not assert an elementary closed form in terms of known constants.
-/

namespace OMA.S_mo_471418

theorem main :
  ∀ (a t f : ℕ → ℝ),
    a = (fun k : ℕ => ((k + 1 : ℝ) ^ (1 / 3 : ℝ))) →
    t = (fun k => a (k + 1) - a k) →
    f = (fun k => 1 - (t k) ^ 3) →
    (∀ k : ℕ, f k = 3 * a k * a (k + 1) * t k) ∧
    (∀ k : ℕ, 0 < t k ∧ t k ≤ 1 / (3 * ((k + 1 : ℝ) ^ (2 / 3 : ℝ)))) ∧
    (∀ k : ℕ, 0 < f k ∧ f k < 1) ∧
    Summable (fun k : ℕ => (t k) ^ 3) ∧
    Multipliable f ∧
    1 - Real.pi ^ 2 / 162 ≤ ∏' k : ℕ, f k ∧
    ∏' k : ℕ, f k < 1 := by
  sorry

end OMA.S_mo_471418
