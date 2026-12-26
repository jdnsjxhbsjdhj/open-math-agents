import Mathlib

/-!
# Poincare-Perron asymptotics for second order recurrences with positive variable coefficients

Source: https://mathoverflow.net/questions/401255

The post asks about the status of rigorous asymptotics for holonomic (variable coefficient)
recurrences, starting from the Poincare-Perron theorem for second order recurrences.

Here u satisfies u (n + 2) = a n * u (n + 1) + b n * u n with a n positive, b n nonnegative,
a n tending to alpha > 0 and b n tending to beta >= 0 (this covers every holonomic recurrence
u (n + 2) = p n * u (n + 1) + q n * u n whose rational coefficients are eventually of this sign
with finite limits), and positive initial values. Then the ratio u (n + 1) / u n converges to
the dominant root of the limiting characteristic polynomial x ^ 2 - alpha * x - beta, namely
(alpha + sqrt (alpha ^ 2 + 4 * beta)) / 2, and the n-th root of u n converges to the same number.
-/

namespace OMA.S_mo_401255

theorem main : ∀ (a b u : ℕ → ℝ) (α β : ℝ), 0 < α → 0 ≤ β →
    Filter.Tendsto a Filter.atTop (nhds α) → Filter.Tendsto b Filter.atTop (nhds β) →
    (∀ n, 0 < a n ∧ 0 ≤ b n) → 0 < u 0 → 0 < u 1 →
    (∀ n, u (n + 2) = a n * u (n + 1) + b n * u n) →
    Filter.Tendsto (fun n => u (n + 1) / u n) Filter.atTop
        (nhds ((α + Real.sqrt (α ^ 2 + 4 * β)) / 2)) ∧
      Filter.Tendsto (fun n : ℕ => u n ^ ((1 : ℝ) / n)) Filter.atTop
        (nhds ((α + Real.sqrt (α ^ 2 + 4 * β)) / 2)) := by
  sorry

end OMA.S_mo_401255
