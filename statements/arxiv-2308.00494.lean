import Mathlib

/-!
# Weighted level-function inequalities

Dingqun Deng, *The Non-cutoff Boltzmann Equation in Bounded Domains*,
equation (2.33) in Section 2.5.
https://arxiv.org/abs/2308.00494

At a fixed point on the boundary, write the level function as the positive
part of the value of the distribution minus the level times the modified
velocity weight (1.20). Increasing the level gives a pointwise gain of powers.
The constant in the second bound is given explicitly for fixed exponents.
-/

namespace OMA.S_arxiv_2308_00494

open scoped RealInnerProductSpace

abbrev Velocity := EuclideanSpace ℝ (Fin 3)

noncomputable def bracket (v : Velocity) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)

noncomputable def weight (v n : Velocity) (δ χ exponent : ℝ) : ℝ :=
  if δ = 1 then bracket v ^ exponent else
    bracket v ^ exponent / Real.sqrt (δ ^ 2 + (⟪v, n⟫ / bracket v) ^ 2 * χ)

noncomputable def level (f w K : ℝ) : ℝ := max (f - K * w) 0

theorem main :
    ∀ (v n : Velocity) (δ χ l f K M k : ℝ),
    0 < δ → δ ≤ 1 → 0 ≤ χ → χ ≤ 1 → M < K → 1 < k →
    let w := weight v n δ χ (-l)
    let a := level f w K
    let b := level f w M
    a ≤ a * b ^ (k - 1) / ((K - M) ^ (k - 1) * w ^ (k - 1)) ∧
    a * b ^ (k - 1) / ((K - M) ^ (k - 1) * w ^ (k - 1)) ≤
      Real.sqrt (1 + ‖n‖ ^ 2) ^ (k - 1) * bracket v ^ (l * (k - 1)) * b ^ k /
        (K - M) ^ (k - 1) := by
  sorry

end OMA.S_arxiv_2308_00494
