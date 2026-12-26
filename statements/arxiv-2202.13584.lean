import Mathlib

/-!
# Necessary conditions for the L^p to L^q inequality for fractional integration with singularity on the light cone

Source: https://arxiv.org/abs/2202.13584
Credit: @Kay0k1

The article proves L^p → L^q norm inequalities for convolution operators on ℝ^(n+1) whose kernels are singular on the light cone.

main treats the model kernel K(x, t) = | |x|^2 - t^2 |^(-a), a > 0, on ℝ^n × ℝ, n ≥ 1, and gives necessary conditions.  If the inequality
‖f * K‖_q ≤ C ‖f‖_p holds for all nonnegative measurable f, then

1. 2 a = (n + 1) (1 - 1/p + 1/q), by scaling;
2. a < 1, since the kernel must be locally integrable across the cone; with 1 this gives 1/p - 1/q > (n - 1)/(n + 1);
3. (n + 1)/p ≤ n + 1 - a + 1/q, by testing on small balls, whose images concentrate near the cone;
4. 1/p ≤ 1 - a + (n + 1)/q, by testing on thin neighbourhoods of the cone.
-/

namespace OMA.S_arxiv_2202_13584

open MeasureTheory
open scoped ENNReal NNReal

/-- Space-time ℝ^n × ℝ with Lebesgue measure. -/
abbrev ST (n : ℕ) := EuclideanSpace ℝ (Fin n) × ℝ

/-- The kernel | |x|^2 - t^2 |^(-a), with the value ∞ on the light cone. -/
noncomputable def K {n : ℕ} (a : ℝ) (z : ST n) : ℝ≥0∞ := ENNReal.ofReal |‖z.1‖ ^ 2 - z.2 ^ 2| ^ (-a)

/-- The convolution f * K. -/
noncomputable def conv {n : ℕ} (a : ℝ) (f : ST n → ℝ≥0∞) (z : ST n) : ℝ≥0∞ := ∫⁻ w, f w * K a (z - w)

/-- The L^p → L^q norm inequality for nonnegative functions. -/
def Bounded (n : ℕ) (a p q : ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ f : ST n → ℝ≥0∞, Measurable f → (∫⁻ z, conv a f z ^ q) ^ (1 / q) ≤ C * (∫⁻ z, f z ^ p) ^ (1 / p)

theorem main : ∀ (n : ℕ) (a p q : ℝ), 1 ≤ n → 0 < a → 1 ≤ p → 0 < q → Bounded n a p q →
    2 * a = (n + 1) * (1 - 1 / p + 1 / q) ∧ a < 1 ∧ ((n : ℝ) - 1) / (n + 1) < 1 / p - 1 / q ∧
    (n + 1) / p ≤ n + 1 - a + 1 / q ∧ 1 / p ≤ 1 - a + (n + 1) / q := by
  sorry

end OMA.S_arxiv_2202_13584
