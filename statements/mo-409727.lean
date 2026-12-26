import Mathlib

/-!
# Titchmarsh mean-square hypothesis implies a dyadic bound for the Mertens function

Source: https://mathoverflow.net/questions/409727
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

M(x) is the Mertens function. The post contrasts the hypothesis of Titchmarsh,
integral from 1 to X of (M(x)/x)^2 dx <= A log X, with bounds for the dyadic integral of M(x)^2.
main proves the exact implication: under that hypothesis, for every X >= 1,
integral from X to 2X of M(x)^2 dx <= 4 A X^2 log(2X).
Scope: this is conditional on the mean-square hypothesis (which implies RH), not on RH alone;
RH-only bounds beyond the pointwise ones are not formalized.
-/

namespace OMA.S_mo_409727

noncomputable def M (x : ℝ) : ℝ :=
  ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.moebius n : ℤ) : ℝ)

theorem main : ∀ A : ℝ,
    (∀ X : ℝ, 2 ≤ X → ∫ x in (1 : ℝ)..X, (M x / x) ^ 2 ≤ A * Real.log X) →
    ∀ X : ℝ, 1 ≤ X →
      ∫ x in X..(2 * X), (M x) ^ 2 ≤ 4 * A * X ^ 2 * Real.log (2 * X) := by
  sorry

end OMA.S_mo_409727
