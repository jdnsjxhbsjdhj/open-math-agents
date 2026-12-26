import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Reduction R1 of RiemannHypothesis.lagarias_criterion.R1.H1.R1.H1.R1.H3.R1.H1.

Splits the unconditional bounded colossally abundant range `5040 < m`, `log m < 1000000`
at the extremal exponent cutoff `e = 23481914 / 10^12` (corresponding to largest prime `< 5003`
and `log m` up to approximately `5000`):
* `H1`: colossally abundant extremal integers `5040 < m` with `23481914 / 10^12 ≤ e ≤ 1 / 28`;
* `H2`: colossally abundant extremal integers `5040 < m` with `log m < 1000000` and `0 < e < 23481914 / 10^12`.
-/

namespace OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1_H3_R1_H1_R1

open Real
open scoped ArithmeticFunction.sigma

/-- Unconditional Robin inequality for colossally abundant extremal integers `5040 < m`
with exponent `23481914 / 10^12 ≤ e ≤ 1 / 28`. -/
def H1 : Prop :=
  ∀ m : ℕ, 5040 < m → 4 ≤ m.primeFactors.card →
    (∃ e : ℝ, (23481914 : ℝ) / 1000000000000 ≤ e ∧ e ≤ (1 : ℝ) / 28 ∧ ∀ k : ℕ, 0 < k →
      (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) →
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * log (log m)

/-- Unconditional Robin inequality for colossally abundant extremal integers `5040 < m`
with `log m < 1000000` and exponent `0 < e < 23481914 / 10^12`. -/
def H2 : Prop :=
  ∀ m : ℕ, 5040 < m → log (m : ℝ) < 1000000 → 4 ≤ m.primeFactors.card →
    (∃ e : ℝ, 0 < e ∧ e < (23481914 : ℝ) / 1000000000000 ∧ ∀ k : ℕ, 0 < k →
      (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) →
    (σ 1 m : ℝ) < exp eulerMascheroniConstant * m * log (log m)

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro hSmall hMed m hm hlog hcard ⟨e, he0, he28, hmax⟩
  by_cases hcut : (23481914 : ℝ) / 1000000000000 ≤ e
  · exact hSmall m hm hcard ⟨e, hcut, he28, hmax⟩
  · push Not at hcut
    exact hMed m hm hlog hcard ⟨e, he0, hcut, hmax⟩

end OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1_H3_R1_H1_R1
