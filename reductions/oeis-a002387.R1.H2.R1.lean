import OMAReductions.R_oeis_a002387_R1
import Mathlib

namespace OMA.R_oeis_a002387_R1_H2_R1

open Real

/-- Rational upper envelope on `(k + 1/2) * exp(1 / (24 * k^2))` for all `k > 0`. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k →
    ((k : ℝ) + 1 / 2) * exp (1 / (24 * (k : ℝ) ^ 2)) ≤
      (k : ℝ) + 1 / 2 + ((k : ℝ) + 1 / 2) / (24 * (k : ℝ) ^ 2 - 1)

/-- Narrow Diophantine boundary strip of width `(k + 1/2) / (24 * k^2 - 1)` above `k + 1/2`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 < n → 0 < k →
    (k : ℝ) + 1 / 2 ≤ exp ((n : ℝ) - eulerMascheroniConstant) →
    exp ((n : ℝ) - eulerMascheroniConstant) <
      (k : ℝ) + 1 / 2 + ((k : ℝ) + 1 / 2) / (24 * (k : ℝ) ^ 2 - 1) →
    log ((k : ℝ) + 1 / 2) + eulerMascheroniConstant + 1 / (24 * (k : ℝ) ^ 2) ≤ (n : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a002387_R1.H2 := by
  intro h1 h2 n k hn hk hlo _
  by_cases hstrip :
      exp ((n : ℝ) - eulerMascheroniConstant) <
        (k : ℝ) + 1 / 2 + ((k : ℝ) + 1 / 2) / (24 * (k : ℝ) ^ 2 - 1)
  · exact h2 n k hn hk hlo hstrip
  · push_neg at hstrip
    have hexp_le :
        ((k : ℝ) + 1 / 2) * exp (1 / (24 * (k : ℝ) ^ 2)) ≤
          exp ((n : ℝ) - eulerMascheroniConstant) :=
      (h1 k hk).trans hstrip
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
    have hrew :
        exp (log ((k : ℝ) + 1 / 2) + 1 / (24 * (k : ℝ) ^ 2)) =
          ((k : ℝ) + 1 / 2) * exp (1 / (24 * (k : ℝ) ^ 2)) := by
      rw [exp_add, exp_log hkpos]
    rw [← hrew, exp_le_exp] at hexp_le
    linarith

end OMA.R_oeis_a002387_R1_H2_R1
