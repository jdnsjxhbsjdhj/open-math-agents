import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R1_H1_R1_H3_R1
import Mathlib

-- Reduction Firoozbakht.firoozbakht_conjecture_consequence.R2.H1.R1.H1.R1.H3.R1.H2.R1
-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R1_H1_R1_H3_R1.H2`
(Rosser 1941, Theorem 19, zero-counting bound on `[100, 3 * 10^12]`).

The range is split at `T = exp 21` (about `1.3 * 10^9`).
- `H1`: the Rosser bound on the bounded range `[100, exp 21]`.
- `H2`: the Trudgian bound (J. Number Theory 134 (2014), Corollary 1)
  `|N(T) - T/(2 pi) log (T/(2 pi e)) - 7/8| <= 0.112 log T + 0.278 log log T + 2.510 + 0.2/T`,
  needed only on `[exp 21, 3 * 10^12]`.

For `log T >= 21` we have `log log T >= 3`, and the Trudgian bound is smaller than
the Rosser bound, because `0.025 * 21 + 0.165 * 3 = 1.02 > 0.932`.
-/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R1_H1_R1_H3_R1_H2_R1

open Real

/-- Rosser bound on the bounded range `[100, exp 21]`. -/
def H1 : Prop :=
  ∀ T : ℝ, 100 ≤ T → T ≤ Real.exp 21 →
    |(∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ T then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) -
      (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) + 7 / 8)| <
      0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 1.588

/-- Trudgian (2014) zero-counting bound, on the range `[exp 21, 3 * 10^12]`. -/
def H2 : Prop :=
  ∀ T : ℝ, Real.exp 21 ≤ T → T ≤ (3 * 10 ^ 12 : ℝ) →
    |(∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ T then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) -
      (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8)| ≤
      0.112 * Real.log T + 0.278 * Real.log (Real.log T) + 2.510 + 0.2 / T

private lemma exp_three_le : Real.exp 3 ≤ 21 := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hp : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  rw [h3]
  have : Real.exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 := pow_le_pow_left₀ hp h1.le 3
  nlinarith

theorem main : H1 → H2 →
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 T hT100 hT3
  by_cases hT : T ≤ Real.exp 21
  · exact h1 T hT100 hT
  · have hTe : Real.exp 21 ≤ T := le_of_lt (lt_of_not_ge hT)
    have hb := h2 T hTe hT3
    have hTpos : 0 < T := by linarith
    have hL : 21 ≤ Real.log T := by
      have := Real.log_le_log (Real.exp_pos 21) hTe
      rwa [Real.log_exp] at this
    have hLL : 3 ≤ Real.log (Real.log T) := by
      have h3 : Real.exp 3 ≤ Real.log T := exp_three_le.trans hL
      have := Real.log_le_log (Real.exp_pos 3) h3
      rwa [Real.log_exp] at this
    have hT22 : 22 ≤ T := by
      have := Real.add_one_le_exp (21 : ℝ)
      linarith
    have h02 : 0.2 / T ≤ (1 / 100 : ℝ) := by
      rw [div_le_iff₀ hTpos]; norm_num; linarith
    have hpi : 0 < 2 * Real.pi := by positivity
    have hmain : T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8 =
        T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) + 7 / 8 := by
      have hdiv : T / (2 * Real.pi * Real.exp 1) = (T / (2 * Real.pi)) / Real.exp 1 := by
        rw [div_div]
      rw [hdiv, Real.log_div (div_pos hTpos hpi).ne' (Real.exp_pos 1).ne', Real.log_exp]
      ring
    rw [hmain] at hb
    refine lt_of_le_of_lt hb ?_
    norm_num at h02 ⊢
    linarith

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R1_H1_R1_H3_R1_H2_R1
