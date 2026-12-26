import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Reduction R1 of `RiemannHypothesis.lagarias_criterion.R1.H1.R1.H1.R1.H4.R1.H1.R1.H3`

Splits `t - θ(t) = (t - ψ(t)) + (ψ(t) - θ(t))` in the first weighted Chebyshev tail integral on
`(H, ∞)` for `exp 30 < H`:
* `H1`: Prime-power difference tail `∫_{Ioi H} K₁(t) (ψ(t) - θ(t)) ≤ (21/10) H^(-1/2) (log H)⁻¹`.
* `H2`: Explicit-formula `t - ψ(t)` tail `∫_{Ioi H} K₁(t) (t - ψ(t)) < (4/25) H^(-1/2) (log H)⁻¹`
  together with `Ioi H` integrability under RH.
-/

namespace OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1

open Real MeasureTheory Set

/-- Upper bound for the weighted `ψ(t) - θ(t)` prime-power tail on `(H, ∞)` under RH. -/
def H1 : Prop := RiemannHypothesis → ∀ H : ℝ, exp 30 < H →
  (∫ t in Set.Ioi H, ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * (Chebyshev.psi t - Chebyshev.theta t)) ≤
    (21 / 10 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (log H)⁻¹)

/-- Integrability and upper bound for the weighted `t - ψ(t)` explicit-formula tail on `(H, ∞)` under RH. -/
def H2 : Prop := RiemannHypothesis → ∀ H : ℝ, exp 30 < H →
  IntegrableOn (fun t : ℝ => ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * (t - Chebyshev.psi t)) (Set.Ioi H) ∧
  (∫ t in Set.Ioi H, ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * (t - Chebyshev.psi t)) <
    (4 / 25 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (log H)⁻¹)

section Helpers

private lemma integrableOn_psi_sub_theta_weight {H : ℝ} (hH : exp 30 < H) :
    IntegrableOn
      (fun t : ℝ => ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * (Chebyshev.psi t - Chebyshev.theta t))
      (Set.Ioi H) := by
  have hHpos : 0 < H := (exp_pos 30).trans hH
  have hbound := integrableOn_Ioi_rpow_of_lt (a := -(3 / 2 : ℝ)) (by norm_num) (c := H) hHpos
  have hC : 0 ≤ 6 * (log 4 + 4) := by positivity
  refine (hbound.const_mul (6 * (log 4 + 4))).mono' ?_ ?_
  · have hmeas : Measurable
        (fun t : ℝ => ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * (Chebyshev.psi t - Chebyshev.theta t)) := by
      have h1 := Chebyshev.psi_mono.measurable
      have h2 := Chebyshev.theta_mono.measurable
      fun_prop
    exact hmeas.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htH : H < t := ht
    have ht1 : 1 < t := by
      have := Real.add_one_le_exp (30 : ℝ)
      linarith
    have ht0 : 0 < t := by linarith
    have hl : 1 ≤ log t := by
      rw [Real.le_log_iff_exp_le ht0]
      have h1 : exp 1 ≤ exp 30 := exp_le_exp.mpr (by norm_num)
      linarith
    have hK0 : 0 ≤ (log t + 1) / (t ^ 2 * (log t) ^ 2) := by positivity
    have hK_le : (log t + 1) / (t ^ 2 * (log t) ^ 2) ≤ 2 / t ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (show 0 ≤ t ^ 2 by positivity)
        (show 0 ≤ 2 * (log t) ^ 2 - (log t + 1) by nlinarith [sq_nonneg (log t - 1)])]
    have hdiff0 : 0 ≤ Chebyshev.psi t - Chebyshev.theta t := sub_nonneg.mpr (Chebyshev.theta_le_psi t)
    have hdiff_le : Chebyshev.psi t - Chebyshev.theta t ≤ 3 * (log 4 + 4) * t ^ (1 / 2 : ℝ) := by
      have h1 := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi t
      have hp2 := Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg ht0.le (1 / 2 : ℝ))
      have hp3 := Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg ht0.le (1 / 3 : ℝ))
      have hp5 := Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg ht0.le (1 / 5 : ℝ))
      have hr3 : t ^ (1 / 3 : ℝ) ≤ t ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht1.le (by norm_num)
      have hr5 : t ^ (1 / 5 : ℝ) ≤ t ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht1.le (by norm_num)
      have hconst : 0 ≤ log 4 + 4 := by positivity
      norm_num at h1
      nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK0 hdiff0)]
    have hpow : (2 / t ^ 2) * (3 * (log 4 + 4) * t ^ (1 / 2 : ℝ)) =
        6 * (log 4 + 4) * t ^ (-(3 / 2 : ℝ)) := by
      have hr : t ^ (1 / 2 : ℝ) / t ^ 2 = t ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_sub ht0]
        norm_num
      calc (2 / t ^ 2) * (3 * (log 4 + 4) * t ^ (1 / 2 : ℝ))
          = 6 * (log 4 + 4) * (t ^ (1 / 2 : ℝ) / t ^ 2) := by ring
        _ = 6 * (log 4 + 4) * t ^ (-(3 / 2 : ℝ)) := by rw [hr]
    calc ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * (Chebyshev.psi t - Chebyshev.theta t)
        ≤ (2 / t ^ 2) * (3 * (log 4 + 4) * t ^ (1 / 2 : ℝ)) :=
          mul_le_mul hK_le hdiff_le hdiff0 (by positivity)
      _ = 6 * (log 4 + 4) * t ^ (-(3 / 2 : ℝ)) := hpow

end Helpers

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro h1 h2 rh H hH
  obtain ⟨hint_psi, hbd_psi⟩ := h2 rh H hH
  have hint_diff := integrableOn_psi_sub_theta_weight hH
  have hbd_diff := h1 rh H hH
  have heq : (∫ t in Set.Ioi H, ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * (t - Chebyshev.theta t)) =
      (∫ t in Set.Ioi H, ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * (t - Chebyshev.psi t)) +
      (∫ t in Set.Ioi H, ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * (Chebyshev.psi t - Chebyshev.theta t)) := by
    rw [← integral_add hint_psi hint_diff]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    ring
  rw [heq]
  linarith

end OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
