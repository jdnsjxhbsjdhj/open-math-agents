import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of the absolutely convergent part `H2`: for `σ > 1`,
`1 = ζ(s) * L(μ, s)` and `‖L(μ, s)‖ ≤ ∑ n^(-σ) ≤ σ / (σ - 1)`, so
`log ‖ζ(σ + i T)‖ ≥ log (σ - 1) - log σ`. The integral of the right side over `[1, 2]`
is `-2 log 2 > -3/2`.
-/

namespace OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1_H2

open Complex Real Set MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma zeta_real_le {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, 1 / (n + 1 : ℝ) ^ σ) ≤ σ / (σ - 1) := by
  have h := ZetaAsymptotics.zeta_limit_aux1 hσ
  have hnn : 0 ≤ ZetaAsymptotics.termTSum σ :=
    tsum_nonneg (fun n => ZetaAsymptotics.term_nonneg (n + 1) σ)
  have h1 : (σ - 1) ≠ 0 := by linarith
  have e : σ / (σ - 1) = 1 / (σ - 1) + 1 := by field_simp; ring
  rw [e]
  nlinarith

lemma norm_moebius_LSeries_le {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries (fun n => (μ n : ℂ)) s‖ ≤ ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ s.re := by
  have hmu : Summable (fun n => ‖LSeries.term (fun n => (μ n : ℂ)) s n‖) :=
    (LSeriesSummable_moebius_iff.mpr hs).norm
  have hone : Summable (fun n => ‖LSeries.term (1 : ℕ → ℂ) s n‖) :=
    (LSeriesSummable_one_iff.mpr hs).norm
  have hle : ∀ n, ‖LSeries.term (fun n => (μ n : ℂ)) s n‖ ≤ ‖LSeries.term (1 : ℕ → ℂ) s n‖ := by
    intro n
    apply LSeries.norm_term_le
    simp only [Pi.one_apply, norm_one]
    have := abs_moebius_le_one (n := n)
    rw [Complex.norm_intCast]
    exact_mod_cast this
  calc ‖LSeries (fun n => (μ n : ℂ)) s‖
      ≤ ∑' n, ‖LSeries.term (fun n => (μ n : ℂ)) s n‖ := norm_tsum_le_tsum_norm hmu
    _ ≤ ∑' n, ‖LSeries.term (1 : ℕ → ℂ) s n‖ := Summable.tsum_le_tsum hle hmu hone
    _ = ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ s.re := by
      rw [hone.tsum_eq_zero_add]
      simp only [LSeries.norm_term_eq, if_pos, Nat.succ_ne_zero, if_false, zero_add]
      refine tsum_congr (fun n => ?_)
      simp only [Pi.one_apply, norm_one]
      push_cast
      ring

lemma norm_zeta_ge {s : ℂ} (hs : 1 < s.re) :
    (s.re - 1) / s.re ≤ ‖riemannZeta s‖ := by
  have h1 : riemannZeta s * LSeries (fun n => (μ n : ℂ)) s = 1 := by
    rw [← LSeries_one_eq_riemannZeta hs]
    exact LSeries_one_mul_Lseries_moebius hs
  have hn := congrArg (fun z : ℂ => ‖z‖) h1
  simp only [norm_mul, norm_one] at hn
  have hb := (norm_moebius_LSeries_le hs).trans (zeta_real_le hs)
  have hpos : 0 < s.re - 1 := by linarith
  have hσ : 0 < s.re := by linarith
  have hz : 0 ≤ ‖riemannZeta s‖ := norm_nonneg _
  have hm : ‖riemannZeta s‖ * ‖LSeries (fun n => (μ n : ℂ)) s‖ ≤
      ‖riemannZeta s‖ * (s.re / (s.re - 1)) := mul_le_mul_of_nonneg_left hb hz
  rw [hn, mul_div_assoc', le_div_iff₀ hpos] at hm
  rw [div_le_iff₀ hσ]
  linarith

lemma int_log_sub_one :
    IntervalIntegrable (fun σ : ℝ => Real.log (σ - 1)) volume (1 : ℝ) 2 := by
  have h := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).comp_sub_right 1
  norm_num at h
  exact h

lemma integral_g : (∫ σ in (1 : ℝ)..2, (Real.log (σ - 1) - Real.log σ)) = -2 * Real.log 2 := by
  rw [intervalIntegral.integral_sub int_log_sub_one intervalIntegral.intervalIntegrable_log']
  have hA : (∫ σ in (1 : ℝ)..2, Real.log (σ - 1)) = -1 := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => Real.log x) 1]
    norm_num [integral_log]
  have hB : (∫ σ in (1 : ℝ)..2, Real.log σ) = 2 * Real.log 2 - 1 := by
    rw [integral_log, Real.log_one]
    ring
  rw [hA, hB]
  ring

lemma key (T : ℝ) :
    -(3 / 2 : ℝ) ≤ ∫ σ in (1 : ℝ)..2, Real.log ‖riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ := by
  have hl2 := Real.log_two_lt_d9
  by_cases hint : IntervalIntegrable
      (fun σ : ℝ => Real.log ‖riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖) volume (1 : ℝ) 2
  · have hg : IntervalIntegrable (fun σ : ℝ => Real.log (σ - 1) - Real.log σ)
        volume (1 : ℝ) 2 := int_log_sub_one.sub intervalIntegral.intervalIntegrable_log'
    have hpt : ∀ σ ∈ Set.Ioo (1 : ℝ) 2, Real.log (σ - 1) - Real.log σ ≤
        Real.log ‖riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ := by
      intro σ hσ
      have hre : ((σ : ℂ) + (T : ℂ) * Complex.I).re = σ := by simp
      have hz := norm_zeta_ge (s := (σ : ℂ) + (T : ℂ) * Complex.I) (by rw [hre]; exact hσ.1)
      rw [hre] at hz
      have h0 : 0 < σ - 1 := by linarith [hσ.1]
      have h1 : 0 < σ := by linarith [hσ.1]
      have hpos : 0 < (σ - 1) / σ := div_pos h0 h1
      have hlog := Real.log_le_log hpos hz
      rw [Real.log_div h0.ne' h1.ne'] at hlog
      exact hlog
    have hmono := intervalIntegral.integral_mono_on_of_le_Ioo
      (f := fun σ : ℝ => Real.log (σ - 1) - Real.log σ)
      (g := fun σ : ℝ => Real.log ‖riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖)
      (by norm_num) hg hint hpt
    rw [integral_g] at hmono
    linarith
  · rw [intervalIntegral.integral_undef hint]
    norm_num

end OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1.H2 :=
  fun T _ => OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1_H2.key T
