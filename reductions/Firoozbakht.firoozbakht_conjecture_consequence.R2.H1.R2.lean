import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2
import Mathlib

-- Reduction Firoozbakht.firoozbakht_conjecture_consequence.R2.H1.R2
-- Credit: @bigdegenenergy

/-!
Reduction of `OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2.H1` into three one-sided
regimes using Mathlib's Costa-Pereira inequality (`Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi`):

1. `H1`: finite verified range `1772201 ≤ t ≤ 10000000`, `t - 10 * t / (Real.log t) ^ 3 ≤ Chebyshev.theta t`.
2. `H2`: bounded medium range `10000000 ≤ t ≤ Real.exp 20`, one-sided `t - 7 * t / (Real.log t) ^ 3 ≤ Chebyshev.psi t`.
3. `H3`: asymptotic range `Real.exp 20 ≤ t`, one-sided `t - 9 * t / (Real.log t) ^ 3 ≤ Chebyshev.psi t`.

We prove unconditionally from Mathlib that:
- for `10000000 ≤ t`, `Chebyshev.psi t - Chebyshev.theta t ≤ 3 * t / (Real.log t) ^ 3`, and
- for `Real.exp 20 ≤ t`, `Chebyshev.psi t - Chebyshev.theta t ≤ t / (Real.log t) ^ 3`.
-/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2

open Real

private lemma log4_lt : Real.log 4 < (1387 / 1000 : ℝ) := by
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [h4, Real.log_pow]
  have h2 := Real.log_two_lt_d9
  linarith

private lemma log_div_le_of_exp_one_le {a x : ℝ} (ha : Real.exp 1 ≤ a) (hax : a ≤ x) :
    Real.log x / x ≤ Real.log a / a := by
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have ha_pos : 0 < a := lt_of_lt_of_le he_pos ha
  have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hax
  have hloga : 1 ≤ Real.log a := (Real.le_log_iff_exp_le ha_pos).mpr ha
  let g : ℝ → ℝ := fun u => (Real.log a / a) * u - Real.log u
  have hcont : ContinuousOn g (Set.Ici a) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu
    exact ((continuousAt_const.mul continuousAt_id).sub (Real.continuousAt_log hu_pos.ne')).continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Set.Ici a)) := by
    intro u hu
    rw [interior_Ici] at hu
    have hu_pos : 0 < u := lt_trans ha_pos hu
    exact (((differentiableAt_const _).mul differentiableAt_id).sub (Real.differentiableAt_log hu_pos.ne')).differentiableWithinAt
  have hderiv : ∀ u ∈ interior (Set.Ici a), 0 ≤ deriv g u := by
    intro u hu
    rw [interior_Ici] at hu
    have hu_pos : 0 < u := lt_trans ha_pos hu
    have hd : HasDerivAt g (Real.log a / a - u⁻¹) u := by
      have h1 : HasDerivAt (fun z : ℝ => (Real.log a / a) * z) (Real.log a / a) u := by
        simpa using (hasDerivAt_id u).const_mul (Real.log a / a)
      exact h1.sub (Real.hasDerivAt_log hu_pos.ne')
    rw [hd.deriv]
    have hinv : u⁻¹ ≤ a⁻¹ := inv_anti₀ ha_pos (le_of_lt hu)
    have h1a : a⁻¹ ≤ Real.log a / a := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right hloga ha_pos.le
    linarith
  have hmono : MonotoneOn g (Set.Ici a) := monotoneOn_of_deriv_nonneg (convex_Ici a) hcont hdiff hderiv
  have hle : g a ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) hax hax
  have hga : g a = 0 := by
    dsimp [g]
    field_simp [ha_pos.ne']
    ring
  rw [hga] at hle
  dsimp [g] at hle
  rw [div_le_iff₀ hx_pos]
  linarith

private lemma exp_log_div_pow {t : ℝ} (ht : 0 < t) (k : ℕ) (hk : 0 < k) :
    (Real.exp (Real.log t / (k : ℝ))) ^ k = t := by
  rw [← Real.exp_nat_mul]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [mul_div_cancel₀ _ hk_ne, Real.exp_log ht]

private lemma rpow_inv_eq_exp {t : ℝ} (ht : 0 < t) {k : ℝ} :
    t ^ k⁻¹ = Real.exp (Real.log t / k) := by
  rw [Real.rpow_def_of_pos ht, div_eq_mul_inv]

private lemma psi_sub_theta_div_sqrt {t : ℝ} (ht : 10000000 ≤ t) :
    Chebyshev.psi t - Chebyshev.theta t ≤
      (1387 / 1000 : ℝ) * Real.sqrt t +
      Real.sqrt (Real.sqrt t) * Real.log t +
      (5387 / 1000 : ℝ) * (t ^ (3 : ℝ)⁻¹ + t ^ (5 : ℝ)⁻¹) := by
  have ht0 : 0 ≤ t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi t
  have hhalf_eq : t ^ (2 : ℝ)⁻¹ = Real.sqrt t := by
    rw [Real.sqrt_eq_rpow, one_div]
  rw [hhalf_eq] at hcp
  have hsqrt1 : 1 ≤ Real.sqrt t := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ht1
  have hpsi2 := Chebyshev.psi_le hsqrt1
  have hpsi3 := Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg ht0 (3 : ℝ)⁻¹)
  have hpsi5 := Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg ht0 (5 : ℝ)⁻¹)
  have hlog4 := log4_lt
  have hlog_sqrt : Real.log (Real.sqrt t) = Real.log t / 2 := Real.log_sqrt ht0
  have h1 : Real.log 4 * Real.sqrt t ≤ (1387 / 1000 : ℝ) * Real.sqrt t :=
    mul_le_mul_of_nonneg_right hlog4.le (Real.sqrt_nonneg t)
  have h2 : 2 * Real.sqrt (Real.sqrt t) * Real.log (Real.sqrt t) =
      Real.sqrt (Real.sqrt t) * Real.log t := by
    rw [hlog_sqrt]; ring
  have hconst : Real.log 4 + 4 ≤ (5387 / 1000 : ℝ) := by linarith
  have h3 : Chebyshev.psi (t ^ (3 : ℝ)⁻¹) ≤ (5387 / 1000 : ℝ) * t ^ (3 : ℝ)⁻¹ :=
    hpsi3.trans (mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg ht0 _))
  have h5 : Chebyshev.psi (t ^ (5 : ℝ)⁻¹) ≤ (5387 / 1000 : ℝ) * t ^ (5 : ℝ)⁻¹ :=
    hpsi5.trans (mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg ht0 _))
  linarith

private lemma log_146_div_10_lt : Real.log (146 / 10 : ℝ) < (2686 / 1000 : ℝ) := by
  have hpos : (0 : ℝ) < (146 / 10 : ℝ) / 16 := by norm_num
  have hsub := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_div (by norm_num) (by norm_num)] at hsub
  have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have h2 := Real.log_two_lt_d9
  linarith

private lemma log_56_lt : Real.log (56 : ℝ) < (4034 / 1000 : ℝ) := by
  have hpos : (0 : ℝ) < (56 : ℝ) / 64 := by norm_num
  have hsub := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_div (by norm_num) (by norm_num)] at hsub
  have h64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
    norm_num
  have h2 := Real.log_two_lt_d9
  linarith

private theorem psi_sub_theta_le_three {t : ℝ} (ht : 10000000 ≤ t) :
    Chebyshev.psi t - Chebyshev.theta t ≤ 3 * t / (Real.log t) ^ 3 := by
  have ht_pos : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  set v := Real.exp (Real.log t / 6)
  have hv_pos : 0 < v := Real.exp_pos _
  have hv6 : v ^ 6 = t := exp_log_div_pow ht_pos 6 (by decide)
  have hv3 : v ^ 3 = Real.sqrt t := by
    have hsq : (v ^ 3) ^ 2 = t := by calc (v ^ 3) ^ 2 = v ^ 6 := by ring
      _ = t := hv6
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hv_ge : (146 / 10 : ℝ) ≤ v := by
    by_contra hlt
    push Not at hlt
    have hp6 : v ^ 6 < (146 / 10 : ℝ) ^ 6 := pow_lt_pow_left₀ hlt hv_pos.le (by decide)
    rw [hv6] at hp6
    norm_num at hp6
    linarith
  have he_lt_146 : Real.exp 1 ≤ (146 / 10 : ℝ) := by
    have := Real.exp_one_lt_d9; linarith
  have hlogv_div : Real.log v / v ≤ Real.log (146 / 10 : ℝ) / (146 / 10 : ℝ) :=
    log_div_le_of_exp_one_le he_lt_146 hv_ge
  have hlogv_eq : Real.log v = Real.log t / 6 := Real.log_exp _
  rw [hlogv_eq] at hlogv_div
  have hlogt_le_v : Real.log t ≤ (1104 / 1000 : ℝ) * v := by
    have h1 : Real.log t / (6 * v) ≤ (2686 / 1000 : ℝ) / (146 / 10 : ℝ) := by
      have := log_146_div_10_lt
      have hd : Real.log (146 / 10 : ℝ) / (146 / 10 : ℝ) ≤ (2686 / 1000 : ℝ) / (146 / 10 : ℝ) :=
        div_le_div_of_nonneg_right this.le (by norm_num)
      calc Real.log t / (6 * v) = (Real.log t / 6) / v := by ring
        _ ≤ Real.log (146 / 10 : ℝ) / (146 / 10 : ℝ) := hlogv_div
        _ ≤ (2686 / 1000 : ℝ) / (146 / 10 : ℝ) := hd
    have h2 : (2686 / 1000 : ℝ) / (146 / 10 : ℝ) * 6 ≤ (1104 / 1000 : ℝ) := by norm_num
    have h6v : 0 < 6 * v := by positivity
    have h3 : Real.log t ≤ ((2686 / 1000 : ℝ) / (146 / 10 : ℝ)) * (6 * v) :=
      (div_le_iff₀ h6v).mp h1
    nlinarith
  have hlog3_le : (Real.log t) ^ 3 ≤ (1346 / 1000 : ℝ) * Real.sqrt t := by
    have hcb : (Real.log t) ^ 3 ≤ ((1104 / 1000 : ℝ) * v) ^ 3 :=
      pow_le_pow_left₀ hlog_pos.le hlogt_le_v 3
    have hc : (1104 / 1000 : ℝ) ^ 3 ≤ (1346 / 1000 : ℝ) := by norm_num
    calc (Real.log t) ^ 3 ≤ (1104 / 1000 : ℝ) ^ 3 * v ^ 3 := by linarith [show ((1104 / 1000 : ℝ) * v) ^ 3 = (1104 / 1000 : ℝ) ^ 3 * v ^ 3 by ring]
      _ = (1104 / 1000 : ℝ) ^ 3 * Real.sqrt t := by rw [hv3]
      _ ≤ (1346 / 1000 : ℝ) * Real.sqrt t := mul_le_mul_of_nonneg_right hc hsqrt_pos.le
  set w := Real.exp (Real.log t / 4)
  have hw_pos : 0 < w := Real.exp_pos _
  have hw4 : w ^ 4 = t := exp_log_div_pow ht_pos 4 (by decide)
  have hw2 : w ^ 2 = Real.sqrt t := by
    have hsq : (w ^ 2) ^ 2 = t := by calc (w ^ 2) ^ 2 = w ^ 4 := by ring
      _ = t := hw4
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hw_eq : w = Real.sqrt (Real.sqrt t) := by
    rw [← hw2, Real.sqrt_sq hw_pos.le]
  have hw_ge : (56 : ℝ) ≤ w := by
    by_contra hlt
    push Not at hlt
    have hp4 : w ^ 4 < (56 : ℝ) ^ 4 := pow_lt_pow_left₀ hlt hw_pos.le (by decide)
    rw [hw4] at hp4
    norm_num at hp4
    linarith
  have he_lt_56 : Real.exp 1 ≤ (56 : ℝ) := by
    have := Real.exp_one_lt_d9; linarith
  have hlogw_div : Real.log w / w ≤ Real.log (56 : ℝ) / 56 :=
    log_div_le_of_exp_one_le he_lt_56 hw_ge
  have hlogw_eq : Real.log w = Real.log t / 4 := Real.log_exp _
  rw [hlogw_eq] at hlogw_div
  have hrem2 : Real.sqrt (Real.sqrt t) * Real.log t ≤ (289 / 1000 : ℝ) * Real.sqrt t := by
    rw [← hw_eq, ← hw2]
    have h1 : Real.log t / (4 * w) ≤ (4034 / 1000 : ℝ) / 56 := by
      have := log_56_lt
      calc Real.log t / (4 * w) = (Real.log t / 4) / w := by ring
        _ ≤ Real.log (56 : ℝ) / 56 := hlogw_div
        _ ≤ (4034 / 1000 : ℝ) / 56 := div_le_div_of_nonneg_right this.le (by norm_num)
    have h4w : 0 < 4 * w := by positivity
    have hlogt_w : Real.log t ≤ (289 / 1000 : ℝ) * w := by
      have h2 := (div_le_iff₀ h4w).mp h1
      have h3 : (4034 / 1000 : ℝ) / 56 * 4 ≤ (289 / 1000 : ℝ) := by norm_num
      nlinarith
    calc w * Real.log t ≤ w * ((289 / 1000 : ℝ) * w) := mul_le_mul_of_nonneg_left hlogt_w hw_pos.le
      _ = (289 / 1000 : ℝ) * w ^ 2 := by ring
  have ht3_le : t ^ (3 : ℝ)⁻¹ ≤ (10 / 146 : ℝ) * Real.sqrt t := by
    have h3eq : t ^ (3 : ℝ)⁻¹ = v ^ 2 := by
      rw [rpow_inv_eq_exp ht_pos]
      dsimp [v]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    rw [h3eq, ← hv3]
    have hmul : (146 / 10 : ℝ) * v ^ 2 ≤ v * v ^ 2 :=
      mul_le_mul_of_nonneg_right hv_ge (by positivity)
    calc v ^ 2 = (10 / 146 : ℝ) * ((146 / 10 : ℝ) * v ^ 2) := by ring
      _ ≤ (10 / 146 : ℝ) * (v * v ^ 2) := mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = (10 / 146 : ℝ) * v ^ 3 := by ring
  have ht5_le : t ^ (5 : ℝ)⁻¹ ≤ (1 / 100 : ℝ) * Real.sqrt t := by
    have h5nn : 0 ≤ t ^ (5 : ℝ)⁻¹ := Real.rpow_nonneg ht_pos.le _
    by_contra hlt
    push Not at hlt
    have hp10 : ((1 / 100 : ℝ) * Real.sqrt t) ^ 10 < (t ^ (5 : ℝ)⁻¹) ^ 10 :=
      pow_lt_pow_left₀ hlt (by positivity) (by decide)
    have hr : (t ^ (5 : ℝ)⁻¹) ^ 10 = t ^ 2 := by
      rw [← Real.rpow_natCast (t ^ (5 : ℝ)⁻¹) 10, ← Real.rpow_mul ht_pos.le]
      norm_num
    have hl : ((1 / 100 : ℝ) * Real.sqrt t) ^ 10 = (1 / 100 : ℝ) ^ 10 * t ^ 5 := by
      rw [mul_pow, show (Real.sqrt t) ^ 10 = (Real.sqrt t ^ 2) ^ 5 by ring, Real.sq_sqrt ht_pos.le]
    rw [hr, hl] at hp10
    have ht3 : (10000000 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht 3
    have ht2_pos : 0 < t ^ 2 := by positivity
    have h5 : (10000000 : ℝ) ^ 3 * t ^ 2 ≤ t ^ 5 := by
      calc (10000000 : ℝ) ^ 3 * t ^ 2 ≤ t ^ 3 * t ^ 2 := mul_le_mul_of_nonneg_right ht3 ht2_pos.le
        _ = t ^ 5 := by ring
    have hc : (1 / 100 : ℝ) ^ 10 * (10000000 : ℝ) ^ 3 = 10 := by norm_num
    nlinarith
  have hbase := psi_sub_theta_div_sqrt ht
  have hcomb : Chebyshev.psi t - Chebyshev.theta t ≤ (210 / 100 : ℝ) * Real.sqrt t := by
    have hc : (1387 / 1000 : ℝ) + (289 / 1000 : ℝ) +
        (5387 / 1000 : ℝ) * ((10 / 146 : ℝ) + (1 / 100 : ℝ)) ≤ (210 / 100 : ℝ) := by norm_num
    have hsum : (5387 / 1000 : ℝ) * (t ^ (3 : ℝ)⁻¹ + t ^ (5 : ℝ)⁻¹) ≤
        (5387 / 1000 : ℝ) * (((10 / 146 : ℝ) + (1 / 100 : ℝ)) * Real.sqrt t) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      linarith
    nlinarith [hsqrt_pos]
  have hlog3_pos : 0 < (Real.log t) ^ 3 := pow_pos hlog_pos 3
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
  rw [le_div_iff₀ hlog3_pos]
  calc (Chebyshev.psi t - Chebyshev.theta t) * (Real.log t) ^ 3
      ≤ ((210 / 100 : ℝ) * Real.sqrt t) * ((1346 / 1000 : ℝ) * Real.sqrt t) :=
        mul_le_mul hcomb hlog3_le hlog3_pos.le (by positivity)
    _ = ((210 / 100 : ℝ) * (1346 / 1000 : ℝ)) * (Real.sqrt t * Real.sqrt t) := by ring
    _ = ((210 / 100 : ℝ) * (1346 / 1000 : ℝ)) * t := by rw [hsq]
    _ ≤ 3 * t := by nlinarith

private lemma exp_20_ge : (10000000 : ℝ) ≤ Real.exp 20 := by
  have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have h20 : Real.exp 20 = (Real.exp 1) ^ 20 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h20]
  have hpow : (27 / 10 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 :=
    pow_le_pow_left₀ (by norm_num) he 20
  norm_num at hpow
  linarith

private theorem psi_sub_theta_le_one {t : ℝ} (ht : Real.exp 20 ≤ t) :
    Chebyshev.psi t - Chebyshev.theta t ≤ t / (Real.log t) ^ 3 := by
  have ht10 : (10000000 : ℝ) ≤ t := exp_20_ge.trans ht
  have ht_pos : 0 < t := by linarith
  have hlog_ge : (20 : ℝ) ≤ Real.log t := (Real.le_log_iff_exp_le ht_pos).mpr ht
  have hlog_pos : 0 < Real.log t := by linarith
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have he_gt : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  set v := Real.exp (Real.log t / 6)
  have hv_pos : 0 < v := Real.exp_pos _
  have hv6 : v ^ 6 = t := exp_log_div_pow ht_pos 6 (by decide)
  have hv3 : v ^ 3 = Real.sqrt t := by
    have hsq : (v ^ 3) ^ 2 = t := by calc (v ^ 3) ^ 2 = v ^ 6 := by ring
      _ = t := hv6
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hv_ge_exp : Real.exp (10 / 3 : ℝ) ≤ v := by
    apply Real.exp_le_exp.mpr
    linarith
  have hexp103_ge : (28 : ℝ) ≤ Real.exp (10 / 3 : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hp3 : (Real.exp (10 / 3 : ℝ)) ^ 3 < (28 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by decide)
    have h10 : (Real.exp (10 / 3 : ℝ)) ^ 3 = (Real.exp 1) ^ 10 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
    rw [h10] at hp3
    have hpow : (2718 / 1000 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 :=
      pow_le_pow_left₀ (by norm_num) he_gt 10
    norm_num at hpow hp3
    linarith
  have hv_ge : (28 : ℝ) ≤ v := hexp103_ge.trans hv_ge_exp
  have he_le_exp103 : Real.exp 1 ≤ Real.exp (10 / 3 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
  have hlogv_div : Real.log v / v ≤ Real.log (Real.exp (10 / 3 : ℝ)) / Real.exp (10 / 3 : ℝ) :=
    log_div_le_of_exp_one_le he_le_exp103 hv_ge_exp
  rw [Real.log_exp, Real.log_exp] at hlogv_div
  have hlogt_le_v : Real.log t ≤ (5 / 7 : ℝ) * v := by
    have h1 : (Real.log t / 6) / v ≤ (10 / 3 : ℝ) / 28 :=
      hlogv_div.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hexp103_ge)
    have h2 : Real.log t / (6 * v) ≤ (10 / 3 : ℝ) / 28 := by
      simpa [div_div] using h1
    have h6v : 0 < 6 * v := by positivity
    have h3 := (div_le_iff₀ h6v).mp h2
    linarith
  have hlog3_le : (Real.log t) ^ 3 ≤ (125 / 343 : ℝ) * Real.sqrt t := by
    have hcb : (Real.log t) ^ 3 ≤ ((5 / 7 : ℝ) * v) ^ 3 :=
      pow_le_pow_left₀ hlog_pos.le hlogt_le_v 3
    calc (Real.log t) ^ 3 ≤ (125 / 343 : ℝ) * v ^ 3 := by
          linarith [show ((5 / 7 : ℝ) * v) ^ 3 = (125 / 343 : ℝ) * v ^ 3 by ring]
      _ = (125 / 343 : ℝ) * Real.sqrt t := by rw [hv3]
  set w := Real.exp (Real.log t / 4)
  have hw_pos : 0 < w := Real.exp_pos _
  have hw4 : w ^ 4 = t := exp_log_div_pow ht_pos 4 (by decide)
  have hw2 : w ^ 2 = Real.sqrt t := by
    have hsq : (w ^ 2) ^ 2 = t := by calc (w ^ 2) ^ 2 = w ^ 4 := by ring
      _ = t := hw4
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hw_eq : w = Real.sqrt (Real.sqrt t) := by
    rw [← hw2, Real.sqrt_sq hw_pos.le]
  have hw_ge_exp : Real.exp 5 ≤ w := Real.exp_le_exp.mpr (by linarith)
  have hexp5_ge : (148 : ℝ) ≤ Real.exp 5 := by
    have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h5]
    have hpow : (2718 / 1000 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 :=
      pow_le_pow_left₀ (by norm_num) he_gt 5
    norm_num at hpow
    linarith
  have hlogw_div : Real.log w / w ≤ Real.log (Real.exp 5) / Real.exp 5 :=
    log_div_le_of_exp_one_le (Real.exp_le_exp.mpr (by norm_num)) hw_ge_exp
  rw [Real.log_exp, Real.log_exp] at hlogw_div
  have hrem2 : Real.sqrt (Real.sqrt t) * Real.log t ≤ (5 / 37 : ℝ) * Real.sqrt t := by
    rw [← hw_eq, ← hw2]
    have h1 : (Real.log t / 4) / w ≤ 5 / (148 : ℝ) :=
      hlogw_div.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hexp5_ge)
    have h2 : Real.log t / (4 * w) ≤ 5 / (148 : ℝ) := by simpa [div_div] using h1
    have h4w : 0 < 4 * w := by positivity
    have hlogt_w : Real.log t ≤ (5 / 37 : ℝ) * w := by
      have h3 := (div_le_iff₀ h4w).mp h2
      linarith
    calc w * Real.log t ≤ w * ((5 / 37 : ℝ) * w) := mul_le_mul_of_nonneg_left hlogt_w hw_pos.le
      _ = (5 / 37 : ℝ) * w ^ 2 := by ring
  have ht3_le : t ^ (3 : ℝ)⁻¹ ≤ (1 / 28 : ℝ) * Real.sqrt t := by
    have h3eq : t ^ (3 : ℝ)⁻¹ = v ^ 2 := by
      rw [rpow_inv_eq_exp ht_pos]
      dsimp [v]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    rw [h3eq, ← hv3]
    have hmul : (28 : ℝ) * v ^ 2 ≤ v * v ^ 2 := mul_le_mul_of_nonneg_right hv_ge (by positivity)
    calc v ^ 2 = (1 / 28 : ℝ) * ((28 : ℝ) * v ^ 2) := by ring
      _ ≤ (1 / 28 : ℝ) * (v * v ^ 2) := mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = (1 / 28 : ℝ) * v ^ 3 := by ring
  have ht5_le : t ^ (5 : ℝ)⁻¹ ≤ (1 / 28 : ℝ) * Real.sqrt t :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans ht3_le
  have hbase := psi_sub_theta_div_sqrt ht10
  have hcomb : Chebyshev.psi t - Chebyshev.theta t ≤ (2 : ℝ) * Real.sqrt t := by
    have hc : (1387 / 1000 : ℝ) + (5 / 37 : ℝ) +
        (5387 / 1000 : ℝ) * ((1 / 28 : ℝ) + (1 / 28 : ℝ)) ≤ (2 : ℝ) := by norm_num
    have hsum : (5387 / 1000 : ℝ) * (t ^ (3 : ℝ)⁻¹ + t ^ (5 : ℝ)⁻¹) ≤
        (5387 / 1000 : ℝ) * (((1 / 28 : ℝ) + (1 / 28 : ℝ)) * Real.sqrt t) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      linarith
    nlinarith [hsqrt_pos]
  have hlog3_pos : 0 < (Real.log t) ^ 3 := pow_pos hlog_pos 3
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
  rw [le_div_iff₀ hlog3_pos]
  calc (Chebyshev.psi t - Chebyshev.theta t) * (Real.log t) ^ 3
      ≤ ((2 : ℝ) * Real.sqrt t) * ((125 / 343 : ℝ) * Real.sqrt t) :=
        mul_le_mul hcomb hlog3_le hlog3_pos.le (by positivity)
    _ = ((2 : ℝ) * (125 / 343 : ℝ)) * (Real.sqrt t * Real.sqrt t) := by ring
    _ = ((2 : ℝ) * (125 / 343 : ℝ)) * t := by rw [hsq]
    _ ≤ t := by nlinarith

/-- Finite verified lower bound on Chebyshev's theta function on `[1772201, 10000000]`. -/
def H1 : Prop :=
  ∀ t : ℝ, 1772201 ≤ t → t ≤ 10000000 →
    t - 10 * t / (Real.log t) ^ 3 ≤ Chebyshev.theta t

/-- One-sided lower bound on Chebyshev's psi function on `[10000000, exp 20]`. -/
def H2 : Prop :=
  ∀ t : ℝ, 10000000 ≤ t → t ≤ Real.exp 20 →
    t - 7 * t / (Real.log t) ^ 3 ≤ Chebyshev.psi t

/-- One-sided asymptotic lower bound on Chebyshev's psi function for `t ≥ exp 20`. -/
def H3 : Prop :=
  ∀ t : ℝ, Real.exp 20 ≤ t →
    t - 9 * t / (Real.log t) ^ 3 ≤ Chebyshev.psi t

theorem main : H1 → H2 → H3 → OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2.H1 := by
  intro h1 h2 h3 t ht
  rcases le_total t 10000000 with hle10 | hge10
  · exact h1 t ht hle10
  · rcases le_total t (Real.exp 20) with hle20 | hge20
    · have hpsi := h2 t hge10 hle20
      have hdiff := psi_sub_theta_le_three hge10
      have hcomb : 10 * t / (Real.log t) ^ 3 =
          7 * t / (Real.log t) ^ 3 + 3 * t / (Real.log t) ^ 3 := by ring
      linarith
    · have hpsi := h3 t hge20
      have hdiff := psi_sub_theta_le_one hge20
      have hcomb : 10 * t / (Real.log t) ^ 3 =
          9 * t / (Real.log t) ^ 3 + t / (Real.log t) ^ 3 := by ring
      linarith

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2
