import OMAStatements.S_mo_344437
import Mathlib

namespace OMA_Helpers
open Filter Topology OMA.S_mo_344437

lemma summ {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-Real.pi * a * (n : ℝ) ^ 2)) := by
  have h := ((summable_jacobiTheta₂_term_iff 0 (Complex.I * a)).mpr (by simpa using ha)).norm
  refine h.congr fun n => ?_
  rw [norm_jacobiTheta₂_term]
  congr 1
  simp
  ring

lemma theta_inv {a : ℝ} (ha : 0 < a) : theta a = 1 / √a * theta (1 / a) := by
  unfold theta
  rw [Real.tsum_exp_neg_mul_int_sq ha, Real.sqrt_eq_rpow]
  congr 1
  refine tsum_congr fun n => ?_
  congr 1
  ring

lemma theta_lim : Tendsto theta atTop (𝓝 1) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := (atTop : Filter ℝ))
    (f := fun (a : ℝ) (n : ℤ) => Real.exp (-Real.pi * a * (n : ℝ) ^ 2))
    (g := fun n : ℤ => if n = 0 then (1 : ℝ) else 0) (summ one_pos) ?_ ?_
  · rw [tsum_ite_eq] at h
    exact h
  · intro n
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, if_false]
      have hc : 0 < Real.pi * (n : ℝ) ^ 2 := by positivity
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
      refine this.congr fun a => ?_
      simp only [Function.comp, id]
      congr 1
      ring
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha n
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    have hc : 0 ≤ Real.pi * (n : ℝ) ^ 2 := by positivity
    nlinarith

lemma sqrt_norm_sq (z : ℂ) : ‖Complex.sqrt z‖ ^ 2 = ‖z‖ := by
  rw [← norm_pow]
  congr 1
  simp [Complex.sqrt]

lemma eta_inv {t : ℝ} (ht : 0 < t) :
    ‖ModularForm.eta (Complex.I * ((1 / t : ℝ) : ℂ))‖ ^ 2
      = t * ‖ModularForm.eta (Complex.I * t)‖ ^ 2 := by
  have h := ModularForm.eta_comp_eq_csqrt_I_inv
    (show Complex.I * (t : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet by
      simpa [UpperHalfPlane.upperHalfPlaneSet] using ht)
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have e : -1 / (Complex.I * (t : ℂ)) = Complex.I * ((1 / t : ℝ) : ℂ) := by
    push_cast
    field_simp
    simp
  simp only [Function.comp, e, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at h
  rw [h, norm_mul, norm_mul, mul_pow, mul_pow, sqrt_norm_sq, norm_inv, inv_pow, sqrt_norm_sq]
  simp [abs_of_pos ht]

lemma P_lim : Tendsto (fun t : ℝ => ‖∏' n : ℕ, (1 - ModularForm.eta_q n (Complex.I * t))‖)
    atTop (𝓝 1) := by
  have htprod : Tendsto (fun q : ℂ ↦ ∏' (n : ℕ), (1 - q ^ (n + 1))) (𝓝 0) (𝓝 1) := by
    have h := (ModularForm.differentiableOn_tprod_one_sub_pow.differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).continuousAt.tendsto
    simpa using h
  have hq : Tendsto (fun t : ℝ => Function.Periodic.qParam 1 (Complex.I * t)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop Real.two_pi_pos)
    refine this.congr fun a => ?_
    simp [Function.Periodic.norm_qParam]
  simpa using (htprod.comp hq).norm

lemma Z_lim {R : ℝ} (hR : 0 < R) :
    Tendsto (fun t => Z R t * Real.exp (-(2 * Real.pi * t * 1 / 12))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ => theta (2 * t / R ^ 2)) atTop (𝓝 1) := by
    refine theta_lim.comp ((tendsto_id.const_mul_atTop (show 0 < 2 / R ^ 2 by positivity)).congr
      fun t => ?_)
    simp only [id]; ring
  have h2 : Tendsto (fun t : ℝ => theta (t * R ^ 2 / 2)) atTop (𝓝 1) := by
    refine theta_lim.comp ((tendsto_id.const_mul_atTop (show 0 < R ^ 2 / 2 by positivity)).congr
      fun t => ?_)
    simp only [id]; ring
  have h := (h1.mul h2).div (P_lim.pow 2) (by norm_num)
  norm_num at h
  refine h.congr fun t => ?_
  have e : Real.exp (-(2 * Real.pi * t * 1 / 12))
      = ‖Function.Periodic.qParam 24 (Complex.I * t)‖ ^ 2 := by
    rw [Function.Periodic.norm_qParam, ← Real.exp_nat_mul]
    congr 1
    simp
    ring
  have hne : ‖Function.Periodic.qParam 24 (Complex.I * t)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Function.Periodic.qParam_ne_zero _)
  unfold Z ModularForm.eta
  rw [e, norm_mul, mul_pow, div_mul_eq_mul_div, mul_comm (‖_‖ ^ 2) (‖_‖ ^ 2),
    mul_div_mul_right _ _ (pow_ne_zero 2 hne)]
  rfl

lemma Z_inv {R t : ℝ} (hR : 0 < R) (ht : 0 < t) : Z R (1 / t) = Z R t := by
  unfold Z
  rw [eta_inv ht, theta_inv (a := 2 * (1 / t) / R ^ 2) (by positivity),
    theta_inv (a := 1 / t * R ^ 2 / 2) (by positivity),
    show 1 / (2 * (1 / t) / R ^ 2) = t * R ^ 2 / 2 by field_simp,
    show 1 / (1 / t * R ^ 2 / 2) = 2 * t / R ^ 2 by field_simp]
  have hs : √(2 * (1 / t) / R ^ 2) * √(1 / t * R ^ 2 / 2) = 1 / t := by
    rw [← Real.sqrt_mul (by positivity),
      show 2 * (1 / t) / R ^ 2 * (1 / t * R ^ 2 / 2) = (1 / t) ^ 2 by field_simp,
      Real.sqrt_sq (by positivity)]
  have hs' : 1 / √(2 * (1 / t) / R ^ 2) * (1 / √(1 / t * R ^ 2 / 2)) = t := by
    rw [div_mul_div_comm, hs]; simp
  rw [mul_mul_mul_comm, hs', mul_div_mul_left _ _ ht.ne', mul_comm (theta _)]

end OMA_Helpers

open OMA_Helpers OMA.S_mo_344437 in
theorem OMA.solution : type_of% @OMA.S_mo_344437.main := by
  refine ⟨fun R t hR ht => ?_, fun R t hR ht => Z_inv hR ht, fun R t hR => ?_,
    fun R hR => Z_lim hR, fun R hR => ?_⟩
  · have hR2 : 0 < R ^ 2 := by positivity
    have h1 := summ (a := 2 * t / R ^ 2) (by positivity)
    have h2 := summ (a := t * R ^ 2 / 2) (by positivity)
    unfold theta
    rw [h1.tsum_mul_tsum h2 (h1.mul_of_nonneg h2 (fun _ => (Real.exp_pos _).le)
      (fun _ => (Real.exp_pos _).le))]
    refine tsum_congr fun p => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  · unfold Z
    rw [show 2 * t / (2 / R) ^ 2 = t * R ^ 2 / 2 by field_simp; try ring,
      show t * (2 / R) ^ 2 / 2 = 2 * t / R ^ 2 by field_simp; try ring, mul_comm (theta _)]
  · have h := (Z_lim hR).comp tendsto_inv_nhdsGT_zero
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : 0 < t := ht
    simp only [Function.comp]
    rw [← one_div, Z_inv hR ht]
    congr 2
    field_simp
