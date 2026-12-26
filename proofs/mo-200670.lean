import OMAStatements.S_mo_200670

open OMA.S_mo_200670
open Complex MeasureTheory intervalIntegral

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_200670.main) := by
  intro H
  have hf : ContDiff ℝ 1 Complex.ofReal := Complex.ofRealCLM.contDiff
  obtain ⟨S, c, hc⟩ := H Complex.ofReal hf (1/2) (by norm_num)
  have hp : ContDiff ℝ 1 (trig S c) := by
    unfold trig
    fun_prop
  have he : trig S c 1 = trig S c 0 := by
    unfold trig
    apply Finset.sum_congr rfl
    intro n hn
    simp only [ofReal_one, mul_one, ofReal_zero, mul_zero, Complex.exp_zero]
    rw [mul_comm (2 * (Real.pi : ℂ) * I) (n : ℂ), Complex.exp_int_mul_two_pi_mul_I]
    simp
  have hg : Continuous (fun x : ℝ => deriv Complex.ofReal x - deriv (trig S c) x) :=
    hf.continuous_deriv_one.sub hp.continuous_deriv_one
  have hfi : IntervalIntegrable (deriv Complex.ofReal) volume 0 1 :=
    hf.continuous_deriv_one.intervalIntegrable 0 1
  have hpi : IntervalIntegrable (deriv (trig S c)) volume 0 1 :=
    hp.continuous_deriv_one.intervalIntegrable 0 1
  have hi : (∫ x in (0 : ℝ)..1, (deriv Complex.ofReal x - deriv (trig S c) x)) = 1 := by
    rw [intervalIntegral.integral_sub hfi hpi,
      integral_deriv_eq_sub (fun x _ => hf.differentiable (by norm_num) x) hfi,
      integral_deriv_eq_sub (fun x _ => hp.differentiable (by norm_num) x) hpi, he]
    simp
  have hn : 1 ≤ ∫ x in (0 : ℝ)..1, ‖deriv Complex.ofReal x - deriv (trig S c) x‖ := by
    have h := intervalIntegral.norm_integral_le_integral_norm
      (f := fun x : ℝ => deriv Complex.ofReal x - deriv (trig S c) x)
      (μ := volume) (a := 0) (b := 1) (by norm_num)
    rw [hi, norm_one] at h
    exact h
  have h1 : IntervalIntegrable (fun x : ℝ => ‖deriv Complex.ofReal x - deriv (trig S c) x‖ ^ 2)
      volume 0 1 := (hg.norm.pow 2).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun x : ℝ => 2 * ‖deriv Complex.ofReal x - deriv (trig S c) x‖)
      volume 0 1 := (continuous_const.mul hg.norm).intervalIntegrable 0 1
  have hm := intervalIntegral.integral_mono (by norm_num : (0 : ℝ) ≤ 1) h2
    (h1.add (continuous_const.intervalIntegrable 0 1))
    (show (fun x : ℝ => 2 * ‖deriv Complex.ofReal x - deriv (trig S c) x‖) ≤
      (fun x : ℝ => ‖deriv Complex.ofReal x - deriv (trig S c) x‖ ^ 2 + 1) from
        fun x => by nlinarith [sq_nonneg (‖deriv Complex.ofReal x - deriv (trig S c) x‖ - 1)])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1
    (continuous_const.intervalIntegrable 0 1)] at hm
  norm_num at hm
  have hpos : 0 ≤ ∫ x in (0 : ℝ)..1, ‖Complex.ofReal x - trig S c x‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun x => sq_nonneg _)
  linarith
