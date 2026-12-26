import OMAStatements.S_mo_211994
import Mathlib

open Filter OMA.S_mo_211994 in
theorem OMA.solution : type_of% @OMA.S_mo_211994.main := by
  refine ⟨fun a c d k t x => ?_, fun L g d0 a s D u hL ha hs hD hu u0 uL => ?_, fun g t E hE hd ht => ?_⟩
  · have B : ∀ s, |advMode a c d k s x| ≤ Real.exp (-(c + d * k ^ 2) * s) := fun s => by
      rw [advMode, abs_mul, Real.abs_exp]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    refine ⟨?_, fun hd ht => (B t).trans (Real.exp_le_exp.2 (by nlinarith [mul_nonneg (mul_nonneg hd (sq_nonneg k)) ht])),
      fun h => squeeze_zero_norm B (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith)))⟩
    have e := fun y : ℝ => ((hasDerivAt_id' y).sub_const (a * t)).const_mul k
    have H : ∀ y, HasDerivAt (advMode a c d k t) _ y := fun y => (e y).cos.const_mul _
    rw [deriv_eq H, (((e x).sin.fun_neg.mul_const _).const_mul _).deriv]
    unfold advMode
    rw [(((hasDerivAt_id' t).const_mul _).exp.fun_mul ((((hasDerivAt_id' t).const_mul a).const_sub x).const_mul k).cos).deriv]
    ring
  · have hu1 : ContDiff ℝ 1 (deriv u) := ContDiff.deriv' (n := 1) hu
    have du := fun x => (hu.differentiable (by norm_num) x).hasDerivAt
    have da := fun x => (ha.differentiable_one x).hasDerivAt
    simp only [fun x => ((da x).fun_mul (du x)).deriv]
    refine (and_iff_left_of_imp fun key h1 h2 => ?_).2 ?_
    on_goal 2 =>
      rw [← sub_eq_zero, ← intervalIntegral.integral_sub]
      convert intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (((da x).mul ((du x).fun_mul (du x))).const_mul (-1 / 2)).add
        ((du x).mul ((hD.mul hu1).differentiable_one x).hasDerivAt)) (Continuous.intervalIntegrable (by fun_prop) 0 L) using 3 <;>
        first | ring1! | simp [u0, uL]
    rw [key, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    refine intervalIntegral.integral_mono_on hL ?_ ?_ fun x hx => by nlinarith [h1 x hx, h2 x hx, sq_nonneg (u x), sq_nonneg (deriv u x)]
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  · have B : ∀ t, 0 ≤ t → E t ≤ Real.exp (-2 * g * t) * E 0 := fun t ht => by
      simpa [gronwallBound_ε0, mul_comm] using le_gronwallBound_of_liminf_deriv_right_le hE.continuous.continuousOn
        (fun x _ r hr => (hE x).hasDerivAt.hasDerivWithinAt.liminf_right_slope_le hr) le_rfl
        (fun x hx => (hd x hx.1).trans_eq (add_zero _).symm) t ⟨ht, le_rfl⟩
    exact ⟨B t ht, fun hg hpos => squeeze_zero' ((eventually_ge_atTop 0).mono hpos) ((eventually_ge_atTop 0).mono B)
      (by simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -2 * g < 0))).mul_const (E 0))⟩
