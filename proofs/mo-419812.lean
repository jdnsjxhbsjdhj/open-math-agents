import OMAStatements.S_mo_419812
import Mathlib

section

open OMA.S_mo_419812

lemma dx (x y t : ℝ) :
    HasDerivAt (fun v => heatK v y t) ((y - x) / (2 * t) * heatK x y t) x := by
  unfold heatK
  exact ((((hasDerivAt_id' x).sub_const y).fun_pow 2).fun_neg.div_const (4 * t)).exp.const_mul _ |>.congr_deriv (by ring)

lemma dxx (x y t : ℝ) :
    HasDerivAt (fun u => (y - u) / (2 * t) * heatK u y t) (((x - y) ^ 2 / t - 2) / t / 4 * heatK x y t) x :=
  ((((hasDerivAt_id' x).const_sub y).div_const (2 * t)).mul (dx x y t)).congr_deriv (by ring)

lemma dt (x y t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => heatK x y s) (((x - y) ^ 2 / t - 2) / t / 4 * heatK x y t) t :=
  ((hasDerivAt_const_mul (4 * Real.pi)).rpow_const (.inl (by positivity))).mul ((hasDerivAt_const t (-(x - y) ^ 2)).fun_div (hasDerivAt_const_mul 4) (by positivity)).exp |>.congr_deriv (by rw [Real.rpow_sub_one, heatK]; field_simp; ring; positivity)

-- The heat equation for every combination heatK x y - c * heatK x (-y) (c = 0, 1, -1 give heatK, heatD, heatN).
lemma H (x y t c : ℝ) (ht : 0 < t) :
    deriv (fun s => heatK x y s - c * heatK x (-y) s) t =
      deriv (fun u => deriv (fun v => heatK v y t - c * heatK v (-y) t) u) x := by
  rw [funext fun u => ((dx u y t).fun_sub ((dx u (-y) t).const_mul c)).deriv,
    ((dt x y t ht).fun_sub ((dt x (-y) t ht).const_mul c)).deriv,
    ((dxx x y t).fun_sub ((dxx x (-y) t).const_mul c)).deriv]

theorem OMA.solution : type_of% @OMA.S_mo_419812.main := by
  refine ⟨fun x y t ht => ⟨by unfold heatK; positivity, by unfold heatK; ring_nf, by simpa using H x y t 0 ht⟩, fun x t ht => ?_, by intros; constructor <;> gcongr <;> nlinarith, ?_, ?_⟩
  · simp only [heatK, MeasureTheory.integral_const_mul, div_eq_inv_mul, mul_neg, ← neg_mul]
    rw [MeasureTheory.integral_sub_left_eq_self (fun z => Real.exp (-(4 * t)⁻¹ * z ^ 2)) _ x, integral_gaussian, show Real.pi / (4 * t)⁻¹ = 4 * Real.pi * t by field_simp, Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]
    norm_num
  all_goals
    intro x y t _ _ ht
    have : heatK x (-y) t < heatK x y t := by unfold heatK; gcongr 3; nlinarith
    have : 0 < heatK x (-y) t := by unfold heatK; positivity
    simp only [heatD, heatN]
    refine ⟨?_, by linarith, by linarith, ?_⟩
  · simp [heatK]
  · simpa using H x y t 1 ht
  · rw [((dx 0 y t).fun_add (dx 0 (-y) t)).deriv]; unfold heatK; ring_nf
  · simpa using H x y t (-1) ht

end
