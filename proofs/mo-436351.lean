import OMAStatements.S_mo_436351
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_436351.main := by
  constructor
  · intro T f g hT hf hg
    have hf2 : IntervalIntegrable (fun t ↦ (f t) ^ 2) MeasureTheory.volume 0 T :=
      (hf.pow 2).intervalIntegrable_of_Icc hT
    have hg2 : IntervalIntegrable (fun t ↦ (g t) ^ 2) MeasureTheory.volume 0 T :=
      (hg.pow 2).intervalIntegrable_of_Icc hT
    have hsum2 : IntervalIntegrable (fun t ↦ (f t + g t) ^ 2) MeasureTheory.volume 0 T :=
      ((hf.add hg).pow 2).intervalIntegrable_of_Icc hT
    have hrhs : IntervalIntegrable (fun t ↦ 2 * (f t) ^ 2 + 2 * (g t) ^ 2) MeasureTheory.volume 0 T :=
      (hf2.const_mul 2).add (hg2.const_mul 2)
    have hmono := intervalIntegral.integral_mono_on hT hsum2 hrhs fun t _ ↦ by
      nlinarith [sq_nonneg (f t - g t)]
    rw [intervalIntegral.integral_add (hf2.const_mul 2) (hg2.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    exact hmono
  · intro T hT
    have hTpos : 0 < T := lt_trans (Real.exp_pos 1) hT
    have hlog1 : 1 < Real.log T := by
      have h := Real.log_lt_log (Real.exp_pos 1) hT
      rwa [Real.log_exp] at h
    have hloglog : 0 < Real.log (Real.log T) := Real.log_pos hlog1
    have hpi : 0 < 2 * Real.pi ^ 2 := by positivity
    exact mul_pos (div_pos hTpos hpi) hloglog
