import OMAStatements.S_mo_382405
import Mathlib

namespace OMA_Helpers
open MeasureTheory OMA.S_mo_382405

lemma glide_deriv (z : ℝ × ℝ) : HasFDerivAt glide
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))) z := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ => z.1 + 1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst.add_const 1
  have h2 : HasFDerivAt (fun z : ℝ × ℝ => 1 - z.2) (-(ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    hasFDerivAt_snd.const_sub 1
  exact h1.prodMk h2

lemma dv_inv (P Q : ℝ × ℝ → ℝ) (hP : ContDiff ℝ 1 P) (hQ : ContDiff ℝ 1 Q)
    (h1 : ∀ z, P (glide z) = P z) (h2 : ∀ z, Q (glide z) = - Q z) (z : ℝ × ℝ) :
    dv P Q (glide z) = dv P Q z := by
  have dP := ((hP.differentiable one_ne_zero) (glide z)).hasFDerivAt.comp z (glide_deriv z)
  have dQ := ((hQ.differentiable one_ne_zero) (glide z)).hasFDerivAt.comp z (glide_deriv z)
  have eP : P ∘ glide = P := funext h1
  have eQ : Q ∘ glide = -Q := funext h2
  rw [eP] at dP
  rw [eQ] at dQ
  have a := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) dP.fderiv
  have b := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) dQ.fderiv
  have c : ((0 : ℝ), (-1 : ℝ)) = -(0, 1) := by simp
  simp only [fderiv_neg, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    neg_zero, c, map_neg] at a b
  unfold dv
  linarith

lemma stokes (P Q : ℝ × ℝ → ℝ) (hP : ContDiff ℝ 1 P) (hQ : ContDiff ℝ 1 Q) :
    (∫ z in Set.Icc ((0 : ℝ), (0 : ℝ)) (1, 1), dv P Q z) =
      (((∫ x in (0 : ℝ)..1, Q (x, 1)) - ∫ x in (0 : ℝ)..1, Q (x, 0)) +
        ∫ y in (0 : ℝ)..1, P (1, y)) - ∫ y in (0 : ℝ)..1, P (0, y) := by
  have hc : Continuous (fun z => fderiv ℝ P z (1, 0) + fderiv ℝ Q z (0, 1)) :=
    ((hP.continuous_fderiv one_ne_zero).clm_apply continuous_const).add
      ((hQ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  exact integral_divergence_prod_Icc_of_hasFDerivAt_of_le P Q (fderiv ℝ P) (fderiv ℝ Q)
    (0, 0) (1, 1) (by constructor <;> simp) hP.continuous.continuousOn hQ.continuous.continuousOn
    (fun x _ => ((hP.differentiable one_ne_zero) x).hasFDerivAt)
    (fun x _ => ((hQ.differentiable one_ne_zero) x).hasFDerivAt)
    (hc.continuousOn.integrableOn_compact isCompact_Icc)

lemma side (P : ℝ × ℝ → ℝ) (h1 : ∀ z, P (glide z) = P z) :
    ∫ y in (0 : ℝ)..1, P (1, y) = ∫ y in (0 : ℝ)..1, P (0, y) := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (fun y => P (1, y)) (1 : ℝ)
  simp only [sub_zero, sub_self] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun y _ => ?_
  have := h1 (0, y)
  simpa [glide] using this

lemma bdry (Q : ℝ × ℝ → ℝ) (hQ : Continuous Q) (h2 : ∀ z, Q (glide z) = - Q z) :
    ((∫ x in (0 : ℝ)..1, Q (x, 1)) - ∫ x in (0 : ℝ)..1, Q (x, 0)) =
        - ∫ x in (0 : ℝ)..2, Q (x, 0) := by
  have hc : Continuous (fun x : ℝ => Q (x, 0)) := by fun_prop
  have h := intervalIntegral.integral_comp_add_right (a := 0) (b := 1) (fun x => Q (x, 0)) (1 : ℝ)
  have e : ∫ x in (0 : ℝ)..1, Q (x + 1, 0) = - ∫ x in (0 : ℝ)..1, Q (x, 1) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have := h2 (x, 1)
    simpa [glide] using this
  have s := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 1) (hc.intervalIntegrable (μ := volume) 1 2)
  norm_num at h
  rw [e] at h
  linarith

end OMA_Helpers

open OMA_Helpers OMA.S_mo_382405 in
theorem OMA.solution : type_of% @OMA.S_mo_382405.main := by
  refine ⟨fun P Q hP hQ h1 h2 => ?_, ?_⟩
  · have S := stokes P Q hP hQ
    rw [side P h1, add_sub_cancel_right] at S
    refine ⟨dv_inv P Q hP hQ h1 h2, S, bdry Q hQ.continuous h2, fun h => ?_⟩
    rw [S, sub_eq_zero]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have := h (x, 0)
    simpa using this
  · have hP : ContDiff ℝ 1 (fun z : ℝ × ℝ => Real.cos (Real.pi * z.1)) := by fun_prop
    have hQ : ContDiff ℝ 1 (fun _ : ℝ × ℝ => (0 : ℝ)) := contDiff_const
    refine ⟨_, _, hP, hQ, fun z => ?_, fun z => rfl, by simp, ?_⟩
    · simp [glide, mul_add, Real.cos_add_pi]
    · rw [stokes _ _ hP hQ]
      norm_num
