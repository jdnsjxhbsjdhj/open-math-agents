import OMAStatements.S_mo_316771
import Mathlib

open UpperHalfPlane Filter Topology ModularForm

namespace OMA_Helpers

lemma slash_inv (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    SlashAction.map (12 : ℤ) γ ModularForm.discriminant = ModularForm.discriminant :=
  SlashInvariantForm.slash_action_generators_SL2Z discriminant_S_invariant
    discriminant_T_invariant γ

lemma metric_sq (τ : ℍ) :
    ‖petersson 12 ModularForm.discriminant ModularForm.discriminant τ‖ =
      (OMA.S_mo_316771.faltingsMetric τ) ^ 2 := by
  have h : ‖((τ.im : ℝ) : ℂ)‖ = τ.im := by
    rw [Complex.norm_real, Real.norm_of_nonneg τ.im_pos.le]
  unfold petersson OMA.S_mo_316771.faltingsMetric
  rw [norm_mul, norm_mul, norm_zpow, h, RCLike.norm_conj]
  norm_cast
  ring

lemma metric_pos (τ : ℍ) : 0 < OMA.S_mo_316771.faltingsMetric τ :=
  mul_pos (norm_pos_iff.mpr (discriminant_ne_zero τ)) (pow_pos τ.im_pos 6)

lemma metric_inv (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : ℍ) :
    OMA.S_mo_316771.faltingsMetric (γ • τ) = OMA.S_mo_316771.faltingsMetric τ := by
  have h := petersson_slash_SL 12 ModularForm.discriminant ModularForm.discriminant γ τ
  rw [slash_inv] at h
  have h2 := congrArg norm h
  rw [metric_sq, metric_sq] at h2
  exact ((pow_left_inj₀ (metric_pos _).le (metric_pos _).le two_ne_zero).mp h2).symm

lemma tendsto_disc : Tendsto (fun τ : ℍ =>
    ‖ModularForm.discriminant τ‖ * Real.exp (2 * Real.pi * τ.im)) atImInfty (𝓝 1) := by
  have h := tendsto_atImInfty_tprod_one_sub_eta_q_pow.norm
  rw [norm_one] at h
  refine h.congr fun τ => ?_
  rw [discriminant_eq_q_prod, norm_mul, Function.Periodic.norm_qParam, coe_im, mul_right_comm,
    ← Real.exp_add]
  have : -2 * Real.pi * τ.im / 1 + 2 * Real.pi * τ.im = 0 := by ring
  rw [this, Real.exp_zero, one_mul]

lemma tendsto_height : Tendsto (fun τ : ℍ =>
    OMA.S_mo_316771.hFinfty τ - 2 * Real.pi * τ.im / 12 + (1 / 2) * Real.log τ.im)
    atImInfty (𝓝 0) := by
  have h := (tendsto_disc.log one_ne_zero).const_mul (-(1 / 12 : ℝ))
  rw [Real.log_one, mul_zero] at h
  refine h.congr fun τ => ?_
  have hd : ‖ModularForm.discriminant τ‖ ≠ 0 := norm_ne_zero_iff.mpr (discriminant_ne_zero τ)
  unfold OMA.S_mo_316771.hFinfty OMA.S_mo_316771.faltingsMetric
  rw [Real.log_mul hd (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul hd (pow_pos τ.im_pos 6).ne', Real.log_pow]
  push_cast
  ring

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_316771.main := by
  refine ⟨OMA_Helpers.metric_inv, OMA_Helpers.metric_pos, OMA_Helpers.tendsto_disc,
    OMA_Helpers.tendsto_height, fun C => ?_⟩
  have h1 := OMA_Helpers.tendsto_height.eventually (gt_mem_nhds (zero_lt_one' ℝ))
  have h2 : ∀ᶠ τ in atImInfty, 2 * (C + 1) < Real.log (UpperHalfPlane.im τ) :=
    (Real.tendsto_log_atTop.comp tendsto_comap).eventually (eventually_gt_atTop _)
  filter_upwards [h1, h2] with τ h1 h2
  rw [lt_abs]
  right
  linarith
