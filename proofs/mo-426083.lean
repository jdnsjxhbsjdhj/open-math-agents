import OMAStatements.S_mo_426083
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_426083.main := by
  have hre : ∀ r θ : ℝ, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = r * Real.cos θ := by
    intro r θ
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : ∀ r θ : ℝ, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im = r * Real.sin θ := by
    intro r θ
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have hp : 0 < Real.pi / 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r θ hr
    rw [hre, mul_eq_zero, or_iff_right hr.ne', Real.cos_eq_zero_iff]
    refine exists_congr fun k => ?_
    rw [show (2 * (k : ℝ) + 1) * Real.pi / 2 = Real.pi / 2 + k * Real.pi by ring]
  · intro r θ hr
    rw [hre, him, mul_eq_zero, or_iff_right hr.ne', mul_pos_iff_of_pos_left hr]
    have key : (Real.cos θ = 0 ∧ 0 < Real.sin θ) ↔ Real.sin θ = 1 := by
      have h := Real.sin_sq_add_cos_sq θ
      constructor
      · rintro ⟨hc, hs⟩
        rw [hc] at h
        nlinarith
      · intro hs
        rw [hs] at h ⊢
        exact ⟨by nlinarith, one_pos⟩
    rw [key, Real.sin_eq_one_iff]
    refine exists_congr fun k => ?_
    rw [show Real.pi / 2 + 2 * (k : ℝ) * Real.pi = Real.pi / 2 + k * (2 * Real.pi) by ring]
    exact eq_comm
  · rw [lt_div_iff₀ hp]
    linarith
  · rw [div_lt_iff₀ hp]
    linarith
