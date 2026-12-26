import OMAStatements.S_mo_108472
import Mathlib

namespace OMA_H_S
open Real

lemma d1 (k : ℝ) : deriv (fun x => exp (k * x) * sin x) = fun x => exp (k*x) * (k * sin x + cos x) :=
  funext fun x => ((hasDerivAt_const_mul k).exp.mul (hasDerivAt_sin x)).deriv.trans (by ring)

lemma d2 (k x : ℝ) : deriv (deriv (fun x => exp (k * x) * sin x)) x = exp (k*x) * ((k^2-1) * sin x + 2*k*cos x) := by
  rw [d1]
  exact ((hasDerivAt_const_mul k).exp.mul (((hasDerivAt_sin x).const_mul k).fun_add (hasDerivAt_cos x))).deriv.trans (by ring)

end OMA_H_S

open Real OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_108472.main := by
  have hp := pi_pos
  have h2 : π/2 ∈ Set.Ioo 0 π := ⟨by linarith, by linarith⟩
  have h3 : π/3 ∈ Set.Ioo 0 π := ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc
    dsimp only
    refine ⟨by simp, by simp, fun x hx => mul_pos (exp_pos _) (sin_pos_of_mem_Ioo hx),
      by simp, by simp, fun x hx => mul_pos (exp_pos _) (sin_pos_of_mem_Ioo hx),
      fun x => by rw [d2, d1]; ring, fun x => by rw [d2, d1]; ring, ?_, ?_, ?_⟩
    · rintro ⟨μ, h⟩
      have k : ∀ x ∈ Set.Ioo 0 π, (3*c^2-1+μ) * sin x = 4*c*cos x := fun x hx =>
        mul_left_cancel₀ (exp_pos (-c*x)).ne' (by have := h x hx; rw [d2, d1] at this; linear_combination this)
      have a := k _ h2
      have b := k _ h3
      simp only [sin_pi_div_two, cos_pi_div_two, cos_pi_div_three] at a b
      exact hc (by linear_combination (sin (π/3) * a - b)/2)
    · rintro ⟨κ, h⟩
      have k : ∀ x ∈ Set.Ioo 0 π, exp (c*x - -c*x) = κ := fun x hx => by
        rw [exp_sub, div_eq_iff (exp_pos _).ne']
        exact mul_right_cancel₀ (sin_pos_of_mem_Ioo hx).ne' (by linear_combination h x hx)
      have := exp_injective ((k _ h2).trans (k _ h3).symm)
      exact hc (by nlinarith)
    · rintro ⟨κ, h⟩
      have k := fun x hx => mul_right_cancel₀ (sin_pos_of_mem_Ioo hx).ne' (h x hx)
      have := exp_injective ((k _ h2).trans (k _ h3).symm)
      exact hc (by nlinarith)
  · intro a lam φ ha hφ hpos hza heq ψ
    have hd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
    have hg : ∀ x, HasDerivAt (fun x => exp (-(x^2)/2)) (exp (-(x^2)/2) * -x) x := fun x =>
      ((hasDerivAt_pow 2 x).neg.div_const 2).exp.congr_deriv (by simp; ring)
    have p1 : deriv ψ = fun x => exp (-(x^2)/2) * (deriv φ x - x * φ x) :=
      funext fun x => ((hg x).mul (hd x).hasDerivAt).deriv.trans (by ring)
    have p2 : ∀ x, deriv (deriv ψ) x = exp (-(x^2)/2) * (deriv (deriv φ) x - 2*x*deriv φ x + (x^2-1) * φ x) := fun x => by
      rw [p1]
      exact ((hg x).mul ((hφ.differentiable_deriv_two x).hasDerivAt.fun_sub ((hasDerivAt_id' x).fun_mul (hd x).hasDerivAt))).deriv.trans (by ring)
    have h0 : (0:ℝ) ∈ Set.Ioo (-a) a := ⟨by linarith, ha⟩
    refine ⟨fun x hx => ?_, ?_, ?_⟩
    · rw [p2, p1]
      simp only [ψ]
      linear_combination exp (-(x^2)/2) * heq x hx
    · rintro ⟨κ, h⟩
      have k := fun x hx => mul_right_cancel₀ (hpos x hx).ne' (h x hx)
      have := exp_injective ((k _ h0).trans (k (a/2) ⟨by linarith, by linarith⟩).symm)
      nlinarith
    · rintro ⟨μ, h⟩
      have k : ∀ x ∈ Set.Ioo (-a) a, 2*x*deriv φ x + (1-lam+μ) * φ x = 0 := fun x hx => by
        linear_combination h x hx - heq x hx
      have hk : 1-lam+μ = 0 := by nlinarith [k 0 h0, hpos 0 h0]
      obtain ⟨y, hy, e⟩ := exists_deriv_eq_slope φ ha hd.continuous.continuousOn hd.differentiableOn
      have := k y ⟨by linarith [hy.1], hy.2⟩
      rw [hk, e, hza, sub_zero, zero_sub, neg_div] at this
      nlinarith [div_pos (hpos 0 h0) ha, hy.1]
  · intro c _
    simp only [deriv_mul_const_field', deriv_const_mul_field', Real.deriv_sin, Real.deriv_cos']
    constructor
    · rintro ⟨lam, h⟩
      have a := h _ h2 _ h2
      have b := h _ h3 _ h3
      simp only [sin_pi_div_two, cos_pi_div_two, cos_pi_div_three] at a b
      linear_combination 2 * b - 2 * sin (π/3)^2 * a
    · rintro rfl
      exact ⟨2, by intros; ring⟩
  · intro φ ρ
    have r : deriv ρ = fun y => 2 * sin y * cos y := funext fun y => ((hasDerivAt_sin y).pow 2).deriv.trans (by simp)
    constructor
    · intro x hx
      refine ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_).deriv
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      have := (sin_pos_of_mem_Ioo hy).ne'
      rw [r]
      simp only [ρ, φ, Real.deriv_sin]
      field_simp
      ring
    · intro h
      have := h _ h2
      rw [((hasDerivAt_cos _).fun_neg.congr_of_eventuallyEq ?_).deriv, sin_pi_div_two] at this
      · norm_num at this
      filter_upwards [isOpen_Ioo.mem_nhds h2] with y hy
      have := (sin_pos_of_mem_Ioo hy).ne'
      simp only [φ, Real.deriv_sin]
      field_simp
      ring
