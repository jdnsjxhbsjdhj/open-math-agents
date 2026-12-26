import OMAStatements.S_mo_312263
import Mathlib

open OMA.S_mo_312263

theorem OMA.solution : type_of% @OMA.S_mo_312263.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Hyperbolic triangle angle defect pi/20 = 9 degrees
    refine ⟨by ring, by ring, by positivity, by norm_num⟩
  · -- (2) Schwarz reflection for real-coefficient polynomials
    intro p z x
    have hconj : ∀ (q : Polynomial ℝ) (w : ℂ),
        Polynomial.aeval (star w) q = star (Polynomial.aeval w q) := by
      intro q w
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => rw [map_add, h₁, h₂, ← star_add, ← map_add]
      | monomial k c =>
        simp [Polynomial.aeval_monomial]
    have hreal : ∀ (q : Polynomial ℝ), (Polynomial.aeval (x : ℂ) q).im = 0 := by
      intro q
      have h := hconj q (x : ℂ)
      have hx : star (x : ℂ) = (x : ℂ) := by simp
      rw [hx] at h
      have him := congrArg Complex.im h
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    exact ⟨hconj p z, hreal p, hreal (Polynomial.derivative p)⟩
  · -- (3) Conformality: scaling and angle preservation under w ≠ 0
    intro w a b hw
    refine ⟨norm_mul w a, ?_⟩
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hw_sq : w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnum : (w * a * star (w * b)).re = ‖w‖ ^ 2 * (a * star b).re := by
      calc (w * a * star (w * b)).re
          = ((w * star w) * (a * star b)).re := by
            congr 1; rw [star_mul]; ring
        _ = (((‖w‖ ^ 2 : ℝ) : ℂ) * (a * star b)).re := by rw [hw_sq]
        _ = ‖w‖ ^ 2 * (a * star b).re := by
            rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hnum, norm_mul w a, norm_mul w b]
    have hden : ‖w‖ * ‖a‖ * (‖w‖ * ‖b‖) = ‖w‖ ^ 2 * (‖a‖ * ‖b‖) := by ring
    rw [hden]
    have hsq_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hw_pos)
    exact mul_div_mul_left _ _ hsq_ne
  · -- (4) Uniform boundary approximation implies uniform modulus approximation
    intro f p S ε h z hz
    calc |‖f z‖ - ‖p z‖|
        ≤ ‖f z - p z‖ := abs_norm_sub_norm_le (f z) (p z)
      _ ≤ ε := h z hz
