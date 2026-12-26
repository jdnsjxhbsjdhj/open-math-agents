import OMAStatements.S_mse_1457065
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1457065.main := by
  refine ⟨irrational_pi, ?_, ?_⟩
  · rintro ⟨a, b, hab⟩
    have him := congrArg Complex.im hab
    simp only [Complex.add_im, Complex.ratCast_im, Complex.mul_im, Complex.ratCast_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re] at him
    norm_num at him
    have hpi : (b / 2 : ℚ) = Real.pi := by push_cast; linarith
    exact irrational_pi ⟨b / 2, hpi⟩
  · intro d P A B hP
    dsimp only
    let ι : ℚ →+* ℂ := algebraMap ℚ ℂ
    have hA_det : (A.val.map ι).det = ι A.val.det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    have hB_det : (B.val.map ι).det = ι B.val.det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    have hAu : A.val.det ≠ 0 := by
      intro h0
      have h1 : A.val.det * A.inv.det = 1 := by
        rw [← Matrix.det_mul, A.val_inv, Matrix.det_one]
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    have hBu : B.val.det ≠ 0 := by
      intro h0
      have h1 : B.val.det * B.inv.det = 1 := by
        rw [← Matrix.det_mul, B.val_inv, Matrix.det_one]
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    let q : ℚˣ := Units.mk0 (A.val.det * B.val.det) (mul_ne_zero hAu hBu)
    have hdet : (A.val.map ι * P * B.val.map ι).det = (q : ℂ) * P.det := by
      rw [Matrix.det_mul, Matrix.det_mul, hA_det, hB_det]
      change (A.val.det : ℂ) * P.det * (B.val.det : ℂ) = ((A.val.det * B.val.det : ℚ) : ℂ) * P.det
      push_cast; ring
    refine ⟨?_, q, hdet⟩
    rw [hdet]
    exact mul_ne_zero (by exact_mod_cast q.ne_zero) hP
