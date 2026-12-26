import OMAStatements.S_mo_429436
import Mathlib

open OMA.S_mo_429436

theorem OMA.solution : type_of% @OMA.S_mo_429436.main := by
  refine ⟨?_, ?_⟩
  · -- (1) Complex volume period, norm, conjugation, and mirror obstruction
    intro vol cs k
    dsimp only
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    refine ⟨?_, ?_, ?_, ?_⟩
    · have harg : ((vol : ℂ) + Complex.I * (cs : ℂ) +
          2 * (Real.pi : ℂ) ^ 2 * Complex.I * (k : ℂ)) / (Real.pi : ℂ) =
          ((vol : ℂ) + Complex.I * (cs : ℂ)) / (Real.pi : ℂ) +
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        field_simp [hpi]
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · rw [Complex.norm_exp]
      congr 1
      have : (((vol : ℂ) + Complex.I * (cs : ℂ)) / (Real.pi : ℂ)).re = vol / Real.pi := by
        rw [div_eq_mul_inv, show (Real.pi : ℂ)⁻¹ = ((Real.pi⁻¹ : ℝ) : ℂ) by push_cast; rfl]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
            Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im]
        ring
      exact this
    · simp [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
    · constructor
      · rintro ⟨m, hm⟩; exact ⟨m, by linarith⟩
      · rintro ⟨m, hm⟩; exact ⟨m, by linarith⟩
  · -- (2) SL_2(C) inverse, Fricke trace identity, and commutator trace formula
    intro A B hA hB
    rw [Matrix.det_fin_two] at hA hB
    have hmul_id : A * sl2Inv A = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
      fin_cases i <;> fin_cases j <;> (simp [sl2Inv]; first | linear_combination hA | ring)
    have htr_inv : (sl2Inv A).trace = A.trace := by
      simp [Matrix.trace, Matrix.diag, sl2Inv, add_comm]
    have hfricke : (A * B).trace + (A * sl2Inv B).trace = A.trace * B.trace := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply]
      simp [sl2Inv]; ring
    have hcomm : (A * B * sl2Inv A * sl2Inv B).trace =
        A.trace ^ 2 + B.trace ^ 2 + (A * B).trace ^ 2 -
        A.trace * B.trace * (A * B).trace - 2 := by
      have hdetA : A.det = 1 := by rw [Matrix.det_fin_two]; exact hA
      have hdetB : B.det = 1 := by rw [Matrix.det_fin_two]; exact hB
      have hdetAB : (A * B).det = 1 := by rw [Matrix.det_mul, hdetA, hdetB, mul_one]
      have hch : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
          M * M = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        intro M
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.smul_apply, Matrix.one_apply, Matrix.trace_fin_two, Matrix.det_fin_two]
        fin_cases i <;> fin_cases j <;> simp <;> ring
      have hadj : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
          sl2Inv M = M.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M := by
        intro M
        ext i j
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.trace_fin_two]
        fin_cases i <;> fin_cases j <;> simp [sl2Inv]
      have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by
        rw [Matrix.trace_one, Fintype.card_fin]; norm_num
      have hsq : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.det = 1 → M * M = M.trace • M - 1 := by
        intro M hM; rw [hch M, hM, one_smul]
      have htrAB2 : (A * B * B).trace = B.trace * (A * B).trace - A.trace := by
        rw [Matrix.mul_assoc, hsq B hdetB, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
            Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
      have htrA2B : (A * A * B).trace = A.trace * (A * B).trace - B.trace := by
        rw [hsq A hdetA, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
            Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
      have htrABAB : (A * B * A * B).trace = (A * B).trace ^ 2 - 2 := by
        rw [Matrix.mul_assoc (A * B) A B, hsq (A * B) hdetAB,
            Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htr1]
        ring
      rw [hadj A, hadj B]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
      have hcyc : (A * B * A).trace = (A * A * B).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm A (B * A), Matrix.mul_assoc,
            Matrix.trace_mul_comm B (A * A)]
      rw [hcyc, htrAB2, htrA2B, htrABAB]
      ring
    exact ⟨hmul_id, htr_inv, hfricke, hcomm⟩
