import OMAStatements.S_mo_489255

open OMA.S_mo_489255


private theorem su_properties (α β : ℂ)
    (hn : Complex.normSq α + Complex.normSq β = 1) :
    (su2Mat α β).det = 1 ∧ (su2Mat α β).conjTranspose * su2Mat α β = 1 ∧
    (su2Mat α β).trace = ((2 * α.re : ℝ) : ℂ) ∧
    -2 ≤ 2 * α.re ∧ 2 * α.re ≤ 2 := by
  simp only [Complex.normSq_apply] at hn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Complex.ext <;>
      simp [su2Mat, Matrix.det_fin_two, Complex.star_def, Complex.mul_re,
        Complex.mul_im] <;> nlinarith
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [su2Mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
        Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_re,
        Complex.mul_im] <;> nlinarith
  · apply Complex.ext <;>
      simp [su2Mat, Matrix.trace, Fin.sum_univ_two, Complex.star_def] <;> ring
  · nlinarith [sq_nonneg α.im, sq_nonneg β.re, sq_nonneg β.im,
      sq_nonneg (α.re + 1)]
  · nlinarith [sq_nonneg α.im, sq_nonneg β.re, sq_nonneg β.im,
      sq_nonneg (α.re - 1)]

private theorem mul_adj_two (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det = 1) :
    A * adj2 A = 1 := by
  simp only [Matrix.det_fin_two] at hA
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    first | (ring; done) | (linear_combination hA; done) | linear_combination -hA

private theorem fricke_two (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (A * B * adj2 A * adj2 B).trace =
      A.trace ^ 2 * B.det + B.trace ^ 2 * A.det + (A * B).trace ^ 2 -
      A.trace * B.trace * (A * B).trace - 2 * A.det * B.det := by
  simp [adj2, Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_489255.main := by
  refine ⟨su_properties, ?_, ?_, ?_⟩
  · intro A B hA hB
    refine ⟨?_, ?_, ?_⟩
    · simp [adj2, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · simpa [hA, hB] using fricke_two A B
    · intro h
      rw [h, Matrix.mul_assoc B A (adj2 A), mul_adj_two A hA, mul_one,
        mul_adj_two B hB]
      norm_num [Matrix.trace, Fin.sum_univ_two]
  · dsimp only
    have hA := su_properties 0 Complex.I (by norm_num [Complex.normSq_apply])
    have hB := su_properties 0 1 (by norm_num [Complex.normSq_apply])
    refine ⟨hA.1, hB.1, hA.2.1, hB.2.1, ?_⟩
    rw [fricke_two, hA.1, hB.1, hA.2.2.1, hB.2.2.1]
    simp [su2Mat, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Complex.star_def]
  · intro A g h _ hh
    rw [Matrix.trace_mul_comm (g * A) h, ← Matrix.mul_assoc, hh, one_mul]

