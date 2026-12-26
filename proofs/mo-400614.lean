import OMAStatements.S_mo_400614

open OMA.S_mo_400614 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_400614.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: sym2Mat is a monoid homomorphism with exact trace and determinant
    intro K _ A B
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [sym2Mat]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sym2Mat, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring
    · simp [sym2Mat, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two, Fin.sum_univ_three]
      ring
    · simp [sym2Mat, Matrix.det_fin_three, Matrix.det_fin_two]
      ring
  · -- Part 2: Self-duality of sym2Mat via invariant symmetric form sym2Form
    intro K _ A
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [sym2Form]
    · simp [sym2Form, Matrix.det_fin_three]
      norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sym2Mat, sym2Form, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_three,
          Matrix.transpose_apply, Matrix.smul_apply] <;> ring
  · -- Part 3: Clebsch-Gordan character identity chi2(α)^2 = chi4(α) + chi2(α) + 1
    intro K _ α hα
    simp only [chi2, chi4]
    field_simp [hα]
    ring
  · -- Part 4: Local Euler factor factorization at an unramified prime for α = β
    intro K _ α X hα
    have hinv : α ^ 2 * α⁻¹ ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hα, one_pow]
    have hinv' : α⁻¹ ^ 2 * α ^ 2 = 1 := by
      rw [mul_comm, hinv]
    have hsq1 : α ^ 2 * α ^ 2 = α ^ 4 := by ring
    have hsq2 : α⁻¹ ^ 2 * α⁻¹ ^ 2 = α⁻¹ ^ 4 := by ring
    rw [hinv, hinv', hsq1, hsq2]
    ring
  · -- Part 5: Ramification separation forbids equivariant isomorphism
    intro G K V W _ _ _ _ _ _ ρ σ τ ⟨v, hv⟩ htriv ⟨e, he⟩
    apply hv
    apply e.injective
    rw [he τ v, htriv (e v)]
