import OMAStatements.S_mo_133039

open OMA.S_mo_133039

theorem OMA.solution : type_of% @OMA.S_mo_133039.main := by
  constructor
  · intro K _ m n A B D
    dsimp only
    simp [Matrix.det_fromBlocks_zero₂₁, Matrix.trace, Fintype.sum_sum_type,
      Matrix.charpoly_fromBlocks_zero₂₁] <;>
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
  · intro K _ _
    dsimp only
    have form (x : K) :
        (!![1, x; 0, 1] : Matrix (Fin 2) (Fin 2) K).charpoly =
          (Polynomial.X - 1) ^ 2 := by
      have ht : (!![1, x; 0, 1] : Matrix (Fin 2) (Fin 2) K).trace = 2 := by
        simp [Matrix.trace, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_add_one_eq_two]
      have hd : (!![1, x; 0, 1] : Matrix (Fin 2) (Fin 2) K).det = 1 := by
        simp [Matrix.det_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Matrix.charpoly_fin_two, ht, hd]
      rw [Polynomial.C_ofNat, Polynomial.C_1]
      ring
    refine ⟨?_, ?_, ?_⟩
    · intro k
      have h : (1 : Matrix (Fin 2) (Fin 2) K) = !![1, 0; 0, 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
      rw [h, form, form]
      simp [Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]
    · intro j k
      ext i l
      fin_cases i <;> fin_cases l <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, add_comm]
    · rintro ⟨U, hU⟩
      have h := hU 1
      rw [mul_one] at h
      have hc := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M * (↑(U⁻¹) : Matrix (Fin 2) (Fin 2) K)) h
      change U.val * (U⁻¹).val =
        (!![1, ((1 : ℤ) : K); 0, 1] * U.val) * (U⁻¹).val at hc
      rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at hc
      have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1) hc
      simpa [Matrix.one_apply] using he
