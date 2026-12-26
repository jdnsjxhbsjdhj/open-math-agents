import OMAStatements.S_mo_179583

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_179583.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ n A P Q t hPQ hQP
    have h : P * (1 - t • A) * Q = 1 - t • (P * A * Q) := by
      rw [mul_sub, mul_one, sub_mul, Matrix.mul_smul, Matrix.smul_mul, hPQ]
    rw [← h, Matrix.det_mul, Matrix.det_mul]
    calc
      P.det * (1 - t • A).det * Q.det =
          (P * Q).det * (1 - t • A).det := by rw [Matrix.det_mul]; ring
      _ = _ := by rw [hPQ, Matrix.det_one, one_mul]
  · intro K _ n m A B t
    have h : 1 - t • Matrix.fromBlocks A 0 0 B =
        Matrix.fromBlocks (1 - t • A) 0 0 (1 - t • B) := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
    rw [h, Matrix.det_fromBlocks_zero₂₁]
  · intro K _ n A t ht
    have h : t • (t⁻¹ • (1 : Matrix (Fin n) (Fin n) K) - A) = 1 - t • A := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ ht, one_smul]
    rw [← h, Matrix.det_smul, Fintype.card_fin, Matrix.eval_charpoly, Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]
  · intro K _ n r d t
    constructor
    · have h : 1 - t • Matrix.diagonal d = Matrix.diagonal (fun i => 1 - t * d i) := by
        ext i j
        by_cases hij : i = j <;>
          simp [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.diagonal, hij]
      rw [h, Matrix.det_diagonal]
    · rw [Matrix.diagonal_pow]
      simp [Matrix.trace_diagonal]
