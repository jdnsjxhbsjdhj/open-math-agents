import OMAStatements.S_mo_506497

open OMA.S_mo_506497

theorem OMA.solution : type_of% @OMA.S_mo_506497.main := by
  refine ⟨?_, by decide, by decide, by decide, by decide, ?_⟩
  · intro R _ J0 J6 g c hc
    have h (A : Matrix (Fin 2) (Fin 2) R) :
        A.transpose * J0 * A = A.det • J0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [J0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring
    constructor
    · change (Matrix.blockDiagonal g).transpose *
          Matrix.blockDiagonal (fun _ : Fin 3 => J0) * Matrix.blockDiagonal g =
          c • Matrix.blockDiagonal (fun _ : Fin 3 => J0)
      rw [Matrix.blockDiagonal_transpose, ← Matrix.blockDiagonal_mul,
        ← Matrix.blockDiagonal_mul]
      simp only [h, hc]
      exact Matrix.blockDiagonal_smul c (fun _ : Fin 3 => J0)
    · rw [Matrix.det_blockDiagonal]
      simp [hc]
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    nlinarith [Nat.zero_le (k * k)]
