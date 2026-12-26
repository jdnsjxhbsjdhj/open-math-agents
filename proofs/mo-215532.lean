import OMAStatements.S_mo_215532
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_215532.main := by
  refine ⟨fun a b c ↦ ⟨by ring, by ring⟩, ?_, ?_⟩
  · intro R _ A B C h
    have hd := congrArg Matrix.det h
    simpa [Matrix.det_mul, Matrix.det_one] using hd
  · intro R _ A B hdet
    dsimp only
    rw [Matrix.det_fin_two] at hdet
    refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace] <;>
        try ring
      · linear_combination hdet
      · linear_combination hdet
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace] <;>
        try ring
      · linear_combination hdet
      · linear_combination hdet
    · simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
      ring
