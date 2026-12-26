import OMAStatements.S_mo_250429

open OMA.S_mo_250429

theorem OMA.solution : type_of% @OMA.S_mo_250429.main := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine (Matrix.det_fin_three _).trans ?_
    decide
  · decide
  · intro h
    have he := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 0 0) h
    exact (by decide : (0 : ℤ) ≠ 1) he
  · decide
  · decide
  · intro i
    fin_cases i <;> decide
  · intro v
    refine ⟨v 1, v 2, 0, v 0, ?_⟩
    funext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply]
  · norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · decide
  · refine (Matrix.det_fin_two _).trans ?_
    decide
  · intro v
    refine ⟨v 0 * v 1, ?_⟩
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · intro a ha
    have hs : 0 < a * a := mul_self_pos.mpr ha
    constructor <;> nlinarith
