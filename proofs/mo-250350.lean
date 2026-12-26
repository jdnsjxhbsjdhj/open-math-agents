import OMAStatements.S_mo_250350

open OMA.S_mo_250350

theorem OMA.solution : type_of% @OMA.S_mo_250350.main := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨{
      toFun := fun p => ![p.1 0, p.2 0, p.1 1, p.2 1]
      invFun := fun v => (![v 0, v 2], ![v 1, v 3])
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_ }⟩
    · intro p
      apply Prod.ext
      all_goals funext i; fin_cases i <;> rfl
    · intro v
      funext i
      fin_cases i <;> rfl
    · intro p q
      funext i
      fin_cases i <;> rfl
  · refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · ext i j
      fin_cases i <;> fin_cases j <;> decide
    · refine (Matrix.det_succ_row_zero (n := 3) _).trans ?_
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_fin_three,
        Matrix.submatrix_apply]
      decide
  · intro v
    refine ⟨v 0 * v 1 + v 2 * v 3, ?_⟩
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_succ]
    <;> ring
  · intro a b h
    have hp : 0 < a ^ 2 + b ^ 2 := by
      by_cases ha : a = 0
      · have hb : b ≠ 0 := by
          intro hb
          exact h (Prod.ext ha hb)
        nlinarith [sq_pos_of_ne_zero hb, sq_nonneg a]
      · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
    constructor <;> simp <;> nlinarith only [hp]
  · intro a₀ a₁ a₂ a₃
    norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_succ] <;> decide
