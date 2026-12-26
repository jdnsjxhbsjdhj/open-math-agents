import OMAStatements.S_mo_238573

open OMA.S_mo_238573

private theorem sumX (x : primX) : x.1 0 + x.1 1 + x.1 2 = 0 := by
  have h := x.property
  change bX h2Vec x.1 = 0 at h
  simpa [bX, h2Vec] using h

private theorem sumF (x : primF) : x.1 0 + x.1 1 = x.1 2 := by
  have h := x.property
  change bF gVec x.1 = 0 at h
  simp [bF, gVec] at h
  linarith

private def equivXF : primX ≃ₗ[ℤ] primF where
  toFun x := ⟨![x.1 0, x.1 2, x.1 0 + x.1 2], by
    change bF gVec _ = 0
    simp [bF, gVec]
    ring⟩
  invFun x := ⟨![x.1 0, -(x.1 0 + x.1 1), x.1 1], by
    change bX h2Vec _ = 0
    simp [bX, h2Vec]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    fin_cases i <;> simp
    linarith [sumX x]
  right_inv x := by
    apply Subtype.ext
    funext i
    fin_cases i <;> simp
    exact sumF x
  map_add' x y := by
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [add_add_add_comm]
  map_smul' c x := by
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [mul_add]

theorem OMA.solution : type_of% @OMA.S_mo_238573.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide⟩
  · refine ⟨by decide, by decide, ?_, by decide⟩
    intro v
    refine ⟨v 1 + v 0 - v 2, ?_⟩
    simp [bF, gVec]
    ring
  · refine ⟨by simp [primX, bX, h2Vec], by simp [primX, bX, h2Vec],
      by simp [primF, bF, gVec], by simp [primF, bF, gVec], ?_, ?_,
      by decide, by decide, by decide, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> decide
    · ext i j
      fin_cases i <;> fin_cases j <;> decide
    all_goals
      rw [Matrix.det_fin_three]
      decide
  · refine ⟨equivXF, ?_, ?_, ?_⟩
    · intro x y
      have hx : x.1 1 = -(x.1 0 + x.1 2) := by linarith [sumX x]
      have hy : y.1 1 = -(y.1 0 + y.1 2) := by linarith [sumX y]
      simp [equivXF, bF, bX, hx, hy]
      ring
    · apply Subtype.ext
      funext i
      fin_cases i <;> decide
    · apply Subtype.ext
      funext i
      fin_cases i <;> decide
  · intro R _ h
    constructor
    · convert h using 1
      simp only [gramA2, Matrix.det_fin_two]
      change ((2 : ℤ) : R) * ((2 : ℤ) : R) -
        ((-1 : ℤ) : R) * ((-1 : ℤ) : R) = 3
      norm_num
    · rcases h with ⟨unit, hu⟩
      intro v
      let c : R := (v 0 + v 1 + v 2) * (↑unit⁻¹ : R)
      have hc : c * 3 = v 0 + v 1 + v 2 := by
        rw [← hu]
        simp [c, mul_assoc]
      refine ⟨fun i => v i - c, c, ?_, ?_⟩
      · linear_combination -hc
      · funext i
        fin_cases i <;> simp
  · intro k _ h
    constructor
    · intro x hx
      funext i
      have hi := Or.resolve_left (mul_eq_zero.mp (hx i)) h
      rw [pow_two] at hi
      exact (mul_eq_zero.mp hi).elim id id
    · intro s t u
      simp [fermatCubic, Fin.sum_univ_succ]
      ring
