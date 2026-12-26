import OMAStatements.S_mo_240079

open OMA.S_mo_240079

theorem OMA.solution : type_of% @OMA.S_mo_240079.main := by
  intro k hk
  have hm : matST k = !![0, -1; 1, k] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matST, matS, Matrix.mul_apply, Fin.sum_univ_two]
  have hd : (matST k).det = 1 := by
    rw [hm, Matrix.det_fin_two]
    simp
  have ht : (matST k).trace = k := by
    rw [hm]
    simp [Matrix.trace, Fin.sum_univ_two]
  have hkr : (3 : ℝ) ≤ |(k : ℝ)| := by
    exact_mod_cast hk
  have habs : |(k : ℝ)| ^ 2 = (k : ℝ) ^ 2 := sq_abs _
  have ha : 0 < (k : ℝ) ^ 2 - 4 := by
    nlinarith
  have hs := Real.sq_sqrt ha.le
  have hs0 := Real.sqrt_nonneg ((k : ℝ) ^ 2 - 4)
  have hl : 1 < stretchFactor k := by
    unfold stretchFactor
    linarith
  refine ⟨hd, ht, hl, Real.log_pos hl, ?_, ?_, ?_⟩
  · unfold stretchFactor
    nlinarith
  · apply inv_eq_of_mul_eq_one_right
    unfold stretchFactor
    nlinarith
  · rw [ht]
    simpa only [neg_mul] using (integral_gaussian ((k : ℝ) ^ 2 - 4))
