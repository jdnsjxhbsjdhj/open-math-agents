import OMAStatements.S_arxiv_2305_12968

open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_12968.main := by
  intro r
  dsimp only
  generalize star r = s
  constructor
  · rw [Matrix.mul_fin_two]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · intro hd
    have hd' : 1 - s * r ≠ 0 := by simpa only [mul_comm s r] using hd
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp [hd, hd'] <;> ring
