import OMAStatements.S_mo_239833

theorem OMA.solution : type_of% @OMA.S_mo_239833.main := by
  intro a q x b hq
  simp [mul_add, hq, add_right_comm]
