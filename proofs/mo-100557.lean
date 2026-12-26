import OMAStatements.S_mo_100557

open OMA.S_mo_100557

theorem OMA.solution : type_of% @OMA.S_mo_100557.main := by
  intro x y hx hy
  constructor
  · apply Prod.ext <;> simp only [X, Y, Z] <;> field_simp <;> ring
  · intro h
    have e := congrArg Prod.fst h
    simp only [X, Y] at e
    field_simp at e
    nlinarith [mul_pos hx hy, mul_pos (sq_pos_of_pos hx) hy]
