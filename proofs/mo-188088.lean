import OMAStatements.S_mo_188088

open OMA.S_mo_188088

theorem OMA.solution : type_of% @OMA.S_mo_188088.main := by
  intro G C _ _ T h a w
  induction w with
  | nil => simp
  | cons g w ih =>
    simp only [List.cons_append, List.reverse_cons, List.map_append,
      List.map_cons, List.map_nil, ← List.append_assoc, List.prod_cons,
      mul_smul, h g]
    rw [List.prod_append, ih]
    simp [mul_assoc]
