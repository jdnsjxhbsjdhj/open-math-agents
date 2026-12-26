import OMAStatements.S_mo_316937

open CategoryTheory OMA.S_mo_316937

theorem OMA.solution : type_of% @OMA.S_mo_316937.main := by
  intro x
  simp [curv, e₁, e₂, e₃, e₄]
  <;> ring
