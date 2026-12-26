import OMAStatements.S_mo_429634


theorem OMA.solution : type_of% @OMA.S_mo_429634.main := by
  intro x y h
  exact ⟨by grind, fun h => by grind [h (1 - max |x| |y|) 0], by grind⟩
