import OMAStatements.S_mo_134353

/-!
Source: https://mathoverflow.net/questions/134353
Credit: @Kay0k1

Fermat cubic only: the normalized squared gradient of the defining cubic is nonconstant, ruling out a constant gradient-ratio ansatz by two real projective points. No construction of the Calabi metric or differential-geometric implication.
-/

theorem OMA.solution : type_of% @OMA.S_mo_134353.main := by
  rintro ⟨k,h⟩
  have u := h 1 (-1) 0 0 (by norm_num)
  have v := h 1 (-1) 1 (-1) (by norm_num)
  norm_num at u v
  linarith
