import OMAStatements.S_mo_396578

theorem OMA.solution : type_of% @OMA.S_mo_396578.main := by
  intro p hp hlo
  have h : p = 5 ∨ p = 7 ∨ 11 ≤ p := by
    by_cases h : p < 11
    · interval_cases p <;> first | decide | exact False.elim ((by decide : ¬ _) hp)
    · omega
  unfold OMA.S_mo_396578.genusX0
  split_ifs <;> omega
