import OMAStatements.S_mo_137193

theorem OMA.solution : type_of% @OMA.S_mo_137193.main := by
  intro f hf n
  exact (hf.contDiff).of_le le_top
