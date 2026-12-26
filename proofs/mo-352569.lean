import OMAStatements.S_mo_352569

open OMA.S_mo_352569

theorem OMA.solution : type_of% @OMA.S_mo_352569.main := by
  intro G H I _ _ _ _ s t f r δ hf he gap
  obtain ⟨x, y, h⟩ := hf
  have b := gap (fun z => f z.1) r ⟨(x, 1), (y, 1), h⟩ (fun z => he z.1)
  linarith
