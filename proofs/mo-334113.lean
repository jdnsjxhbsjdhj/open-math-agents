import OMAStatements.S_mo_334113
open OMA.S_mo_334113
set_option maxRecDepth 100000 in
lemma card_two : (board 2).card = 85 := by decide +kernel
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334113.main) := by
  intro h
  have := h 2
  rw [card_two] at this
  norm_num at this
