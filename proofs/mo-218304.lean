import OMAStatements.S_mo_218304

theorem OMA.solution : type_of% @OMA.S_mo_218304.main :=
  fun _ _ _ _ h => (hensels_lemma h).imp (by tauto)
