import OMAStatements.S_mo_216025

theorem OMA.solution : type_of% @OMA.S_mo_216025.main := by
  intro T h
  simp [ComputablePred.computable_iff_re_compl_re', h]
