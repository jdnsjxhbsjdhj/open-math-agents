import OMAStatements.S_mo_484643

open OMA.S_mo_484643

theorem OMA.solution : type_of% @OMA.S_mo_484643.main := by
  intro S
  have hzero : IsOrdinal ∅ := by
    simp [IsOrdinal]
  have hmem := (S.coreK_spec ∅).1.2.1 ∅ hzero
  exact ((S.coreK_spec ∅).2.1 hmem).elim
