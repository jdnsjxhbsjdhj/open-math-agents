import OMAStatements.S_mo_429995

theorem OMA.solution : type_of% @OMA.S_mo_429995.main :=
  fun _ _ _ _ h _ => by rw [Matrix.trace_mul_cycle, h, one_mul]
