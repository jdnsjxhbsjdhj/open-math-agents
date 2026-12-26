import OMAStatements.S_mo_231101

open OMA.S_mo_231101

theorem OMA.solution : type_of% @OMA.S_mo_231101.main := by
  constructor
  · rintro ⟨r,c,s⟩
    simp [q, tw, line, step, Function.iterate_succ_apply]
    <;> ring_nf <;> simp
  · intro n hn hm
    interval_cases n <;> exact ⟨(1,0,0), by decide⟩
