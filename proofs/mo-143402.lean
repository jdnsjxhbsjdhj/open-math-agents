import OMAStatements.S_mo_143402

open OMA.S_mo_143402

theorem OMA.solution : type_of% @OMA.S_mo_143402.main := by
  intro V _ _ f
  constructor
  · intro v
    simpa only [Real.norm_eq_abs] using f.le_opNorm v
  · intro C hC h
    apply f.opNorm_le_bound hC
    simpa only [Real.norm_eq_abs] using h
