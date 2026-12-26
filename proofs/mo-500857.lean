import OMAStatements.S_mo_500857

-- Source: https://mathoverflow.net/questions/500857
-- Credit: @Kay0k1

theorem OMA.solution : type_of% @OMA.S_mo_500857.main := by
  grind [Matrix.trace_mul_cycle, Matrix.trace_add]
