import OMAStatements.S_mo_290985

open OMA.S_mo_290985

theorem OMA.solution : type_of% @OMA.S_mo_290985.main := by
  intro q N
  induction N with
  | zero => simp [tri]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, tri, pow_add]
    have h := geom_sum_mul q (n+1)
    linear_combination -q ^ tri n * h
