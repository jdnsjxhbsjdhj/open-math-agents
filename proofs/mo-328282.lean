import OMAStatements.S_mo_328282

open OMA.S_mo_328282

theorem OMA.solution : type_of% @OMA.S_mo_328282.main := by
  intro E _ _ _ _ _ K hK m X hX δ C hδ hC h p
  induction p with
  | zero => simp
  | succ p ih =>
    intro s u
    rw [Function.iterate_succ_apply', pow_succ', Nat.cast_succ, mul_assoc, add_one_mul, add_comm (_ * δ), ← add_assoc]
    exact (mul_le_mul_of_nonneg_left (ih _ u) hC.le).trans (h s _)
