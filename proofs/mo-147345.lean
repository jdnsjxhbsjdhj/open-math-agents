import OMAStatements.S_mo_147345

theorem OMA.solution : type_of% @OMA.S_mo_147345.main := by
  intro n H p hH hd hp t
  refine is_const_of_deriv_eq_zero (.fun_sum fun i _ => hd i) (fun s => ?_) t 0
  rw [deriv_fun_sum fun i _ => hd i s]
  simp only [hp, Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, hH]
