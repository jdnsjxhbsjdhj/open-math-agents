import OMAStatements.S_mo_280787
open Real

theorem OMA.solution : type_of% @OMA.S_mo_280787.main := by
  intro m₁ m₂ u v
  refine ⟨((((((hasDerivAt_cos 0).const_mul u).fun_add ((hasDerivAt_sin 0).const_mul v)).fun_pow 2).const_mul m₁).fun_add
    (((((hasDerivAt_sin 0).const_mul (-u)).fun_add ((hasDerivAt_cos 0).const_mul v)).fun_pow 2).const_mul m₂)).div_const 2
    |>.congr_deriv ?_, by simp [sub_ne_zero, and_assoc]⟩
  simp
  ring
