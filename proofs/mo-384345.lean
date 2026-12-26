import OMAStatements.S_mo_384345

/- Criterion on a finite family of product cycles modulo rational equivalence. Dual intersection tests factoring through realization force injectivity on their span, even without generation of the full Chow group. Existence of dual tests for all cycles remains open here. -/
theorem OMA.solution : type_of% @OMA.S_mo_384345.main := by
  intro ι A H _ _ _ _ _ _ cl z test dual a b h
  have he : a = b := by
    funext j
    have hj := congrArg (test j) h
    simpa [map_sum, map_smul, dual, Finset.sum_ite_eq, mul_ite] using hj
  exact ⟨he, by rw [he]⟩
