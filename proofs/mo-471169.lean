import OMAStatements.S_mo_471169

theorem OMA.solution : type_of% @OMA.S_mo_471169.main := by
  intro s ε hs f hf X D x
  have hd := ((hasDerivAt_id' x).const_mul (ε / s)).mul (hf x).hasDerivAt
  change ε * s * deriv ((fun y => ε / s * y) * f) x -
    ε / s * x * (ε * s * deriv f x) = _
  rw [hd.deriv]
  field_simp
  ring
