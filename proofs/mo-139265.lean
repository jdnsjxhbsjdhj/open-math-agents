import OMAStatements.S_mo_139265

theorem OMA.solution : type_of% @OMA.S_mo_139265.main := by
  intro r y
  have h : deriv (fun t : ℝ => t ^ (r + 2)) = fun t => (r + 2 : ℝ) * t ^ (r + 1) := by
    ext
    simp
  simp [h]
  ring
