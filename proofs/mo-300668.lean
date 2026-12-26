import OMAStatements.S_mo_300668

open OMA.S_mo_300668

theorem OMA.solution : type_of% @OMA.S_mo_300668.main := by
  refine ⟨1, -1, ?_, ⟨Units.mk0 Complex.I Complex.I_ne_zero, ?_⟩⟩
  · rintro ⟨g, hg⟩
    have h : (g : ℝ) ^ 2 = -1 := by
      simpa using congrArg (fun u : ℝˣ => (u : ℝ)) hg
    nlinarith [sq_nonneg (g : ℝ)]
  · apply Units.ext
    change Complex.I ^ 2 * ((1 : ℝ) : ℂ) = ((-1 : ℝ) : ℂ)
    simp [Complex.I_sq]
