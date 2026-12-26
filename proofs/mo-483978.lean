import OMAStatements.S_mo_483978

-- Source: https://mathoverflow.net/questions/483978
-- Credit: @Kay0k1

theorem OMA.solution : type_of% @OMA.S_mo_483978.main := by
  intro d n _
  refine ⟨fun ⟨m, h⟩ => ⟨m, ?_⟩, fun ⟨m, e⟩ => ⟨m, fun t => ⟨0, by simp [e]; ring⟩⟩⟩
  by_contra hn
  obtain ⟨k, hk⟩ := h (1 / (2 * (n - d*m)))
  have : (n:ℝ) - d*m ≠ 0 := sub_ne_zero.2 (mod_cast hn)
  field_simp at hk
  norm_cast at hk
  omega
