import OMAStatements.S_arxiv_2403_11242

open OMA.S_arxiv_2403_11242

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_11242.main := by
  intro εinf ωp ω₀ hε hp _
  have hpSq : 0 < ωp ^ 2 := pow_pos hp 2
  have hSum : 0 < ωp ^ 2 + ω₀ ^ 2 := add_pos_of_pos_of_nonneg hpSq (sq_nonneg ω₀)
  have hRoot := Real.sqrt_pos.mpr hSum
  have hRootSq := Real.sq_sqrt hSum.le
  ext ω
  change (0 < ω ∧ ω₀ ^ 2 ≠ ω ^ 2 ∧ losslessPermittivity εinf ωp ω₀ ω = 0) ↔
    ω = Real.sqrt (ωp ^ 2 + ω₀ ^ 2)
  constructor
  · rintro ⟨hω, hDomain, hZero⟩
    unfold losslessPermittivity at hZero
    have hCancel := (mul_eq_zero.mp hZero).resolve_left hε.ne'
    have hDiv : ωp ^ 2 / (ω₀ ^ 2 - ω ^ 2) = -1 := by linarith
    have hMul := (div_eq_iff (sub_ne_zero.mpr hDomain)).mp hDiv
    have hSquares : ω ^ 2 = (Real.sqrt (ωp ^ 2 + ω₀ ^ 2)) ^ 2 := by
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hSquares with h | h
    · exact h
    · linarith
  · rintro rfl
    have hDomain : ω₀ ^ 2 ≠ (Real.sqrt (ωp ^ 2 + ω₀ ^ 2)) ^ 2 := by
      intro h
      linarith
    refine ⟨hRoot, hDomain, ?_⟩
    have hDiv : ωp ^ 2 / (ω₀ ^ 2 - (Real.sqrt (ωp ^ 2 + ω₀ ^ 2)) ^ 2) = -1 := by
      apply (div_eq_iff (sub_ne_zero.mpr hDomain)).mpr
      linarith
    simp [losslessPermittivity, hDiv]
