import OMAStatements.S_mo_125193

open OMA.S_mo_125193

theorem OMA.solution : type_of% @OMA.S_mo_125193.main := by
  intro D hp hc
  have hz : ∀ l θ, D l θ = 0 := by
    intro l θ
    have e := map_real_smul (D l) (hc l) (θ / Real.pi) Real.pi
    simpa [smul_eq_mul, div_mul_cancel₀ _ Real.pi_ne_zero, hp] using e
  refine ⟨hz, ?_⟩
  intro m length angle L h
  apply tendsto_nhds_unique h
  simp only [hz, Finset.sum_const_zero]
  exact tendsto_const_nhds
