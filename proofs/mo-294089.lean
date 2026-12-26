import OMAStatements.S_mo_294089

open OMA.S_mo_294089

theorem OMA.solution : type_of% @OMA.S_mo_294089.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k K V G _ _ _ _ _ _ _ ρ
    refine ⟨?_, ?_, ?_⟩
    · rw [map_one]
      simp
      rfl
    · intro g h
      rw [map_mul]
      change ((ρ g).comp (ρ h)).baseChange K = _
      exact LinearMap.baseChange_comp _ _
    · exact Module.finrank_baseChange
  · intro K V G _ _ _ _ ρ χ p q
    refine ⟨?_, ?_, ?_⟩
    · simpa using (show (1 : V →ₗ[K] V) = LinearMap.id from rfl)
    · intro g h
      rw [map_mul, map_mul, mul_zpow, Units.val_mul]
      change (_ • (ρ g).comp (ρ h)) = _
      ext v
      simp [LinearMap.comp_apply, map_smul, smul_smul, mul_comm]
    · intro g
      rw [smul_smul, zpow_add, Units.val_mul, mul_comm]
  · intro K V W G _ _ _ _ _ _ ρ σ e equiv v
    constructor
    · intro hv g
      rw [← equiv, hv g]
    · intro hv g
      apply e.injective
      rw [equiv, hv g]
