import OMAStatements.S_mo_182776

open OMA.S_mo_182776

theorem OMA.solution : type_of% @OMA.S_mo_182776.main := by
  intro V iv mv ω halt
  let A := (2 : ℂ)⁻¹ • ω
  refine ⟨A, ?_⟩
  intro x u v
  have deriv : ∀ w : V, fderiv ℂ (fun y => A y w) x = A.flip w := by
    intro w
    exact (A.flip w).hasFDerivAt.fderiv
  have h := halt (u+v)
  simp only [map_add, ContinuousLinearMap.add_apply, halt, zero_add, add_zero] at h
  rw [deriv,deriv]
  simp only [ContinuousLinearMap.flip_apply, A, ContinuousLinearMap.smul_apply, smul_eq_mul]
  linear_combination -h / 2
