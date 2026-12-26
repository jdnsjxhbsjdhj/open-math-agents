import OMAStatements.S_mo_439285

/-!
Source: https://mathoverflow.net/questions/439285
Credit: @Kay0k1
-/

theorem OMA.solution : type_of% @OMA.S_mo_439285.main := by
  intro V0 V1 V2 _ _ _ _ _ _ _ _ _ d0 d1 hcomp Δ
  have hc := LinearMap.range_le_ker_iff.2 hcomp
  have hker : Δ.ker = d1.ker ⊓ d0.adjoint.ker := by
    ext x
    simp [Δ, OMA.S_mo_439285.hodgeLaplacian]
    refine ⟨fun h => ?_, fun h => by simp [h]⟩
    simpa [inner_add_left, ← LinearMap.adjoint_inner_right d0 _ x, LinearMap.adjoint_inner_left d1,
      add_eq_zero_iff_of_nonneg, sq_nonneg, and_comm] using congrArg (inner ℝ · x) h
  rw [← d1.orthogonal_ker]
  refine ⟨hker, ?_⟩
  rw [← d0.orthogonal_range] at hker
  have h2 := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hc
  rw [inf_comm, ← hker, sup_comm] at h2
  refine ⟨fun u hu v hv => inner_eq_zero_symm.1 ((hker.le hu).2 v hv), fun u hu w hw => hw u (hker.le hu).1,
    fun v hv w hw => hw v (hc hv), h2 ▸ (Submodule.isCompl_orthogonal _).sup_eq_top, ?_⟩
  rw [← LinearMap.ker_eq_bot, hker]
  exact ⟨fun h => h ▸ Submodule.inf_orthogonal_eq_bot _, fun h => h2 ▸ hker ▸ h ▸ bot_sup_eq _⟩
