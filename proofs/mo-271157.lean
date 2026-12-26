import OMAStatements.S_mo_271157

open OMA.S_mo_271157

theorem OMA.solution : type_of% @OMA.S_mo_271157.main := by
  intro E _ _ _ F u g hF hu
  have hderiv : ∀ t : ℝ, HasDerivAt (F ∘ u) (-‖g t‖ ^ 2) t := by
    intro t
    have h := (hF t).hasFDerivAt.comp_hasDerivAt t (hu t)
    simpa [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq] using h
  refine ⟨hderiv, antitone_of_deriv_nonpos (fun t => (hderiv t).differentiableAt) ?_⟩
  intro t
  rw [(hderiv t).deriv]
  exact neg_nonpos.mpr (sq_nonneg _)
