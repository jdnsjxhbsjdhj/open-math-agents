import OMAStatements.S_mo_497035

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_497035.main := by
  intro G O hG hO g action rho ha hr
  let χ := Abelianization.lift (GeneralLinearGroup.det.comp (rho.comp action))
  have eval (x : G) : χ (Abelianization.of x) = GeneralLinearGroup.det (rho (action x)) :=
    rfl
  have onto : Function.Surjective χ := by
    intro u
    obtain ⟨M,hM⟩ := (GeneralLinearGroup.det_surjective
      (n := Fin (g+1)) (R := ℤ)) u
    obtain ⟨a,ea⟩ := hr M
    obtain ⟨x,ex⟩ := ha a
    exact ⟨Abelianization.of x, by rw [eval, ex, ea, hM]⟩
  obtain ⟨c,hc⟩ := onto (-1)
  refine ⟨χ, eval, onto, c, hc, ?_⟩
  intro y h
  have q := congrArg χ h
  rw [map_mul, hc] at q
  have e : (χ y : ℤ) * (χ y : ℤ) = -1 := congrArg Units.val q
  exact (show ¬ (0 : ℤ) ≤ -1 by decide) (e ▸ mul_self_nonneg (χ y : ℤ))
