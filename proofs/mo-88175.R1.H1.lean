import OMAReductions.R_mo_88175_R1


theorem OMA.solution : OMA.R_mo_88175_R1.H1 := by
  have hpid : IsPrincipalIdealRing (NumberField.RingOfIntegers ℚ) :=
    IsPrincipalIdealRing.of_surjective
      Rat.ringOfIntegersEquiv.symm.toRingHom
      Rat.ringOfIntegersEquiv.symm.surjective
  exact ⟨ℚ, inferInstance, inferInstance, NumberField.classNumber_eq_one_iff.mpr hpid⟩
