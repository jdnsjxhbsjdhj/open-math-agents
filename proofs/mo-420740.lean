import OMAStatements.S_mo_420740

-- Problem: mo-420740
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_420740

namespace FiniteEtaleFields

variable (K L : Type) [Field K] [Field L] [Algebra K L] [Algebra.IsSeparable K L]

theorem etale_iff_finite : Algebra.Etale K L ↔ Module.Finite K L := by
  constructor
  · intro h
    exact Algebra.FormallyUnramified.finite_of_free K L
  · intro h
    exact ⟨Algebra.FormallyEtale.of_isSeparable K L,
      Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

theorem indFinite : IndFiniteEtale K L := by
  intro s
  let E := IntermediateField.adjoin K (s : Set L)
  have hfin : Module.Finite K E :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsSeparable.isSeparable K x).isIntegral
  have hsep := Algebra.IsSeparable.of_algHom K L E.val
  exact ⟨E, fun _ hx => IntermediateField.subset_adjoin K _ hx,
    hfin, (etale_iff_finite K E).mpr hfin⟩

theorem closure_not_finite [Finite K] : ¬ Module.Finite K (AlgebraicClosure K) := by
  intro h
  have : Finite (AlgebraicClosure K) := Module.finite_of_finite K
  exact not_finite (AlgebraicClosure K)

end FiniteEtaleFields

open FiniteEtaleFields

theorem OMA.solution : type_of% @OMA.S_mo_420740.main := by
  constructor
  · intro K L _ _ _ _
    exact ⟨indFinite K L, etale_iff_finite K L⟩
  · intro K _ _
    exact ⟨indFinite K (AlgebraicClosure K),
      Algebra.FormallyEtale.of_isSeparable K (AlgebraicClosure K),
      fun h => closure_not_finite K ((etale_iff_finite K (AlgebraicClosure K)).mp h)⟩
