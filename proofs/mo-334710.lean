import OMAStatements.S_mo_334710
import Mathlib

-- Problem: mo-334710
-- Upstream: https://mathoverflow.net/questions/334710
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_334710.main := by
  intro K _ _ θ
  constructor
  · intro h
    have e := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h
    refine ⟨?_, minpoly.monic h, e⟩
    rw [e]
    exact (minpoly.monic h).map _
  · constructor
    · intro h
      exact ⟨minpoly ℤ θ, minpoly.monic h,
        (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h).symm⟩
    · rintro ⟨f, hf, he⟩
      refine ⟨f, hf, ?_⟩
      have hz := minpoly.aeval ℚ θ
      rw [← he, Polynomial.aeval_map_algebraMap] at hz
      exact hz
