import OMAStatements.S_mo_286023
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_286023.main := by
  intro R _ _ _ m
  refine ⟨?_, ?_, ?_⟩
  · haveI : IsHausdorff m R := inferInstance
    exact AdicCompletion.of_injective m R
  · intro k
    exact AdicCompletion.eval_surjective m R k
  · intro α P hP h
    exact IsIntegrallyClosed.isIntegral_iff.mp ⟨P, hP, h⟩
