import OMAStatements.S_mse_1730882
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1730882.main := by
  intro F E _ _ _ _ _
  refine ⟨IsGalois.card_aut_eq_finrank F E, ⟨IsGalois.intermediateFieldEquivSubgroup⟩, ?_, ?_⟩
  · intro K
    exact IsGalois.fixedField_fixingSubgroup K
  · intro H
    exact IntermediateField.fixingSubgroup_fixedField H
