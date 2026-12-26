import OMAStatements.S_mo_157952

-- Credit: @pankajarm

open OMA.S_mo_157952
open MeasureTheory MeasureTheory.Measure TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_157952.main := by
  intro G _ _ _ _ _ _ K₀
  refine ⟨inferInstance, haarMeasure_self, ?_⟩
  intro μ _ _
  exact (haarMeasure_eq_iff K₀ μ).symm
