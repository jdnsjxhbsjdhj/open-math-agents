import OMAStatements.S_mse_3713941
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3713941.main := by
  refine ⟨hasSum_zeta_two, hasSum_zeta_four, ?_⟩
  rw [hasSum_zeta_two.tsum_eq, hasSum_zeta_four.tsum_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring
