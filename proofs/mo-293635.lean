import OMAStatements.S_mo_293635
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_293635.main := by
  intro Ω _ μ _ f hf hsq
  simpa [Real.sqrt_eq_rpow] using integral_mul_norm_le_Lp_mul_Lq .two_two
    (memLp_const (1 : ℝ)) (by simpa using (memLp_two_iff_integrable_sq hf).2 hsq)
