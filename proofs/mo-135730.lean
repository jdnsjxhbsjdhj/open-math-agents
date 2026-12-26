import OMAStatements.S_mo_135730
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_135730.main := by
  intro A B _ _ f
  refine ⟨fun T S => Submonoid.map_le_iff_le_comap.symm, fun S₁ S₂ => Submonoid.comap_inf S₁ S₂ f,
    fun x hx => Real.log_nonneg_iff hx, fun r x hx => ?_, ?_⟩
  · rw [Real.le_log_iff_exp_le hx, Real.log_le_iff_le_exp hx]
  · have h : (0 : ℝ) < Real.log (1 + 1) := Real.log_pos (by norm_num)
    rw [Real.log_one, add_zero]
    exact h.ne'
