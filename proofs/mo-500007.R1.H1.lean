import OMAReductions.R_mo_500007_R1
import Mathlib

-- Credit: @bigdegenenergy

open ArithmeticFunction

theorem OMA.solution : OMA.R_mo_500007_R1.H1 := by
  intro k inst z hz
  obtain ⟨C, hC⟩ := vonMangoldt.LSeries_residueClass_lower_bound hz
  refine ⟨(k.totient : ℝ)⁻¹, inv_pos.mpr (by exact_mod_cast k.totient.pos_of_neZero), C, ?_⟩
  exact fun x hx ↦ hC hx
