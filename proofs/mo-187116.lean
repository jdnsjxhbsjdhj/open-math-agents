import OMAStatements.S_mo_187116
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_187116.main := by
  refine ⟨fun g hg => by omega, fun g hg => by omega, fun g hg => ?_⟩
  have h : (4 : ℚ) ≤ (g : ℚ) := by exact_mod_cast hg
  rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
  linarith
