import OMAReductions.R_oeis_a048161_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a048161_R1_H2_R1.H1 := by
  refine ⟨⟨1361, le_rfl, by norm_num, ⟨680, by norm_num⟩, by norm_num⟩, fun k => ⟨⟨k, rfl⟩, ?_⟩⟩
  have hEq : (2 * k + 1) ^ 2 + 1 = 2 * (2 * k ^ 2 + 2 * k + 1) := by ring
  rw [hEq, Nat.mul_div_right _ (by decide : 0 < 2)]
