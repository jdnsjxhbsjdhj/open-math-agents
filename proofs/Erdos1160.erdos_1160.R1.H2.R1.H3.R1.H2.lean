import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R1.H2 := by
  intro m hm
  cases m with
  | zero => omega
  | succ k =>
      simpa [Nat.pow_succ, Nat.mul_comm] using
        OMA.R_Erdos1160_erdos_1160_R1.g_le_g_two_mul (2 ^ k)
