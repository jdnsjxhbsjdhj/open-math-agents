import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R1
-- Credit: @weed1231
-- t = p * (t / p), so p ^ 2 = p * p ≤ p * (2 * (t / p)) = 2 * t.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro t p hd hc
  nlinarith [Nat.mul_le_mul_left p hc, Nat.mul_div_cancel' hd]
