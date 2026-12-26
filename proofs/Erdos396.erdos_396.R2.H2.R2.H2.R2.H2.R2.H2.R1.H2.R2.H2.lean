import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R2.H2 := by
  intro p c r hp h
  rw [Nat.mod_pow_succ, pow_succ]
  nlinarith [Nat.mul_le_mul_left (p ^ r) h, Nat.zero_le (c % p ^ r)]
