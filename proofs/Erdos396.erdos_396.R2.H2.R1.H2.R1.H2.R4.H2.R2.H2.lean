import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R2
import Mathlib

/-! # Proof of `Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R4.H2.R2.H2` -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R2.H2 := by
  intro p q d _ hdig
  have hquot := Nat.div_mul_le_self (q % p ^ (d + 1)) (p ^ d)
  rw [pow_succ, Nat.mod_mul_right_div_self] at hquot
  rw [pow_succ]
  nlinarith [Nat.mul_le_mul_left (p ^ d) hdig, Nat.mul_le_mul_left 2 hquot]
