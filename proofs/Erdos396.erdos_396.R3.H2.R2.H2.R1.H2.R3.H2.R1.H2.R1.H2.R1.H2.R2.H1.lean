import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R2
-- Credit: @weed1231
-- Kummer (Mathlib: Nat.factorization_choose) with b = 2 m + 1 > log_p (2 m).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro p m hp
  have hb : Nat.log p (m + m) < m + m + 1 :=
    Nat.lt_succ_of_le (Nat.log_le_self p (m + m))
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [Nat.factorization_choose' hp hb]
  simp only [two_mul, le_refl]
