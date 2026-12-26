import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R3_H2_R3
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R1.H2.R3.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R1.H2.R3.H2.R3
-- Credit: @weed1231
-- m % p ^ (r + 1) = m % p ^ r + p ^ r * (m / p ^ r % p) ≥ p ^ r * (m / p ^ r % p).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R3_H2_R3.H1 := by
  intro p m r hd
  rw [Nat.mod_pow_succ, pow_succ]
  calc
    _ ≤ p ^ r * (2 * (m / p ^ r % p)) := Nat.mul_le_mul_left _ hd
    _ = 2 * (p ^ r * (m / p ^ r % p)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
