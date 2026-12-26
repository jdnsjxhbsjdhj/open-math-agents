import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R3_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R3.H2.R1
-- Credit: @weed1231
-- m % p ^ (r + 1) = m % p ^ r + p ^ r * (m / p ^ r % p) ≥ p ^ r * (m / p ^ r % p).
-- Same argument as the digit_carry lemma of reduction Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R1.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R3_H2_R1.H1 := by
  intro p m r hd
  rw [Nat.mod_pow_succ]
  nlinarith [pow_succ p r, Nat.mul_le_mul_left (p ^ r) hd,
    Nat.le_add_left (p ^ r * (m / p ^ r % p)) (m % p ^ r)]
