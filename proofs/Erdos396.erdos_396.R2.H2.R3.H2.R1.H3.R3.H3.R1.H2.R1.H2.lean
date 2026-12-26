import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3_H3_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R3.H3.R1.H2.R1.H2: the digit of n at p^(r+1) is at least p/2, and n mod p^(r+2) contains that digit times p^(r+1) (Nat.mod_pow_succ)
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3_H3_R1_H2_R1.H2 := by
  intro n p r hp h
  rw [Nat.div_div_eq_div_mul, ← pow_succ'] at h
  rw [Nat.mod_pow_succ, pow_succ p (r + 1)]
  nlinarith [Nat.mul_le_mul_left (p ^ (r + 1)) h,
    Nat.zero_le (n % p ^ (r + 1))]
