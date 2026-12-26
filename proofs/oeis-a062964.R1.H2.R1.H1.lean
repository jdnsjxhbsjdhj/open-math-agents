import OMAReductions.R_oeis_a062964_R1_H2_R1
import Mathlib

open OMA.S_oeis_a062964

theorem OMA.solution : OMA.R_oeis_a062964_R1_H2_R1.H1 := by
  intro n k hnk
  have h16k : (0 : ℚ) < (16 : ℚ) ^ k := by positivity
  have h16n : (0 : ℚ) < (16 : ℚ) ^ n := by positivity
  have hpow : (16 : ℚ) ^ k = (16 : ℚ) ^ (k - n) * (16 : ℚ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hnk]
  rw [div_lt_div_iff₀ h16k h16n, hpow]
  constructor <;> intro h <;> nlinarith
