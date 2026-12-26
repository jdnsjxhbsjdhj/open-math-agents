import OMAReductions.R_oeis_a027699_R1_H2_R1
import Mathlib

open OMA.S_oeis_a027699

theorem OMA.solution : OMA.R_oeis_a027699_R1_H2_R1.H1 := by
  constructor
  · intro m hm1 hm2
    interval_cases m <;> decide
  · intro m hm
    have hpow : 2 ^ 1 ≤ m + 1 := by omega
    have hlog : 1 ≤ Nat.log 2 (m + 1) := Nat.le_log_of_pow_le (by decide : 1 < 2) hpow
    exact max_eq_right hlog
