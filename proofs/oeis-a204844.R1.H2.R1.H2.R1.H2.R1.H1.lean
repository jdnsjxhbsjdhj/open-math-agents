import OMAReductions.R_oeis_a204844_R1_H2_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a204844_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hp hlen
  have hmin : 10 ^ 12 ≤ p := (Nat.lt_digits_length_iff (by decide : 1 < 10) p).mp hlen
  exact (by decide : ¬ (10 : ℕ) ^ 12 ≤ 300) (hmin.trans hp) |>.elim
