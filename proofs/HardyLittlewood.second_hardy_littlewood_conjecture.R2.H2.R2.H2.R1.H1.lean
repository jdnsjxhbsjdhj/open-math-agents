import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H2_R2_H2_R1

theorem OMA.solution :
    OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H2_R2_H2_R1.H1 := by
  intro x y hx hy hsq
  have hmul : 69 * 69 ≤ y * y := Nat.mul_le_mul hy hy
  rw [pow_two] at hsq
  omega
