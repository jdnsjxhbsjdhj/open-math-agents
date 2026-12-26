import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @TurtlesMaster1

theorem OMA.solution :
    OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hle _ _ _ _ _ h98 _ _ _ _ hdiv
  have h1 : 3 * 2 ^ n.primeFactors.card ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdiv
  have h2 : 2 ^ 10 ≤ 2 ^ n.primeFactors.card := Nat.pow_le_pow_right (by decide) (by omega)
  omega
