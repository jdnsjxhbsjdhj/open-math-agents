import OMAReductions.R_oeis_a007366_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a007366.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @TurtlesMaster1

theorem OMA.solution : OMA.R_oeis_a007366_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hle _ _ hgt
  have hbig : 301 ≤ 10 ^ 10807 :=
    le_trans (by decide : 301 ≤ 10 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
  omega
