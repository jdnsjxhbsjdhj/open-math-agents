import OMAReductions.R_oeis_a237531_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a237531_R1_H2_R1.H1 := by
  intro n _ hu hl
  exact ((Nat.not_lt_of_ge (show n ≤ 1005 from le_trans hu (by decide))) hl).elim
