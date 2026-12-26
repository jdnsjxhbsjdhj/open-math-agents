import OMAReductions.R_oeis_a089654_R1_H2_R2_H2_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a089654_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro n _ hhi _ _ _ hbig
  have h1 : 2 ^ 10 ≤ 2 ^ 58 := Nat.pow_le_pow_right (by decide) (by decide)
  have h2 : 2 ^ 10 + 59 < 2 * n + 1 := lt_of_le_of_lt (Nat.add_le_add_right h1 59) hbig
  have h3 : 2 * n + 1 ≤ 2 * 319 + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hhi) 1
  exact absurd (lt_of_lt_of_le h2 h3) (by decide)
