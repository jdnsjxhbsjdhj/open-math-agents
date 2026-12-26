import OMAReductions.R_mse_3219050_R1_H3_R1_H2_R1_H3_R1

-- Step mse-3219050.R1.H3.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction mse-3219050.R1.H3.R1.H2.R1.H3.R1
-- After the congruence filters only n = 105, 249, 285 remain; each has a small factor.

theorem OMA.solution : OMA.R_mse_3219050_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro n h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 hp hq
  have key : n = 105 ∨ n = 249 ∨ n = 285 := by
    interval_cases n <;> omega
  rcases key with rfl | rfl | rfl
  · have := Nat.Prime.eq_one_or_self_of_dvd hq 293 (by norm_num)
    norm_num at this
  · have := Nat.Prime.eq_one_or_self_of_dvd hq 107 (by norm_num)
    norm_num at this
  · rcases Nat.Prime.eq_one_or_self_of_dvd hq 337
      (Nat.dvd_of_mod_eq_zero (by decide +kernel)) with h | h
    · omega
    · exact absurd h (by decide +kernel)
