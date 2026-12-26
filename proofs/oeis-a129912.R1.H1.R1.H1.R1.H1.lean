import OMAReductions.R_oeis_a129912_R1_H1_R1_H1_R1

-- Step oeis-a129912.R1.H1.R1.H1.R1.H1
-- Credit: @TurtlesMaster1

theorem OMA.solution : OMA.R_oeis_a129912_R1_H1_R1_H1_R1.H1 := by
  intro p hle hp hgt hm6 hforb
  have hcases : p = 259 ∨ p = 265 ∨ p = 271 ∨ p = 277 ∨ p = 283 ∨ p = 289 ∨ p = 295 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hp.eq_one_or_self_of_dvd 7 (by decide) with h | h <;> omega
  · rcases hp.eq_one_or_self_of_dvd 5 (by decide) with h | h <;> omega
  · exact absurd (by decide +kernel : (271 - 2).Prime) (hforb 2 (by decide))
  · exact absurd (by decide +kernel : (277 - 6).Prime) (hforb 6 (by decide))
  · exact absurd (by decide +kernel : (283 - 6).Prime) (hforb 6 (by decide))
  · rcases hp.eq_one_or_self_of_dvd 17 (by decide) with h | h <;> omega
  · rcases hp.eq_one_or_self_of_dvd 5 (by decide) with h | h <;> omega
