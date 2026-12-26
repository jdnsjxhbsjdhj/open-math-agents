import OMAReductions.R_Erdos242_erdos_242_R1_H1_R3_H1_R1

-- Step Erdos242.erdos_242.R1.H1.R3.H1.R1.H1
-- Credit: @TurtlesMaster1

theorem OMA.solution : OMA.R_Erdos242_erdos_242_R1_H1_R3_H1_R1.H1 := by
  intro p hle hp hm24 hp3 h3p1 hp7 _ _
  exfalso
  have hcases :
      p = 1 ∨ p = 25 ∨ p = 49 ∨ p = 73 ∨ p = 97 ∨ p = 121 ∨ p = 145 ∨
      p = 169 ∨ p = 193 ∨ p = 217 ∨ p = 241 ∨ p = 265 ∨ p = 289 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Nat.not_prime_one hp
  · rcases hp.eq_one_or_self_of_dvd 5 (by decide) with h | h <;> omega
  · rcases hp.eq_one_or_self_of_dvd 7 (by decide) with h | h <;> omega
  · have := h3p1 5 (by decide) (by decide); omega
  · have := hp3 5 (by decide) (by decide); omega
  · rcases hp.eq_one_or_self_of_dvd 11 (by decide) with h | h <;> omega
  · rcases hp.eq_one_or_self_of_dvd 5 (by decide) with h | h <;> omega
  · rcases hp.eq_one_or_self_of_dvd 13 (by decide) with h | h <;> omega
  · have := h3p1 5 (by decide) (by decide); omega
  · rcases hp.eq_one_or_self_of_dvd 7 (by decide) with h | h <;> omega
  · have := hp7 31 (by decide) (by decide); omega
  · rcases hp.eq_one_or_self_of_dvd 5 (by decide) with h | h <;> omega
  · rcases hp.eq_one_or_self_of_dvd 17 (by decide) with h | h <;> omega
