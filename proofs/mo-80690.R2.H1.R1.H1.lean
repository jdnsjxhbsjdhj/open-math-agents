import OMAReductions.R_mo_80690_R2_H1_R1

-- Step mo-80690.R2.H1.R1.H1
-- Credit: @TurtlesMaster1

theorem OMA.solution : OMA.R_mo_80690_R2_H1_R1.H1 := by
  intro p hle hp hmem
  rw [Nat.mod_eq_of_lt (by omega : p < 9240)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | hrest
  · exact absurd hp Nat.not_prime_one
  · rcases hp.eq_one_or_self_of_dvd 13 (by decide) with h | h <;> omega
  · rcases hp.eq_one_or_self_of_dvd 17 (by decide) with h | h <;> omega
  · rcases hrest with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals omega
