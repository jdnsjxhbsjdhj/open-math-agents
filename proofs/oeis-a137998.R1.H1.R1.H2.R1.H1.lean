import OMAReductions.R_oeis_a137998_R1_H1_R1_H2_R1

-- Step oeis-a137998.R1.H1.R1.H2.R1.H1
-- Credit: @TurtlesMaster1

theorem OMA.solution : OMA.R_oeis_a137998_R1_H1_R1_H2_R1.H1 := by
  intro n hle _ hmem
  rw [Nat.mod_eq_of_lt (by omega : n < 15625)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  omega
