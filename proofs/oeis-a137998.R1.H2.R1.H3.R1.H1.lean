import OMAReductions.R_oeis_a137998_R1_H2_R1_H3_R1

/-!
Vacuous proof of `OMA.R_oeis_a137998_R1_H2_R1_H3_R1.H1`: every `n ≤ 302` has
`n % 625 = n ≤ 302`, whereas every residue in the target list is at least `325`.
-/

theorem OMA.solution : OMA.R_oeis_a137998_R1_H2_R1_H3_R1.H1 := by
  intro n _ hhi hmem _
  rw [Nat.mod_eq_of_lt (by omega)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  omega
