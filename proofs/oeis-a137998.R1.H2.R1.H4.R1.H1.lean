import OMAReductions.R_oeis_a137998_R1_H2_R1_H4_R1

/-!
Proof of `oeis-a137998.R1.H2.R1.H4.R1.H1`.
For `n ≤ 302`, `n % 625 = n ≤ 302`, which cannot lie in the residue list whose
minimum element is `460`, so the statement holds vacuously.
-/

theorem OMA.solution : OMA.R_oeis_a137998_R1_H2_R1_H4_R1.H1 := by
  intro n _ hhi hmem _
  rw [Nat.mod_eq_of_lt (by omega)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  omega
