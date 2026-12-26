import OMAReductions.R_Erdos382_erdos_382_parts_i_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos382_erdos_382_parts_i_R1_H1_R1.H2 := by
  intro u hu
  let P := fun j : ℕ => Nat.nth Nat.Prime j ≤ u
  have hzero : P 0 := by simpa [P, Nat.nth_prime_zero_eq_two] using hu
  let i := Nat.findGreatest P u
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  refine ⟨i, Nat.findGreatest_le u, Nat.findGreatest_spec (Nat.zero_le u) hzero,
    ?_, Nat.nth_mem_of_infinite hinf (i + 1)⟩
  apply lt_of_not_ge
  intro h
  have hindex : i + 1 ≤ Nat.nth Nat.Prime (i + 1) :=
    Nat.le_nth (fun hf => (hinf hf).elim)
  exact Nat.findGreatest_is_greatest (P := P) (n := u) (Nat.lt_succ_self i)
    (hindex.trans h) h
