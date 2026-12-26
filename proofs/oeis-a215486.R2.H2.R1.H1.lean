import OMAReductions.R_oeis_a215486_R2_H2_R1

-- Step oeis-a215486.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a215486.R2.H2.R1
-- Credit: @<handle>
-- H1 := ∀ n : ℕ, 400 < n → n ≤ 700 → Odd n → ¬ n.Prime → Squarefree n → n % 3 = 1 →     (n - 1) % Nat.totient n ≠ 0

theorem OMA.solution : OMA.R_oeis_a215486_R2_H2_R1.H1 := by
  have key : (List.range 701).all (fun n => decide (n ≤ 400) || n % 2 == 0 ||
      (n - 1) % Nat.totient n != 0 ||
      (List.range n).all (fun d => decide (d < 2) || n % d != 0)) = true := by
    decide +kernel
  unfold OMA.R_oeis_a215486_R2_H2_R1.H1
  intro n h1 h2 hodd hnp _ _
  rw [List.all_eq_true] at key
  have hk := key n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq,
    List.all_eq_true, List.mem_range] at hk
  rcases hk with ((hk | hk) | hk) | hk
  · omega
  · obtain ⟨k, hk'⟩ := hodd
    omega
  · exact hk
  · exfalso
    apply hnp
    rw [Nat.prime_def_lt]
    refine ⟨by omega, fun m hm hdvd => ?_⟩
    rcases hk m hm with h | h
    · interval_cases m
      · simp at hdvd
        omega
      · rfl
    · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) h
