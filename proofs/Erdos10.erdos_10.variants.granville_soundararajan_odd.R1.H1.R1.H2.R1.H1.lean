import OMAReductions.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R1_H1_R1_H2_R1

/-! Check odd inputs from 3 to 1023 by trial division through 31. -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R1_H1_R1_H2_R1.H1 := by
  let term (i : ℕ) := if i = 0 then 0 else 2^i
  have h : (List.range 511).all (fun k =>
      (List.range 10).any fun i => (List.range 10).any fun j =>
        let r := 2*k+3 - term i - term j
        decide (1 < r) && (List.range 30).all fun d => decide (r = d+2 ∨ r % (d+2) ≠ 0)) = true := by
    unfold term
    decide +kernel
  intro n hn low
  obtain ⟨k, hk⟩ := hn
  have hm : k-1 ∈ List.range 511 := List.mem_range.mpr (by omega)
  obtain ⟨i, hi, h'⟩ := List.any_eq_true.mp (List.all_eq_true.mp h _ hm)
  obtain ⟨j, hj, hp⟩ := List.any_eq_true.mp h'
  refine ⟨⟨i, List.mem_range.mp hi⟩, ⟨j, List.mem_range.mp hj⟩, ?_⟩
  rw [show 2*(k-1)+3 = n.val by omega] at hp
  let r := n.val - term i - term j
  change r.Prime
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hp
  have hr : 1 < r := of_decide_eq_true ha
  by_contra bad
  have hs := Nat.minFac_sq_le_self (show 0 < r by omega) bad
  have hl := (Nat.minFac_prime (show r ≠ 1 by omega)).two_le
  have hu : r.minFac < 32 := by
    by_contra! hge
    have := Nat.pow_le_pow_left hge 2
    have le : r ≤ n.val := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
    omega
  have hm' : r.minFac - 2 ∈ List.range 30 := List.mem_range.mpr (by omega)
  have hd : r = r.minFac - 2 + 2 ∨ r % (r.minFac - 2 + 2) ≠ 0 :=
    of_decide_eq_true (List.all_eq_true.mp hb _ hm')
  rw [Nat.sub_add_cancel hl] at hd
  exact (hd.resolve_left ((Nat.not_prime_iff_minFac_lt hr).mp bad).ne')
    (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd r))
