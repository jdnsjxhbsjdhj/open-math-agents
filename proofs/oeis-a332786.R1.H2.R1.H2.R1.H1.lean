import OMAReductions.R_oeis_a332786_R1_H2_R1_H2_R1

open OMA.S_oeis_a332786

-- Every mixed composite in this range admits a witness with e = 0.
private def test (n : ℕ) : Bool :=
  decide (2 ∣ n ∨ 3 ∣ n ∨ n.Prime) ||
  [5, 7, 11, 13, 17].any (fun p : ℕ => decide (p.Prime ∧ (n = p^2 ∨ n = p^3))) ||
  (List.range 50).any fun m =>
    let p := n / m
    decide (1 < m ∧ n = p*m ∧ 5 ≤ p ∧ ¬ p ∣ m ∧ p.Prime ∧ ¬ (p : ℤ)^3 ∣ a m)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checked : (List.range 299).all (fun i => test (i+2)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a332786_R1_H2_R1_H2_R1.H1 := by
  intro n hn hle hnp h2 h3 hpow
  have h := List.all_eq_true.mp checked (n-2) (List.mem_range.mpr (by omega))
  change test (n-2+2) = true at h
  rw [Nat.sub_add_cancel hn] at h
  simp only [test, Bool.or_eq_true, decide_eq_true_eq, h2, h3, hnp, false_or] at h
  rcases h with h | h
  · obtain ⟨p, _, hp⟩ := List.any_eq_true.mp h
    obtain ⟨hp, he | he⟩ := of_decide_eq_true hp
    · exact (hpow ⟨p, 2, hp, he⟩).elim
    · exact (hpow ⟨p, 3, hp, he⟩).elim
  · obtain ⟨m, _, hm⟩ := List.any_eq_true.mp h
    obtain ⟨hm, he, h5, hd, hp, ha⟩ := of_decide_eq_true hm
    exact ⟨n / m, 0, m, hp, h5, hm, hd, by simpa using he, by simpa using ha⟩
