import OMAReductions.R_Brocard_brocard_conjecture_R1_H2_R2_H2_R1

-- Search in increasing distance from the lower endpoint. Testing every
-- divisor in [5,x] avoids a separate primality test for each divisor.
private def found (x : ℕ) : Bool :=
  (List.range (x + 1)).any fun d =>
    let y := x * (x + 1) + d
    decide (0 < d ∧ y < (x + 1) ^ 2 ∧ (y % 6 = 1 ∨ y % 6 = 5)) &&
      (List.range (x + 1)).all fun q => decide (q < 5 ∨ y % q ≠ 0)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem checked : (List.range 151).all (fun i => found (33 + 2 * i)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_R1_H2_R2_H2_R1.H1 := by
  intro x hlo hhi hodd
  have h := List.all_eq_true.mp checked ((x - 33) / 2) (List.mem_range.mpr (by omega))
  change found (33 + 2 * ((x - 33) / 2)) = true at h
  rw [show 33 + 2 * ((x - 33) / 2) = x by omega] at h
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hd
  refine ⟨x * (x + 1) + d, Nat.lt_add_of_pos_right hd.1.1,
    hd.1.2.1, hd.1.2.2, ?_⟩
  intro q _ hq hqx hdiv
  exact (hd.2 q (Nat.lt_succ_of_le hqx)).resolve_left (not_lt.mpr hq) (Nat.mod_eq_zero_of_dvd hdiv)
