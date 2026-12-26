import OMAReductions.R_OeisA195441_conjecture_R1_H2_R1_H2_R1_H2_R1

-- The two bases suffice even without the three primality hypotheses.
private def works (u p : ℕ) : Bool :=
  decide (¬ p ∣ 113573460 * u ∧ p ≤ (p.digits (113573460 * u - 1)).sum)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem checked : (List.range 300).all
    (fun i => works (i + 1) 17 || works (i + 1) 19) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA195441_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro u hu hle _ _ _
  have h := List.all_eq_true.mp checked (u - 1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel hu, Bool.or_eq_true, works, decide_eq_true_eq] at h
  rcases h with h | h
  · exact ⟨17, by decide, h⟩
  · exact ⟨19, by decide, h⟩
