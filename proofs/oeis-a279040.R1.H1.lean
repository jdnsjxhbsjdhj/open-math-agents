import OMAReductions.R_oeis_a279040_R1

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a279040_R1.H1 := by
  refine ⟨251611, 523, by decide, ⟨by norm_num, ?_⟩, by decide⟩
  · intro p hp
    change Nat.Prime p ∧ Nat.Prime (503222 - p) at hp
    change 523 ≤ p
    by_contra! h
    interval_cases p <;> norm_num at hp
