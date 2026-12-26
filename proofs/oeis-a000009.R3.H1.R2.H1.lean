import OMAReductions.R_oeis_a000009_R3_H1_R2

-- Step oeis-a000009.R3.H1.R2.H1: hypothesis H1 of reduction oeis-a000009.R3.H1.R2
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a000009.R3.H1.R1.H1.lean

/-!
# Clean Strict-Partition Seed in `[379172, 997200]` (`q(100) = 444793`)

Proves `OMA.R_oeis_a000009_R3_H1_R2.H1` using the prime strict-partition witness
`strictPartitionCount 100 = 444793`, verified via `OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec`.
-/

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a000009_R3_H1_R2.H1 := by
  refine ⟨444793, ⟨100, by decide, ?_⟩, ?_, by decide, by decide⟩
  · rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 100 100 le_rfl]
    decide +kernel
  · intro s _ hs hb hd
    have := (by norm_num : Nat.Prime 444793).eq_one_or_self_of_dvd s hd
    omega
