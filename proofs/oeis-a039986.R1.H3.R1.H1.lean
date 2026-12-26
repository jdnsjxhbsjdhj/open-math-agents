import OMAReductions.R_oeis_a039986_R1_H3_R1

-- Step oeis-a039986.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a039986.R1.H3.R1
-- Credit: @<handle>
-- H1 := ∀ p : ℕ, p ≤ 300 → 10 ^ 8 ≤ p → InA039986 p → (Nat.digits 10 p).toFinset.card < 4

theorem OMA.solution : OMA.R_oeis_a039986_R1_H3_R1.H1 := by
  intro p hp hbig _
  norm_num at hbig
  omega
