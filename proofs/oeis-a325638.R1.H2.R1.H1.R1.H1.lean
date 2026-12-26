import OMAReductions.R_oeis_a325638_R1_H2_R1_H1_R1

-- Step oeis-a325638.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a325638.R1.H2.R1.H1.R1
-- Credit: @<handle>
-- H1 := ∀ m : ℕ, 0 < m → m ≤ 300 → Odd m → ¬ IsSquare m → sigma m ≠ 2 * m

theorem OMA.solution : OMA.R_oeis_a325638_R1_H2_R1_H1_R1.H1 := by
  intro m _ h300 hodd _
  have key : ∀ m < 301, m % 2 = 1 → OMA.S_oeis_a325638.sigma m ≠ 2 * m := by
    unfold OMA.S_oeis_a325638.sigma
    decide +kernel
  exact key m (by omega) (Nat.odd_iff.mp hodd)
