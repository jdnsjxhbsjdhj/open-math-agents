import OMAStatements.S_oeis_a058799

open OMA.S_oeis_a058799 in
theorem OMA.solution : type_of% @OMA.S_oeis_a058799.main := fun n => by
  -- The running total follows the same second-order recurrence.
  have s (k : ℕ) : ∑ j ∈ Finset.range (k+1), (running j).1 = (running k).2 := by
    induction k with
    | zero => simp [running]
    | succ i ih => rw [Finset.sum_range_succ, ih, running]
  rw [s]
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => norm_num [frieze,running]
  | more k h g =>
    rw [frieze,h,g]
    simp only [running]
    push_cast
    ring
