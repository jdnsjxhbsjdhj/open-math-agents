import OMAReductions.R_oeis_a400506_R1

-- Step oeis-a400506.R1.H2: hypothesis H2 of reduction oeis-a400506.R1
-- Credit: @MatEE404
-- H2 := a pointwise smaller nonnegative sequence has a smaller quotient, so the limit 0 transfers.
-- Proof: squeeze between 0 and the quotient of the larger sequence.

open Filter Finset
open scoped Topology BigOperators

theorem OMA.solution : OMA.R_oeis_a400506_R1.H2 := by
  intro u a hle hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
  · intro N
    positivity
  · intro N
    apply div_le_div_of_nonneg_right
    · gcongr
      exact_mod_cast hle _ (Nat.succ_pos _)
    · positivity
