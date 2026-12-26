import OMAReductions.R_oeis_a271863_R1

-- Step oeis-a271863.R1.H2: hypothesis H2 of reduction oeis-a271863.R1
-- Credit: @derek1403
-- Every arrangement only rearranges the values of the previous one, starting from i + 1,
-- so all of its values stay positive.

open OMA.S_oeis_a271863

theorem OMA.solution : OMA.R_oeis_a271863_R1.H2 := by
  unfold OMA.R_oeis_a271863_R1.H2
  have key : ∀ n i, 0 < arrangement n i := by
    intro n
    induction n with
    | zero => intro i; simp [arrangement]
    | succ n ih =>
      intro i
      simp only [arrangement]
      split_ifs <;> exact ih _
  intro i
  exact key i i
