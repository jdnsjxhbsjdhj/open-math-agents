import OMAReductions.R_oeis_a006370_R1_H4_R1_H2_R2_H1_R1

-- Step oeis-a006370.R1.H4.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a006370.R1.H4.R1.H2.R2.H1.R1
-- Credit: @xmx-114514
-- H1: its statement is in reductions/oeis-a006370.R1.H4.R1.H2.R2.H1.R1.lean

open OMA.S_oeis_a006370

set_option maxHeartbeats 1000000 in
private theorem below : ∀ i : Fin 301, collatzStep^[120] i.val ≤ 20 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a006370_R1_H4_R1_H2_R2_H1_R1.H1 := by
  intro n _ hn _ _
  exact ⟨120, lt_of_le_of_lt (below ⟨n, by omega⟩) (by decide)⟩
