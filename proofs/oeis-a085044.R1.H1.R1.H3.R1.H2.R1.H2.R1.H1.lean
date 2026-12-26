import OMAReductions.R_oeis_a085044_R1_H1_R1_H3_R1_H2_R1_H2_R1

-- Step oeis-a085044.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a085044.R1.H1.R1.H3.R1.H2.R1.H2.R1

theorem OMA.solution : OMA.R_oeis_a085044_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro s hle _ _ _ _ _ hge
  have h301 : 301 ≤ 25000 ^ 256 :=
    le_trans (by decide : 301 ≤ 25000 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 25000) (by decide : 1 ≤ 256))
  exact False.elim (absurd (le_trans h301 (le_trans hge hle)) (by decide))
