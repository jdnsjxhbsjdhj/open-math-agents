import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R2_H2_R2_H2_R2

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R3.H3.R2.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R3.H3.R2.H2.R2.H2.R2
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R2_H2_R2_H2_R2.H1 := by
  rintro m p hp ⟨q, rfl⟩ hm
  rw [Nat.mul_div_cancel_left q hp.pos,
    Nat.factorization_mul hp.ne_zero (by simpa [hp.ne_zero] using hm),
    Finsupp.add_apply, hp.factorization_self, add_comm]
