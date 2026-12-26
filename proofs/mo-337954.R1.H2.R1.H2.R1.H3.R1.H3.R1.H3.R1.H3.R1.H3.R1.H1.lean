import OMAReductions.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Step mo-337954.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H1: hypothesis H1 of reduction mo-337954.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1
-- Credit: @remuonageru

/-- Treat the two cofactors as independent integers. This also covers zero
cofactors because the construction uses no division by either of them. -/
private lemma cofactor_shift (A B r t : ℤ) (h : 36 * r + 1 ∣ 9 * B * (108 * t + 1) - A) :
    ∃ j : ℤ, (36 * r + 1) * (1944 * r ^ 2 + 54 * r + 1) * B + 139968 * r ^ 4 * A +
      81 * (36 * r + 1) * j = B * (9 * r + 1 + 81 * t) := by
  obtain ⟨k, hk⟩ := h
  -- The t-coefficient comes from factoring 1 - (36r)^4 by 1 + 36r.
  refine ⟨1728 * r ^ 4 * k + B *
    (t * (1 - 36 * r) * (1 + (36 * r) ^ 2) - r * (1 + 12 * r + 432 * r ^ 2)), ?_⟩
  linear_combination -139968 * r ^ 4 * hk

theorem OMA.solution : OMA.R_mo_337954_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro u v w r t
  dsimp only
  push_cast
  exact cofactor_shift _ _ _ _
