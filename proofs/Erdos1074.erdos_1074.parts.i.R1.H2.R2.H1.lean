import OMAReductions.R_Erdos1074_erdos_1074_parts_i_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1074_erdos_1074_parts_i_R1_H2_R2.H1 := by
  intro N w
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ m ∈ Finset.range N, (if w m ≠ 0 then (1 : ℝ) else 0) := by
      refine Finset.sum_le_sum fun m _ => ?_
      by_cases hm : w m = 0
      · simp [hm]
      · rw [if_pos hm]
        linarith only [sq_nonneg (w m - 1)]
    _ = _ := by rw [← Finset.sum_filter]; simp
