import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Credit: @wholien
-- A rational-linear retraction fixes the target and commutes with the integer matrix.
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro m r w v c h
  obtain ⟨π, hπ⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective)
  refine ⟨fun i => π (c i), fun j => ?_⟩
  have hv : π (v j : ℂ) = v j := by
    simpa using LinearMap.congr_fun hπ (v j)
  rw [← hv, h j, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [zsmul_eq_mul, mul_comm] using map_zsmul π (w i j) (c i)
