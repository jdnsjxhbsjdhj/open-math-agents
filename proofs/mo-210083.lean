import OMAStatements.S_mo_210083

open OMA.S_mo_210083

theorem OMA.solution : type_of% @OMA.S_mo_210083.main := by
  intro E _ _ p R ε hR hε
  set c : ℝ := (R + ε) / R
  have hc_pos : 0 < c := div_pos (by linarith) hR
  have hc_ne : c ≠ 0 := hc_pos.ne'
  refine ⟨fun x => p + c • (x - p), fun y => p + c⁻¹ • (y - p), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.add (contDiff_const.smul (contDiff_id.sub contDiff_const))
  · exact contDiff_const.add (contDiff_const.smul (contDiff_id.sub contDiff_const))
  · intro x
    simp [smul_smul, inv_mul_cancel₀ hc_ne]
  · intro y
    simp [smul_smul, mul_inv_cancel₀ hc_ne]
  · ext y
    simp only [Set.mem_image, Metric.mem_ball, dist_eq_norm]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 : p + c • (x - p) - p = c • (x - p) := by abel
      rw [h1, norm_smul, Real.norm_of_nonneg hc_pos.le]
      calc c * ‖x - p‖ < c * R := mul_lt_mul_of_pos_left hx hc_pos
        _ = R + ε := by dsimp [c]; field_simp [hR.ne']
    · intro hy
      refine ⟨p + c⁻¹ • (y - p), ?_, by simp [smul_smul, mul_inv_cancel₀ hc_ne]⟩
      have h1 : p + c⁻¹ • (y - p) - p = c⁻¹ • (y - p) := by abel
      rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
      calc c⁻¹ * ‖y - p‖ < c⁻¹ * (R + ε) := mul_lt_mul_of_pos_left hy (inv_pos.mpr hc_pos)
        _ = R := by dsimp [c]; field_simp [hR.ne', (show R + ε ≠ 0 by linarith)]
  · intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hdiff : p + c • (x - p) - x = (c - 1) • (x - p) := by
      rw [sub_smul, one_smul]; abel
    have hc1 : c - 1 = ε / R := by dsimp [c]; field_simp [hR.ne']; ring
    have hc1_pos : 0 < c - 1 := by rw [hc1]; exact div_pos hε hR
    rw [hdiff, norm_smul, Real.norm_of_nonneg hc1_pos.le, hc1]
    calc (ε / R) * ‖x - p‖ < (ε / R) * R := mul_lt_mul_of_pos_left hx (div_pos hε hR)
      _ = ε := by field_simp [hR.ne']
  · intro x
    have hsub : HasFDerivAt (fun z : E => z - p) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const p
    have hsmul : HasFDerivAt (fun z : E => c • (z - p)) (c • ContinuousLinearMap.id ℝ E) x :=
      hsub.const_smul c
    have hadd := hsmul.const_add p
    exact hadd
