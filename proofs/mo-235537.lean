import OMAStatements.S_mo_235537

open OMA.S_mo_235537

theorem OMA.solution : type_of% @OMA.S_mo_235537.main := by
  have gap (c a b : ℝ) :
      meanCurv a b ^ 2 - gaussCurv c a b + c = traceFreeSq a b := by
    unfold meanCurv gaussCurv traceFreeSq
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c a b
    rw [gap]
    refine ⟨rfl, sq_nonneg _, ?_⟩
    unfold traceFreeSq
    constructor
    · intro h
      have hz : (a - b) / 2 = 0 := by
        simpa only [pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)] using h
      linarith
    · rintro rfl
      simp
  · intro c c' a b lam s dA hlam
    dsimp only
    rw [gap, gap]
    have scale :
        traceFreeSq (lam⁻¹ * a + s) (lam⁻¹ * b + s) * (lam ^ 2 * dA) =
          traceFreeSq a b * dA := by
      unfold traceFreeSq
      field_simp [ne_of_gt hlam] <;> ring
    exact ⟨scale, scale⟩
  · norm_num [meanCurv, gaussCurv]
  · norm_num [meanCurv, gaussCurv]
