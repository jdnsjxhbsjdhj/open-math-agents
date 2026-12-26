import OMAStatements.S_mo_162405

theorem OMA.solution : type_of% @OMA.S_mo_162405.main := by
  refine ⟨?_, by decide, ?_⟩
  · intro a b D hD ha hab
    dsimp
    have hD' : 0 ≤ (D : ℝ) := by exact_mod_cast hD.le
    have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
    have hab' : (b : ℝ) ^ 2 * (D : ℝ) < (a : ℝ) ^ 2 := by
      exact_mod_cast hab
    have hs := Real.sq_sqrt hD'
    have hsq : ((b : ℝ) * Real.sqrt D) ^ 2 = (b : ℝ) ^ 2 * (D : ℝ) := by
      rw [mul_pow, hs]
    have hprod :
        (-(a : ℝ) + (b : ℝ) * Real.sqrt D) *
          (-(a : ℝ) - (b : ℝ) * Real.sqrt D) =
            (a : ℝ) ^ 2 - (b : ℝ) ^ 2 * (D : ℝ) := by
      rw [← hsq]
      ring
    refine ⟨?_, ?_, by ring, hprod, ?_⟩
    · by_contra! h
      nlinarith [mul_nonneg h (show 0 ≤ (b : ℝ) * Real.sqrt D + a by linarith)]
    · by_contra! h
      nlinarith [mul_nonneg h (show 0 ≤ -(b : ℝ) * Real.sqrt D + a by linarith)]
    · rw [hprod]
      exact sub_pos.mpr hab'
  · intro p α hp hα
    constructor
    · calc
        ‖∑ i, α i‖ ≤ ∑ i, ‖α i‖ := norm_sum_le _ _
        _ = 4 * Real.sqrt p := by simp [hα]
    · rw [norm_prod]
      simp only [hα, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [show Real.sqrt p ^ 4 = (Real.sqrt p ^ 2) ^ 2 by ring, Real.sq_sqrt hp]
