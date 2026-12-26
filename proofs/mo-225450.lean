import OMAStatements.S_mo_225450

open OMA.S_mo_225450

theorem OMA.solution : type_of% @OMA.S_mo_225450.main := by
  intro P s i j v hi hj hv c d h
  refine ⟨∏ p ∈ s, (j p : ℚ) / i p, ?_, rfl, ?_⟩
  · exact Finset.prod_pos fun p _ => div_pos (by exact_mod_cast hj p) (by exact_mod_cast hi p)
  · have hpos : 0 < ∏ p ∈ s, (i p : ℝ) * v p :=
      Finset.prod_pos fun p _ => mul_pos (by exact_mod_cast hi p) (hv p)
    apply mul_right_cancel₀ hpos.ne'
    rw [← h, mul_assoc]
    congr 1
    push_cast
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    have hne : (i p : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hi p)).ne'
    rw [← mul_assoc, div_mul_cancel₀ _ hne]
