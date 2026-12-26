import OMAStatements.S_mo_468311

theorem OMA.solution : type_of% @OMA.S_mo_468311.main := by
  intro k G _ _ H _ χ a
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun h => ?_
  rw [← mul_assoc, ← mul_assoc]
  simp [mul_assoc, MonoidAlgebra.single_mul_single]
