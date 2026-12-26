import OMAStatements.S_mo_428034

open OMA.S_mo_428034

theorem OMA.solution : type_of% @OMA.S_mo_428034.main := by
  intro G _ central a b c d ab bc cd da
  have kill : ∀ x y z : G, x*y*x⁻¹ = y*y → y*z*y⁻¹ = z*z → z = 1 := by
    intro x y z h k
    have comm := central x y z
    rw [h, mul_assoc y y y⁻¹, mul_inv_cancel, mul_one] at comm
    rw [comm, mul_assoc, mul_inv_cancel, mul_one] at k
    exact mul_left_cancel ((mul_one z).trans k).symm
  exact ⟨kill c d a cd da, kill d a b da ab, kill a b c ab bc, kill b c d bc cd⟩
