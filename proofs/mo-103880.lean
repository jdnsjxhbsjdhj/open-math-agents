import OMAStatements.S_mo_103880

-- Row i of inv(A) A = 1 bounds |B i j| |A j j| by the off-diagonal sum; summing against w and
-- comparing with the certificate rows, after splitting off the index i, gives the claim by linarith.
open OMA.S_mo_103880 in
theorem OMA.solution : type_of% @OMA.S_mo_103880.main := by
  intro n A hA cert i
  obtain ⟨w, hwi, hw, hi, hr⟩ := cert i
  have h1 : ∑ j, |A⁻¹ i j| * (|A j j| * w j) ≤ ∑ k, |A⁻¹ i k| * ∑ j, offDiagAbs A k j * w j := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_mul]
    rcases eq_or_ne j i with rfl | hj
    · simp [hwi]
    refine mul_le_mul_of_nonneg_right ?_ (hw j)
    have h0 : ∑ k, A⁻¹ i k * A k j = 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply, hj.symm] using congrFun (congrFun (Matrix.nonsing_inv_mul A hA) i) j
    calc |A⁻¹ i j| * |A j j| = |∑ k, A⁻¹ i k * if k = j then 0 else A k j| := by
          simp [mul_ite, Finset.sum_ite, Finset.filter_ne', Finset.sum_erase_eq_sub, h0, abs_mul]
      _ ≤ _ := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by
          unfold offDiagAbs; split_ifs <;> simp [abs_mul])
  have h2 := Finset.sum_le_sum fun k (hk : k ∈ Finset.univ.erase i) =>
    mul_le_mul_of_nonneg_left (hr k (Finset.ne_of_mem_erase hk)) (abs_nonneg (A⁻¹ i k))
  have h3 := mul_le_mul_of_nonneg_left hi (abs_nonneg (A⁻¹ i i))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hwi] at h1
  simp only [mul_add, Finset.sum_add_distrib, mul_one] at h2
  linarith
