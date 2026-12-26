import OMAStatements.S_arxiv_2111_04705
-- Pooled contrast = c * group difference; covariance scales by c*c, Matrix.inv_smul inverts it, and the c factors cancel.
open OMA.S_arxiv_2111_04705 ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_04705.main := by
  intro n₁ n₂ d Ω _ μ _ score assignment hn1 hn2 hdet ω
  have hc : (n₂ / (n₁ + n₂) : ℝ) ≠ 0 := by positivity
  have hP : pooledContrast score assignment = fun ω k => (n₂ / (n₁ + n₂) : ℝ) * groupDifference score assignment ω k := by
    funext ω k
    rw [pooledContrast, groupDifference, ← Equiv.sum_comp (assignment ω) (score · k), Fintype.sum_sum_type]
    field_simp
    ring
  generalize (n₂ / (n₁ + n₂) : ℝ) = c at hc hP
  have := invertibleOfNonzero (mul_ne_zero hc hc)
  have hS : scoreCovariance μ (pooledContrast score assignment) = (c * c) • scoreCovariance μ (groupDifference score assignment) := by
    ext i j
    simp [scoreCovariance, hP, covariance_const_mul_left, covariance_const_mul_right, ← mul_assoc]
  rw [statistic, statistic, hS, Matrix.inv_smul _ _ hdet, hP]
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
  field_simp
