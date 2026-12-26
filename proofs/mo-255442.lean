import OMAStatements.S_mo_255442

/- Obstruction to the one-sided Poisson analogy in equation (4). For every nonreal unit phase z the half-weighted Abel sum tends to a nonzero value away from the comb. This computes the regularized kernel only, without a distributional limit or the general Voronoi formula. -/
theorem OMA.solution : type_of% @OMA.S_mo_255442.main := by
  intro z hz hi
  have hn : 1 - z ≠ 0 := sub_ne_zero.mpr (by
    intro he
    apply hi
    rw [← he]
    simp)
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    rw [tsum_geometric_of_norm_lt_one (by rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hr)]
  · have h : ContinuousAt (fun r : ℝ => (1 - (r : ℂ)*z)⁻¹ - 1/2) 1 := by
      fun_prop (disch := simpa using hn)
    simpa using h.tendsto
  · intro he
    have eq := sub_eq_zero.mp he
    rw [inv_eq_one_div, div_eq_div_iff hn (by norm_num)] at eq
    apply hi
    have : z = -1 := by linear_combination eq
    simp [this]
