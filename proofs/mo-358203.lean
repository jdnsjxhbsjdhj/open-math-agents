import OMAStatements.S_mo_358203

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_358203.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> ring
  · intro n d Q hd hQ P
    have hc : (0:ℚ) < d / n.factorial := by positivity
    have h2 : Q.degree < (C (d / (n.factorial : ℚ)) * X ^ n).degree := by rwa [degree_C_mul_X_pow n hc.ne']
    have h5 : P.leadingCoeff = _ := (leadingCoeff_add_of_degree_lt' h2).trans (leadingCoeff_C_mul_X_pow ..)
    exact ⟨by rw [natDegree_add_eq_left_of_degree_lt h2, natDegree_C_mul_X_pow n _ hc.ne'], h5, h5 ▸ hc⟩
  · intro Y D _ _ φ hφ
    let : TopologicalSpace D := ⊥
    have : DiscreteTopology D := ⟨rfl⟩
    rw [← hφ.continuous.connectedComponentsLift_comp_coe]
    exact (Set.finite_range _).subset (Set.range_comp_subset_range ..)
  · simp +contextual
