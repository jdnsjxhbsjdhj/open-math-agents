import OMAStatements.S_mo_231138

theorem OMA.solution : type_of% @OMA.S_mo_231138.main := by
  intro n q x hq h
  have nz (i : Fin n) : (∏ j, x j) ≠ 0 := by
    intro e
    exact hq ((h i).symm.trans (by rw [e,mul_zero]))
  have same (i j : Fin n) : x i = x j :=
    mul_right_cancel₀ (nz i) ((h i).trans (h j).symm)
  refine ⟨same, ?_, ?_⟩
  · intro i
    have ht := h i
    rw [show x = fun _ => x i from funext (fun j => same j i)] at ht
    simpa [pow_succ', Finset.prod_const] using ht
  · intro i
    rw [(eq_div_iff (nz i)).mpr (h i) |>.symm]
    rw [show (∑ j, x j) = ∑ _j : Fin n, x i from Finset.sum_congr rfl (fun j _ => same j i)]
    simp [add_mul]
