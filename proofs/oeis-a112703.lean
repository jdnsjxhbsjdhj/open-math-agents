import OMAStatements.S_oeis_a112703

theorem OMA.solution : type_of% @OMA.S_oeis_a112703.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := (k + 1).succ_mul_centralBinom_succ
  zify [← succ_mul_catalan_eq_centralBinom] at h
  simp [OMA.S_oeis_a112703.a, Finset.sum_range_succ, add_assoc] at h ⊢
  exact mul_left_cancel₀ (by positivity : (k : ℤ) + 2 ≠ 0) (by linear_combination 9 ^ (k + 2) * h)
