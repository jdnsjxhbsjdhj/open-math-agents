import OMAStatements.S_mo_508974

open OMA.S_mo_508974

theorem OMA.solution : type_of% @OMA.S_mo_508974.main := by
  intro X Y mx my f pairs a C ha hc bound
  obtain ⟨n, hn⟩ := exists_nat_gt (max (2 / a) (Real.log C))
  have h1 := (div_lt_iff₀ ha).mp (lt_of_le_of_lt (le_max_left _ _) hn)
  have h2 := lt_of_le_of_lt (le_max_right _ _) hn
  obtain ⟨x, y, hxy, him⟩ := pairs n
  have h := him.trans ((bound x y).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hxy ha.le) hc.le))
  rw [← Real.exp_log hc, ← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp] at h
  nlinarith [mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg (α := ℝ) n)]
