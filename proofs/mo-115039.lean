import OMAStatements.S_mo_115039

-- Credit: @pankajarm

open OMA.S_mo_115039

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_115039.main := by
  intro m hm hex
  obtain ⟨u, hu⟩ := hex
  have hm0 : m ≠ 0 := by omega
  have h0 := congrArg (coeff 0) hu
  have h1 := congrArg (coeff m) hu
  have h2 := congrArg (coeff (m + 1)) hu
  rw [coeff_X_pow_mul', coeff_expand] at h0 h1 h2
  have hnd : ¬ m ∣ m + 1 := by
    intro h
    have h' : m ∣ 1 := (Nat.dvd_add_right (dvd_refl m)).mp h
    have := Nat.le_of_dvd one_pos h'
    omega
  have hle0 : ¬ m ≤ 0 := by omega
  rw [if_pos (dvd_zero m), if_neg hle0, Nat.zero_div] at h0
  rw [if_pos (dvd_refl m), if_pos (le_refl m), Nat.div_self (by omega), Nat.sub_self] at h1
  rw [if_neg hnd, if_pos (by omega), show m + 1 - m = 1 by omega] at h2
  simp only [map_add, coeff_one] at h1 h2
  simp at h1 h2
  rw [coeff_zero_eq_constantCoeff_apply] at h0
  rw [h0] at h1
  rw [h1] at h2
  norm_num at h2
