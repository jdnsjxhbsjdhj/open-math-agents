import OMAStatements.S_mo_194317

-- Z and C are twice the zeta and completed zeta functions at 2 * s; natCast_cpow_natCast_mul matches the series.
theorem OMA.solution : type_of% @OMA.S_mo_194317.main :=
  ⟨_, fun s => 2 * completedRiemannZeta (2 * s), fun s h => by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simp; linarith), ← tsum_mul_left]
    congr! 2 with n
    simpa [div_eq_mul_inv] using Complex.natCast_cpow_natCast_mul (n + 1) 2 s, fun _ => rfl, fun s h => by
    have := Complex.Gammaℝ_ne_zero_of_re_pos (s := 2 * s) (by simp; linarith)
    rw [riemannZeta_def_of_ne_zero (by rintro h; simp_all; linarith)]
    field, fun s => by
    simp [← completedRiemannZeta_one_sub (2 * s), mul_sub]⟩
