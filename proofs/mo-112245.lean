import OMAStatements.S_mo_112245

open Real in
theorem OMA.solution : type_of% @OMA.S_mo_112245.main := by
  refine ⟨fun K V _ _ _ N hN => ?_, fun K _ N hN => ⟨(Matrix.isNilpotent_trace_of_isNilpotent ⟨2, hN⟩).eq_zero,
    pow_eq_zero_iff two_ne_zero |>.1 (by simp [← Matrix.det_pow, hN])⟩, fun q hq0 hq1 => ⟨fun a b h =>
    zpow_right_injective₀ hq0 hq1.ne (by simpa [norm_zpow] using congrArg norm h), fun z => ?_⟩,
    fun p ℓ a b hp hℓ hne G H _ _ _ _ hG hH φ g => orderOf_eq_one_iff.1
      (((Nat.coprime_pow_primes a b hp hℓ hne).coprime_dvd_left ((orderOf_map_dvd φ g).trans (hG ▸ orderOf_dvd_card))).eq_one_of_dvd (hH ▸ orderOf_dvd_card))⟩
  · rw [sq] at hN
    refine ⟨LinearMap.range_le_ker_iff.2 hN, by simp [mul_sub, add_mul, hN], fun m => ?_⟩
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      simp [mul_add, add_mul, hN, add_smul]
      abel
  · have hz : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.ne_zero
    refine (existsUnique_congr fun k => ?_).2 (existsUnique_sub_zsmul_mem_Ioc (neg_pos.2 (log_neg hq0 hq1)) (log ‖(z:ℂ)‖) (log ‖q‖))
    have hp := mul_pos hz (zpow_pos hq0 k)
    rw [norm_mul, norm_zpow, ← log_lt_log_iff hq0 hp, ← log_le_log_iff hp one_pos, log_mul hz.ne' (zpow_pos hq0 k).ne', log_zpow]
    simp
