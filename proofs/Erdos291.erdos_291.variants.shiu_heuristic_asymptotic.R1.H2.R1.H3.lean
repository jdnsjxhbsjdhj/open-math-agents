import OMAReductions.R_Erdos291_erdos_291_variants_shiu_heuristic_asymptotic_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos291_erdos_291_variants_shiu_heuristic_asymptotic_R1_H2_R1.H3 := by
  intro n p hp hpn hlt
  have hp2 : 2 ≤ p := hp.two_le
  have hlt_sq : n < p * p := by nlinarith
  have hlog : Nat.log p n = 1 := Nat.log_eq_one_iff'.mpr ⟨hpn, hlt_sq⟩
  have hdiv : n / p ^ Nat.log p n = 1 := by
    rw [hlog, pow_one]
    exact Nat.div_eq_of_lt_le (by simpa using hpn) (by simpa [two_mul] using hlt)
  rw [hdiv]
  simpa using hp.not_dvd_one
