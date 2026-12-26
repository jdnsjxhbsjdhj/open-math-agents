import OMAReductions.R_oeis_a246819_R1

open Filter Asymptotics

theorem OMA.solution : OMA.R_oeis_a246819_R1.H1 := by
  intro h
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (K := ℝ) hc
  obtain ⟨N, hN⟩ := h k
  filter_upwards [eventually_ge_atTop N] with n hn
  have h2 : ((k : ℝ) + 1) * |((OMA.S_oeis_a246819.a n : ℤ) : ℝ)| ≤
      ((OMA.S_oeis_a246819.p n : ℕ) : ℝ) := by
    exact_mod_cast hN n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ ((OMA.S_oeis_a246819.p n : ℕ) : ℝ) by positivity)]
  have hk' : 1 < c * ((k : ℝ) + 1) :=
    (div_lt_iff₀ (by positivity)).mp hk
  nlinarith [mul_le_mul_of_nonneg_left h2 hc.le,
    mul_le_mul_of_nonneg_right hk'.le
      (abs_nonneg ((OMA.S_oeis_a246819.a n : ℤ) : ℝ))]
