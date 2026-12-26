import OMAReductions.R_mo_83550_R1

theorem OMA.solution : OMA.R_mo_83550_R1.H1 := fun h =>
  Filter.tendsto_atTop.2 fun C => Filter.eventually_atTop.2 <| let ⟨N, hN⟩ := h (C * (Real.pi / 2))
    ⟨N, fun n hn => by
      let m : ℤ := round ((n : ℝ) / Real.pi)
      have hd : |(n : ℝ) - (m : ℝ) * Real.pi| ≤ Real.pi / 2 := by
        rw [show (n : ℝ) - (m : ℝ) * Real.pi = ((n : ℝ) / Real.pi - (m : ℝ)) * Real.pi by rw [sub_mul, div_mul_cancel₀ _ Real.pi_ne_zero],
          abs_mul, abs_of_pos Real.pi_pos]
        exact (mul_le_mul_of_nonneg_right (abs_sub_round _) Real.pi_pos.le).trans_eq (by ring)
      have hb := Real.mul_abs_le_abs_sin hd
      rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow] at hb; simp at hb
      calc C = C * (Real.pi / 2) * (2 / Real.pi) := by field_simp
        _ ≤ ((n : ℝ) ^ 2 * |(n : ℝ) - (m : ℝ) * Real.pi|) * (2 / Real.pi) := mul_le_mul_of_nonneg_right (hN n hn m) (by positivity)
        _ = (n : ℝ) ^ 2 * (2 / Real.pi * |(n : ℝ) - (m : ℝ) * Real.pi|) := by ring
        _ ≤ (n : ℝ) ^ 2 * |Real.sin n| := mul_le_mul_of_nonneg_left hb (sq_nonneg _)⟩
