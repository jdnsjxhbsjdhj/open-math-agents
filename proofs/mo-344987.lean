import OMAStatements.S_mo_344987

theorem OMA.solution : type_of% @OMA.S_mo_344987.main := by
  refine ⟨fun ε δ M x hε hδ hx h => ?_, fun ε δ hε hδ => ?_⟩
  · have hM : x ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2
    have hs : 0 < ε + δ := add_pos hε hδ
    have hεδ := mul_pos hε hδ
    have b2 : |x - δ / (ε + δ)| ≤ M ^ 2 * ε := by
      have : x - δ / (ε + δ) = -(ε * δ * x ^ 2 / (ε + δ)) := by field_simp; linarith
      rw [this, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ hs]
      nlinarith [mul_le_mul_of_nonneg_left hM hεδ.le, mul_nonneg (sq_nonneg M) hε.le]
    refine ⟨?_, b2, ?_⟩
    · rw [show ε * x + δ * (x - 1) = -(ε * δ * x ^ 2) by linarith, abs_neg, abs_of_nonneg (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hM hεδ.le]
    · have key : x - (δ / (ε + δ) - ε * δ ^ 3 / (ε + δ) ^ 3) =
          -(ε * δ / (ε + δ) * (x - δ / (ε + δ)) * (x + δ / (ε + δ))) := by
        field_simp
        linear_combination (ε + δ) ^ 2 * h
      have hx0 : 0 < δ / (ε + δ) := by positivity
      have b3 : |x + δ / (ε + δ)| ≤ M + 1 :=
        (abs_add_le _ _).trans (add_le_add hx (by rw [abs_of_pos hx0]; exact (div_le_one hs).2 (by linarith)))
      have hη : ε * δ / (ε + δ) ≤ ε := by rw [div_le_iff₀ hs]; nlinarith
      rw [key, abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < ε * δ / (ε + δ))]
      calc _ ≤ ε * (M ^ 2 * ε) * (M + 1) := by gcongr
        _ = _ := by ring
  · have hc : ContinuousOn (fun x : ℝ => ε * δ * x ^ 2 + ε * x + δ * (x - 1)) (Set.Icc 0 1) := by fun_prop
    obtain ⟨x, ⟨hx0, hx1⟩, hx⟩ := intermediate_value_Ioo zero_le_one hc
      (show (0 : ℝ) ∈ Set.Ioo (ε * δ * (0 : ℝ) ^ 2 + ε * 0 + δ * (0 - 1)) (ε * δ * (1 : ℝ) ^ 2 + ε * 1 + δ * (1 - 1)) from
        ⟨by nlinarith, by nlinarith [mul_pos hε hδ]⟩)
    beta_reduce at hx
    refine ⟨x, hx0, hx1, hx, fun y hy => ?_⟩
    have e : (y - x) * (ε * δ * (y + x) + (ε + δ)) = 0 := by linear_combination hy - hx
    rcases mul_eq_zero.1 e with h | h
    · exact Or.inl (by linarith)
    · refine Or.inr ?_
      rw [show 1 / ε + 1 / δ = (ε + δ) / (ε * δ) by field_simp; ring, lt_neg, div_lt_iff₀ (mul_pos hε hδ)]
      nlinarith [mul_pos (mul_pos hε hδ) hx0]
