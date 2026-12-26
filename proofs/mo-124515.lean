import OMAStatements.S_mo_124515

/-!
# Reduction of Lang's conjecture to linear forms in abelian logarithms and exponent sharpness

Source: https://mathoverflow.net/questions/124515
Credit: @Kay0k1

Proof of the quadratic height coefficient bound, the reduction from kappa = 1 logarithmic form
bounds to Lang's inequality, sharpness of kappa = 1, and the dim 1 isolated-zero lower bound.
-/

theorem OMA.solution : type_of% @OMA.S_mo_124515.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r lam w m hlam hw i
    have hterm : lam * (m i) ^ 2 ≤ w i * (m i) ^ 2 :=
      mul_le_mul_of_nonneg_right (hw i) (sq_nonneg _)
    have hle_sum : w i * (m i) ^ 2 ≤ ∑ j : Fin r, w j * (m j) ^ 2 :=
      Finset.single_le_sum
        (fun j _ => mul_nonneg (le_trans (le_of_lt hlam) (hw j)) (sq_nonneg _))
        (Finset.mem_univ i)
    have hsq : (m i) ^ 2 ≤ (∑ j : Fin r, w j * (m j) ^ 2) / lam := by
      rw [le_div_iff₀ hlam]
      nlinarith
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs] at this
  · intro C₁ C₂ C₃ α d hC₁ hC₂ hC₃ hα hd
    refine ⟨d * α * C₂ + 1, max 2 (C₁ ^ (d * C₂) / C₃), by positivity, ?_, ?_⟩
    · exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    · intro h B hh hB1 hBle
      have hh2 : 2 ≤ h := le_trans (le_max_left _ _) hh
      have hh_pos : 0 < h := by linarith
      have hB_pos : 0 < B := by linarith
      have hC_ge : C₁ ^ (d * C₂) / C₃ ≤ h := le_trans (le_max_right _ _) hh
      have hC_mul : C₁ ^ (d * C₂) ≤ C₃ * h := by
        rw [div_le_iff₀ hC₃] at hC_ge
        rw [mul_comm h C₃] at hC_ge
        exact hC_ge
      have hlog : Real.exp (-C₂ * Real.log B) ^ d = B ^ (-d * C₂) := by
        rw [← Real.exp_mul, Real.rpow_def_of_pos hB_pos]
        congr 1; ring
      rw [hlog]
      have hB_pow : (C₁ * h ^ α) ^ (-d * C₂) ≤ B ^ (-d * C₂) :=
        Real.rpow_le_rpow_of_nonpos hB_pos hBle (by nlinarith)
      have hsplit : (C₁ * h ^ α) ^ (-d * C₂) = C₁ ^ (-d * C₂) * h ^ (-d * α * C₂) := by
        rw [Real.mul_rpow (le_of_lt hC₁) (Real.rpow_nonneg (le_of_lt hh_pos) _),
          ← Real.rpow_mul (le_of_lt hh_pos)]
        congr 2; ring
      have hC1_eq : C₁ ^ (-d * C₂) = (C₁ ^ (d * C₂))⁻¹ := by
        rw [← Real.rpow_neg (le_of_lt hC₁)]
        congr 1; ring
      have hC1_pos : 0 < C₁ ^ (d * C₂) := Real.rpow_pos_of_pos hC₁ _
      have hconst : h ^ (-1 : ℝ) ≤ C₃ * C₁ ^ (-d * C₂) := by
        rw [Real.rpow_neg_one, hC1_eq, inv_le_iff_one_le_mul₀ hh_pos]
        have hpos : 0 < C₁ ^ (d * C₂) := hC1_pos
        calc (1 : ℝ) = (C₁ ^ (d * C₂))⁻¹ * C₁ ^ (d * C₂) := by field_simp
          _ ≤ (C₁ ^ (d * C₂))⁻¹ * (C₃ * h) :=
              mul_le_mul_of_nonneg_left hC_mul (le_of_lt (inv_pos.mpr hpos))
          _ = C₃ * (C₁ ^ (d * C₂))⁻¹ * h := by ring
      have hpow_eq : h ^ (-(d * α * C₂ + 1)) = h ^ (-1 : ℝ) * h ^ (-d * α * C₂) := by
        rw [← Real.rpow_add hh_pos]
        congr 1; ring
      calc h ^ (-(d * α * C₂ + 1))
          = h ^ (-1 : ℝ) * h ^ (-d * α * C₂) := hpow_eq
        _ ≤ (C₃ * C₁ ^ (-d * C₂)) * h ^ (-d * α * C₂) :=
            mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg (le_of_lt hh_pos) _)
        _ = C₃ * (C₁ * h ^ α) ^ (-d * C₂) := by rw [hsplit, mul_assoc]
        _ ≤ C₃ * B ^ (-d * C₂) := mul_le_mul_of_nonneg_left hB_pow (le_of_lt hC₃)
  · intro C₂ κ C hC₂ hκ hC
    have hκ1 : 0 < κ - 1 := by linarith
    refine ⟨Real.exp ((C / C₂ + 1) ^ (1 / (κ - 1))), ?_, ?_⟩
    · rw [Real.one_lt_exp_iff]
      positivity
    · intro h hh
      have hh_pos : 0 < h := lt_of_lt_of_le (Real.exp_pos _) hh
      rw [Real.rpow_def_of_pos hh_pos, Real.exp_lt_exp]
      have hlog_ge : (C / C₂ + 1) ^ (1 / (κ - 1)) ≤ Real.log h := by
        have := Real.log_le_log (Real.exp_pos _) hh
        rwa [Real.log_exp] at this
      have hbase_pos : 0 < C / C₂ + 1 := by positivity
      have hlog_pos : 0 < Real.log h := lt_of_lt_of_le (by positivity) hlog_ge
      have hpow : C / C₂ + 1 ≤ (Real.log h) ^ (κ - 1) := by
        have := Real.rpow_le_rpow (by positivity) hlog_ge (le_of_lt hκ1)
        rwa [← Real.rpow_mul (le_of_lt hbase_pos), one_div_mul_cancel (ne_of_gt hκ1),
          Real.rpow_one] at this
      have hsplit : (Real.log h) ^ κ = (Real.log h) ^ (κ - 1) * Real.log h := by
        rw [← Real.rpow_add_one (ne_of_gt hlog_pos)]
        congr 1; ring
      rw [hsplit]
      have hlt : C < C₂ * (Real.log h) ^ (κ - 1) := by
        have : C + C₂ ≤ C₂ * (Real.log h) ^ (κ - 1) := by
          have := mul_le_mul_of_nonneg_left hpow (le_of_lt hC₂)
          have hsimp : C₂ * (C / C₂ + 1) = C + C₂ := by field_simp
          linarith
        linarith
      nlinarith
  · intro d r z δ hδ hge
    rw [norm_prod]
    calc δ ^ d = ∏ _i : Fin d, δ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin d, ‖z - r i‖ := by
          exact Finset.prod_le_prod (fun _ _ => hδ) (fun i _ => hge i)
