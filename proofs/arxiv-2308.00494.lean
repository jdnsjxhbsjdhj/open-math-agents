import OMAStatements.S_arxiv_2308_00494

open OMA.S_arxiv_2308_00494
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_00494.main := by
  intro v n δ χ l f K M k hδ hδ₁ hχ hχ₁ hMK hk w a b
  let p := k - 1
  let s := Real.sqrt (1 + ‖n‖ ^ 2)
  change a ≤ a * b ^ p / ((K - M) ^ p * w ^ p) ∧
    a * b ^ p / ((K - M) ^ p * w ^ p) ≤ s ^ p * bracket v ^ (l * p) * b ^ k / (K - M) ^ p
  have hp : 0 < p := sub_pos.mpr hk
  have hKM : 0 < K - M := sub_pos.mpr hMK
  have hv : 0 < bracket v := by unfold bracket; positivity
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hw : 0 < w := by
    change 0 < weight v n δ χ (-l)
    unfold weight
    split <;> positivity
  have hi : w⁻¹ ≤ s * bracket v ^ l := by
    change (weight v n δ χ (-l))⁻¹ ≤ _
    unfold weight
    split
    · rw [Real.rpow_neg hv.le, inv_inv]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hv.le l)
    · rw [inv_div, Real.rpow_neg hv.le, div_inv_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hv.le l)
      apply Real.sqrt_le_sqrt
      have hvn : ‖v‖ ≤ bracket v := by
        apply (sq_le_sq₀ (norm_nonneg v) hv.le).mp
        unfold bracket
        rw [Real.sq_sqrt (by positivity)]
        linarith
      have hinner : |⟪v, n⟫ / bracket v| ≤ ‖n‖ := by
        rw [abs_div, abs_of_pos hv]
        exact (div_le_iff₀ hv).mpr
          ((abs_real_inner_le_norm v n).trans (by
            rw [mul_comm ‖n‖]
            exact mul_le_mul_of_nonneg_right hvn (norm_nonneg n)))
      have hsq : (⟪v, n⟫ / bracket v) ^ 2 ≤ ‖n‖ ^ 2 :=
        sq_le_sq.mpr (by simpa only [abs_of_nonneg (norm_nonneg n)] using hinner)
      have hδsq : δ ^ 2 ≤ (1 : ℝ) ^ 2 := (sq_le_sq₀ hδ.le zero_le_one).2 hδ₁
      have hprod := mul_le_mul_of_nonneg_left hχ₁ (sq_nonneg (⟪v, n⟫ / bracket v))
      linarith
  have ha : 0 ≤ a := le_max_right _ _
  have hb : 0 ≤ b := le_max_right _ _
  have hab : a ≤ b := by
    change max (f - K * w) 0 ≤ max (f - M * w) 0
    exact max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_right hMK.le hw.le) f) le_rfl
  constructor
  · by_cases haz : a = 0
    · simp [haz]
    have haf : 0 < f - K * w := by
      by_contra! h
      exact haz (max_eq_right h)
    have hgap : (K - M) * w ≤ b := by
      have hfb : f - M * w ≤ b := le_max_left _ _
      linarith
    have hpow := Real.rpow_le_rpow (mul_nonneg hKM.le hw.le) hgap hp.le
    rw [Real.mul_rpow hKM.le hw.le] at hpow
    exact (le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hKM _) (Real.rpow_pos_of_pos hw _))).2
      (mul_le_mul_of_nonneg_left hpow ha)
  · have hip := Real.rpow_le_rpow (inv_nonneg.mpr hw.le) hi hp.le
    rw [Real.mul_rpow (by positivity : 0 ≤ s) (Real.rpow_nonneg hv.le _),
      ← Real.rpow_mul hv.le] at hip
    have hn₁ : a * b ^ p ≤ b * b ^ p := mul_le_mul_of_nonneg_right hab (Real.rpow_nonneg hb _)
    have hn₂ : b ^ k = b * b ^ p := by
      rw [show k = 1 + p by dsimp [p]; ring, Real.rpow_add_of_nonneg hb zero_le_one hp.le,
        Real.rpow_one]
    rw [div_mul_eq_div_div_swap, div_eq_mul_inv (a * b ^ p), ← Real.inv_rpow hw.le, hn₂]
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hKM.le _)
    rw [mul_comm (s ^ p * bracket v ^ (l * p))]
    exact mul_le_mul hn₁ hip (Real.rpow_nonneg (inv_nonneg.mpr hw.le) _) (by positivity)
