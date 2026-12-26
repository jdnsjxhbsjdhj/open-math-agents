import OMAStatements.S_mo_372997

open OMA.S_mo_372997 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_372997.main := by
  have shape (V E F : ℕ) (m : Fin F → ℕ)
      (he : (V : ℤ) - (E : ℤ) + (F : ℤ) = 2)
      (hs : (∑ i : Fin F, (m i : ℤ)) = 2 * (E : ℤ)) :
      hPoly3 V E m = 1 + C ((V : ℤ) - 3) * X +
        C ((V : ℤ) - 3) * X ^ 2 + X ^ 3 := by
    have faces :
        (∑ i : Fin F, gPoly2 (m i)) =
          C (F : ℤ) + C (2 * (E : ℤ) - 3 * (F : ℤ)) * X := by
      simp only [gPoly2, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, ← map_sum, Finset.sum_sub_distrib, hs]
      simp [mul_comm]
    have hc : (2 * (E : ℤ) - 3 * (F : ℤ)) =
        3 * (V : ℤ) - (E : ℤ) - 6 := by linarith
    have hf : (F : ℤ) = 2 - (V : ℤ) + (E : ℤ) := by linarith
    rw [hPoly3, faces, hc, hf]
    simp only [map_add, map_sub, map_mul, map_ofNat]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m
    have h : hPoly2 m = 1 + C ((m : ℤ) - 2) * X + X ^ 2 := by
      simp only [hPoly2, map_sub, map_ofNat]
      ring
    refine ⟨h, ?_, ?_⟩
    · simp [hPoly2]
    · rw [h]
      simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul]
      norm_num [coeff_add, coeff_C_mul, coeff_mul_X_pow, coeff_X_pow, coeff_X, coeff_one]
  · constructor <;> norm_num [gPoly2]
  · intro V E F m he hs
    have h := shape V E F m he hs
    refine ⟨h, ?_, ?_, ?_⟩
    · rw [h]
      simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul]
      norm_num [coeff_add, coeff_C_mul, coeff_mul_X_pow, coeff_X_pow, coeff_X, coeff_one]
    · rw [h]
      simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul]
      norm_num [coeff_add, coeff_C_mul, coeff_mul_X_pow, coeff_X_pow, coeff_X, coeff_one]
    · rw [h]
      simp
      ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [shape 4 6 4 _ (by norm_num) (by norm_num [Fin.sum_univ_succ])]
      norm_num
    · rw [shape 6 12 8 _ (by norm_num) (by norm_num [Fin.sum_univ_succ])]
      norm_num [map_ofNat]
      <;> ring
    · rw [shape 5 8 5 _ (by norm_num) (by norm_num [Fin.sum_univ_succ])]
      norm_num [map_ofNat]
    · rw [shape 8 12 6 _ (by norm_num) (by norm_num [Fin.sum_univ_succ])]
      norm_num [map_ofNat]
  · have h : naiveH3 8 12 6 = 1 - X + 5 * X ^ 2 + X ^ 3 := by
      norm_num [naiveH3, map_ofNat]
      <;> ring
    refine ⟨h, ?_⟩
    rw [h]
    norm_num [coeff_add, coeff_sub, ← map_ofNat C, coeff_C_mul,
      coeff_X_pow, coeff_X, coeff_one]
