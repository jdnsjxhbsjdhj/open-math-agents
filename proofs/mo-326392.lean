import OMAStatements.S_mo_326392

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_326392.main := by
  intro 𝕜 E ι _ _ _ T b eig hT hb hne q hq
  have key : ∀ i n, inner 𝕜 (b i) ((T ^ n) q) = (starRingEnd 𝕜 (eig i)) ^ n * inner 𝕜 (b i) q := by
    intro i n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, ← hT, hb, inner_smul_left, ih, pow_succ]
      ring
  have hc : ∀ i, inner 𝕜 (b i) q = 0 := by
    intro i
    by_contra hci
    set c : ℝ := ‖inner 𝕜 (b i) q‖
    have cpos : 0 < c := norm_pos_iff.mpr hci
    have epos : 0 < ‖eig i‖ := norm_pos_iff.mpr (hne i)
    set δ : ℝ := ‖eig i‖ * min 1 c
    have δpos : 0 < δ := mul_pos epos (lt_min one_pos cpos)
    have hev : ∀ᶠ n : ℕ in atTop, δ ≤ ‖(T ^ n) q‖ ^ (1 / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hnpos : (0 : ℝ) < n := by linarith
      have h1 : ‖eig i‖ ^ n * c ≤ ‖(T ^ n) q‖ := by
        have := norm_inner_le_norm (𝕜 := 𝕜) (b i) ((T ^ n) q)
        rw [key, norm_mul, norm_pow, RCLike.norm_conj, b.orthonormal.1 i, one_mul] at this
        exact this
      have h2 : (‖eig i‖ ^ n * c) ^ (1 / (n : ℝ)) = ‖eig i‖ * c ^ (1 / (n : ℝ)) := by
        rw [Real.mul_rpow (by positivity) cpos.le, ← Real.rpow_natCast, ← Real.rpow_mul epos.le,
          mul_one_div_cancel hnpos.ne', Real.rpow_one]
      have h3 : min 1 c ≤ c ^ (1 / (n : ℝ)) := by
        rcases le_total 1 c with h | h
        · exact (min_le_left _ _).trans (Real.one_le_rpow h (by positivity))
        · refine (min_le_right _ _).trans ?_
          calc c = c ^ (1 : ℝ) := (Real.rpow_one c).symm
            _ ≤ c ^ (1 / (n : ℝ)) := Real.rpow_le_rpow_of_exponent_ge cpos h
                (by rw [div_le_one hnpos]; exact hnR)
      calc δ ≤ ‖eig i‖ * c ^ (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left h3 epos.le
        _ = (‖eig i‖ ^ n * c) ^ (1 / (n : ℝ)) := h2.symm
        _ ≤ ‖(T ^ n) q‖ ^ (1 / (n : ℝ)) :=
            Real.rpow_le_rpow (by positivity) h1 (by positivity)
    have := ge_of_tendsto hq hev
    linarith
  have : b.repr q = 0 := by
    ext i
    simp [HilbertBasis.repr_apply_apply, hc i]
  simpa using this
