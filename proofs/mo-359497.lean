import OMAStatements.S_mo_359497

open Real

theorem OMA.solution : type_of% @OMA.S_mo_359497.main := by
  intro a F C k s ha0 hC hk hks hF
  have hσ : 0 < s.re := by linarith
  have hC0 : 0 ≤ C := by
    have h := hC 1
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at h
    exact le_trans (norm_nonneg _) h
  have hmaj : Summable (fun n : ℕ => C * (n : ℝ) ^ (k - s.re)) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left C
  have hbound : ∀ n : ℕ, ‖a n‖ / (n : ℝ) ^ s.re ≤ C * (n : ℝ) ^ (k - s.re) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ha0, Real.zero_rpow (by linarith : k - s.re ≠ 0)]
    · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hpow : (0 : ℝ) < (n : ℝ) ^ s.re := Real.rpow_pos_of_pos hnpos _
      rw [Real.rpow_sub hnpos, div_le_iff₀ hpow]
      calc ‖a n‖ ≤ C * (n : ℝ) ^ k := hC n
        _ = C * ((n : ℝ) ^ k / (n : ℝ) ^ s.re) * (n : ℝ) ^ s.re := by
          field_simp
  have hnorm : ∀ n : ℕ, ‖a n / (n : ℂ) ^ s‖ = ‖a n‖ / (n : ℝ) ^ s.re := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ha0]
    · rw [norm_div, Complex.norm_natCast_cpow_of_pos hn]
  have hsumL : Summable (fun n : ℕ => a n / (n : ℂ) ^ s) := by
    exact Summable.of_norm_bounded hmaj (fun n => (hnorm n).le.trans (hbound n))
  have h2pi : (0 : ℝ) < (2 * π) ^ s.re := Real.rpow_pos_of_pos (by positivity) _
  have hsum : Summable (fun n : ℕ => ‖a n‖ / (2 * π * (n : ℝ)) ^ s.re) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (hmaj.div_const ((2 * π) ^ s.re))
    rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg n), mul_comm, ← div_div]
    exact div_le_div_of_nonneg_right (hbound n) h2pi.le
  have hp : ∀ n : ℕ, a n = 0 ∨ 0 < 2 * π * (n : ℝ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inl ha0
    · exact Or.inr (by have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity)
  have hFF : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasSum (fun n : ℕ => a n * (Real.exp (-(2 * π * (n : ℝ)) * t) : ℂ)) (F t) := by
    intro t ht
    simpa only [neg_mul] using hF t ht
  have key : HasSum (fun n : ℕ => Complex.Gamma s * a n / (((2 * π * (n : ℝ) : ℝ)) : ℂ) ^ s)
      (mellin F s) :=
    hasSum_mellin (p := fun n : ℕ => 2 * π * (n : ℝ)) hp hσ hFF hsum
  have hterm : ∀ n : ℕ, Complex.Gamma s * a n / (((2 * π * (n : ℝ) : ℝ)) : ℂ) ^ s
      = (2 * π : ℂ) ^ (-s) * Complex.Gamma s * (a n / (n : ℂ) ^ s) := by
    intro n
    have h1 : (((2 * π * (n : ℝ) : ℝ)) : ℂ) ^ s
        = ((2 * π : ℝ) : ℂ) ^ s * ((n : ℝ) : ℂ) ^ s := by
      rw [Complex.ofReal_mul (2 * π) (n : ℝ)]
      exact Complex.mul_cpow_ofReal_nonneg (by positivity) (Nat.cast_nonneg n) s
    rw [h1, Complex.ofReal_natCast, Complex.cpow_neg]
    push_cast
    ring
  refine ⟨hsumL, ?_⟩
  rw [← key.tsum_eq, ← tsum_mul_left]
  exact tsum_congr hterm
