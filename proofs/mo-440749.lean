import OMAStatements.S_mo_440749
open OMA.S_mo_440749 in
theorem OMA.solution : type_of% @OMA.S_mo_440749.main := by
  refine ⟨?_, fun lam R hl hR => ?_, ?_, fun bm k h => ?_⟩
  · intro F Fp Fm
    have h4 : normSq6 F = normSq6 Fp + normSq6 Fm := by
      simp [normSq6, Fin.sum_univ_six, hodge4, Fp, Fm]; ring
    have h5 : instCharge F = normSq6 Fp - normSq6 Fm := by
      simp [instCharge, normSq6, Fin.sum_univ_six, hodge4, Fp, Fm]; ring
    have nn : ∀ G : Fin 6 → ℝ, 0 ≤ normSq6 G := fun G =>
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have z : ∀ G : Fin 6 → ℝ, normSq6 G = 0 ↔ G = 0 := fun G => by
      unfold normSq6
      rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _]
      simp [funext_iff]
    refine ⟨by funext i; fin_cases i <;> simp [hodge4], by funext i; fin_cases i <;> simp [hodge4, Fp] <;> ring, by funext i; fin_cases i <;> simp [hodge4, Fm] <;> ring, h4, h5, abs_le.2 ⟨by linarith [nn Fp], by linarith [nn Fm]⟩, ?_, ?_⟩
    · rw [← z Fm]
      constructor <;> intro h <;> linarith
    · rw [← z Fp]
      constructor <;> intro h <;> linarith
  · have hd : ∀ r : ℝ, HasDerivAt (bpstAntideriv lam) (2 * Real.pi ^ 2 * r ^ 3 * (lam ^ 4 / (lam ^ 2 + r ^ 2) ^ 4)) r := fun r => by
      have hp : 0 < lam ^ 2 + r ^ 2 := by positivity
      refine ((((hasDerivAt_pow 4 r).const_mul (Real.pi ^ 2)).mul ((hasDerivAt_pow 2 r).add_const (3 * lam ^ 2))).div ((((hasDerivAt_pow 2 r).const_add (lam ^ 2)).pow 3).const_mul 6) (mul_ne_zero (by norm_num) (pow_ne_zero _ hp.ne'))).congr_deriv ?_
      simp only [Pi.pow_apply, Pi.mul_apply]
      field_simp
      ring
    refine ⟨hd R, ?_, ?_⟩
    · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt fun r _ => hd r]
      · simp [bpstAntideriv]
      · apply Continuous.intervalIntegrable
        have : ∀ r : ℝ, (lam ^ 2 + r ^ 2) ^ 4 ≠ 0 := fun r => by positivity
        fun_prop (disch := exact this _)
    · unfold bpstAntideriv
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have : 0 < 3 * lam ^ 4 * R ^ 2 + lam ^ 6 := by positivity
      nlinarith [mul_pos Real.pi_pos Real.pi_pos]
  · intro a b c cr
    exact ⟨by funext i; fin_cases i <;> simp [cr] <;> ring, by simp [cr, dotProduct, Fin.sum_univ_three]; ring⟩
  · obtain ⟨h1, h2⟩ := max_le_iff.1 h
    constructor <;> rify <;> linarith
