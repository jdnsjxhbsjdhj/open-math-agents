import OMAStatements.S_mo_368357

/-!
Source: https://mathoverflow.net/questions/368357
Credit: @Kay0k1

Local order-four quotient of the disk, on the positive real ray x = t².
The potential -log(1-sqrt(x)) pulls back under z = w⁴ to the disk
potential -log(1-|w|²). Prove uniform boundedness near zero, the exact
coordinate derivative and its unboundedness. This is a local conical
model, not an intrinsic gradient estimate or a global example on the
semiample canonical model of the question.
-/

-- Shorter proof by KoaOkano.
theorem OMA.solution : type_of% @OMA.S_mo_368357.main := by
  intro φ
  have h (t : ℝ) (ht : 0 < t) (hh : t ≤ 1/2) :
      0 ≤ φ (t^2) ∧ φ (t^2) ≤ Real.log 2 ∧ HasDerivAt φ (1 / (2*t*(1-t))) (t^2) := by
    have h1 : 0 < 1 - t := by linarith
    have he : φ (t^2) = -Real.log (1-t) := by simp [φ, Real.sqrt_sq ht.le]
    rw [he]
    refine ⟨neg_nonneg.mpr (Real.log_nonpos h1.le (by linarith)), ?_, ?_⟩
    · rw [← Real.log_inv]
      apply Real.log_le_log (by positivity)
      rw [inv_le_iff_one_le_mul₀ h1]
      linarith
    · have d := (Real.hasDerivAt_sqrt (show t^2 ≠ 0 by positivity)).const_sub 1
      have e := (d.log (by simpa [Real.sqrt_sq ht.le] using h1.ne')).neg
      rw [Real.sqrt_sq ht.le] at e
      rw [show 1 / (2*t*(1-t)) = -(-(1 / (2*t)) / (1-t)) by rw [div_mul_eq_div_div,neg_div,neg_neg]]
      exact e
  refine ⟨h, ?_⟩
  intro B δ hB hδ
  obtain ⟨t,ht,hu⟩ := exists_between (show (0:ℝ) < min (min (1/2) δ) (1/(2*B)) by positivity)
  obtain ⟨u,v⟩ := lt_min_iff.mp hu
  obtain ⟨u,w⟩ := lt_min_iff.mp u
  refine ⟨t^2, by positivity, lt_trans (show t^2 < t by nlinarith) w, ?_⟩
  have a : 0 < 1 - t := by linarith
  rw [(h t ht u.le).2.2.deriv,lt_div_iff₀ (by positivity)]
  rw [lt_div_iff₀ (by positivity)] at v
  nlinarith [mul_pos hB (sq_pos_of_pos ht)]
