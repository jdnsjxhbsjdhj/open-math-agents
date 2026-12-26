import OMAStatements.S_mo_514498

open OMA.S_mo_514498

theorem OMA.solution : type_of% @OMA.S_mo_514498.main := by
  have lifts (M : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) (h : M.det = -1) :
      (z • M).det = 1 ↔ z = Complex.I ∨ z = -Complex.I := by
    rw [Matrix.det_smul, Fintype.card_fin, h]
    constructor
    · intro hz
      have he : (z - Complex.I) * (z + Complex.I) = 0 := by
        calc
          _ = z ^ 2 - Complex.I ^ 2 := by ring
          _ = 0 := by rw [Complex.I_sq]; linear_combination -hz
      rcases mul_eq_zero.mp he with he | he
      · exact Or.inl (sub_eq_zero.mp he)
      · exact Or.inr (eq_neg_of_add_eq_zero_left he)
    · rintro (rfl | rfl)
      · rw [Complex.I_sq]; norm_num
      · rw [neg_pow, Complex.I_sq]; norm_num
  refine ⟨lifts, ?_, ?_, ?_⟩
  · intro M h
    dsimp only
    let C : Matrix (Fin 2) (Fin 2) ℂ := M.map (fun x : ℝ => (x : ℂ))
    change (Complex.I • C).det = 1 ∧ ((-Complex.I) • C).det = 1 ∧ _
    have hd : C.det = -1 := by
      dsimp [C]
      rw [Matrix.det_fin_two] at h ⊢
      simp only [Matrix.map_apply]
      exact_mod_cast h
    have ht : C.trace = (M.trace : ℂ) := by
      simp [C, Matrix.trace, Matrix.diag]
    have hp : (Complex.I • C).det = 1 := (lifts C _ hd).2 (Or.inl rfl)
    have hm : ((-Complex.I) • C).det = 1 := (lifts C _ hd).2 (Or.inr rfl)
    have htp : (Complex.I • C).trace = Complex.I * (M.trace : ℂ) := by
      rw [Matrix.trace_smul, ht, smul_eq_mul]
    have htm : ((-Complex.I) • C).trace = -Complex.I * (M.trace : ℂ) := by
      rw [Matrix.trace_smul, ht, smul_eq_mul]
    refine ⟨hp, hm, htp, htm, ?_, ?_, ?_, ?_, ?_⟩
    · rw [htp]; simp [Complex.mul_re]
    · rw [htm]; simp [Complex.mul_re]
    · rw [smul_smul, neg_one_mul]
    · rw [smul_smul, neg_one_mul, neg_neg]
    · intro he
      have hz : Complex.I • C - (-Complex.I) • C = 0 := sub_eq_zero.mpr he
      rw [← sub_smul] at hz
      have hs : Complex.I - (-Complex.I) ≠ 0 := by
        intro hs
        have hi := congrArg Complex.im hs
        norm_num at hi
      rcases smul_eq_zero.mp hz with hh | hh
      · exact hs hh
      · simp [hh] at hd
  · intro μ hμ
    refine ⟨?_, ?_⟩
    · rw [add_mul, inv_mul_cancel₀ hμ]; ring
    · intro r hr hpos hneg
      have gap (x : ℝ) (hx : 0 < x) (hne : x ≠ 1) : 2 < x + x⁻¹ := by
        have hs : 0 < (x - 1)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
        by_contra! hle
        have hm := mul_le_mul_of_nonneg_right hle hx.le
        rw [add_mul, inv_mul_cancel₀ hx.ne'] at hm
        nlinarith
      rcases lt_or_gt_of_ne hr with hn | hp
      · have hg := gap (-r) (neg_pos.mpr hn) (by intro he; apply hneg; linarith)
        rw [inv_neg, ← neg_add] at hg
        exact lt_of_lt_of_le hg (neg_le_abs _)
      · exact lt_of_lt_of_le (gap r hp hpos) (le_abs_self _)
  · have hd : matM0.det = -1 := by norm_num [matM0, Matrix.det_fin_two]
    have ht : matM0.trace = 2 := by
      norm_num [matM0, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    refine ⟨hd, (lifts _ _ hd).2 (Or.inl rfl), (lifts _ _ hd).2 (Or.inr rfl), ?_, ?_, ?_⟩
    · rw [Matrix.trace_smul, ht, smul_eq_mul, mul_comm]
    · rw [Matrix.trace_smul, ht, smul_eq_mul]; ring
    · dsimp only
      have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
      have hc : (↑(Real.sqrt 2) : ℂ)^2 = 2 := by exact_mod_cast hs
      constructor
      · push_cast
        calc
          _ = Complex.I ^ 2 * ((↑(Real.sqrt 2) : ℂ)^2 - 1) + 1 := by ring
          _ = 0 := by rw [Complex.I_sq, hc]; norm_num
      · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
        have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
        linarith
