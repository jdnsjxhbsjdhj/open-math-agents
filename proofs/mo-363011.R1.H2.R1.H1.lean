import OMAReductions.R_mo_363011_R1_H2_R1

lemma mo363_lo (x y : ℝ) (k : 0 ≤ x) (h : x ≤ y) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp y := by
  have := Real.sum_le_exp_of_nonneg k 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at this
  linarith [Real.exp_le_exp.2 h]

lemma mo363_hi (x y : ℝ) (h : x ≤ y) (k : y ∈ Set.Icc 0 1) :
    Real.exp x ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 100 := by
  have := Real.exp_bound' k.1 k.2 (n := 5) (by simp)
  norm_num [Finset.sum_range_succ, Nat.factorial] at this
  linarith [Real.exp_le_exp.2 h]

lemma mo363_farey {q : ℚ} {x : ℝ} (a b c d : ℕ) (h : x = q) (k : a < b * x ∧ d * x < c) :
    a * q.den < b * q.num ∧ d * q.num < c * q.den := by
  rw [h, Rat.cast_def, mul_div_assoc', lt_div_iff₀ (by positivity), mul_div_assoc',
    div_lt_iff₀ (by positivity)] at k
  exact_mod_cast k

theorem OMA.solution : OMA.R_mo_363011_R1_H2_R1.H1 := by
  intro ω _ _ q _ _
  have : 0.567 < ω := by by_contra! h; nlinarith [mo363_hi _ _ h (by norm_num)]
  have : ω < 0.57 := by by_contra! h; nlinarith [mo363_lo _ _ (by norm_num) h]
  rw [neg_div, Real.exp_neg, Real.rpow_eq_pow, Real.rpow_def_of_pos two_pos]
  refine ⟨fun h => (mo363_farey 2 5 7 17 h ?_).elim (by omega),
    fun h => (mo363_farey 28 19 3 2 h ?_).elim (by omega)⟩ <;>
    push_cast <;> constructor <;>
    nlinarith [mo363_lo 0.89 (Real.pi * ω / 2) (by norm_num) (by nlinarith [Real.pi_gt_d2]),
      mo363_hi (Real.pi * ω / 2) 0.9 (by nlinarith [Real.pi_lt_d2]) (by norm_num),
      mo363_lo 0.39 (Real.log 2 * ω) (by norm_num) (by nlinarith [Real.log_two_gt_d9]),
      mo363_hi (Real.log 2 * ω) 0.4 (by nlinarith [Real.log_two_lt_d9]) (by norm_num),
      mul_inv_cancel₀ (Real.exp_ne_zero (Real.pi * ω / 2))]
