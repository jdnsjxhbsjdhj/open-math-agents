import OMAStatements.S_mo_284154

open OMA.S_mo_284154 Filter

private theorem transform_sq (x : ℝ) :
    boundedTransform x ^ 2 = 1 - (1 + x ^ 2)⁻¹ := by
  have hp : 0 < 1 + x ^ 2 := by positivity
  rw [boundedTransform, div_pow, Real.sq_sqrt hp.le]
  field_simp
  <;> ring

private theorem transform_odd (x : ℝ) : boundedTransform (-x) = -boundedTransform x := by
  simp [boundedTransform, neg_sq, neg_div]

private theorem transform_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ boundedTransform x :=
  div_nonneg hx (Real.sqrt_nonneg _)

private theorem transform_pos {x : ℝ} (hx : 0 < x) : 0 < boundedTransform x :=
  div_pos hx (Real.sqrt_pos.2 (by positivity))

private theorem transform_increases {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    boundedTransform x < boundedTransform y := by
  have hy := hx.trans_lt hxy
  have hs : x ^ 2 < y ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hxy) (show 0 < y + x by linarith)]
  have hi : (1 + y ^ 2)⁻¹ < (1 + x ^ 2)⁻¹ :=
    (inv_lt_inv₀ (by positivity) (by positivity)).2 (by linarith)
  have hsq : boundedTransform x ^ 2 < boundedTransform y ^ 2 := by
    rw [transform_sq, transform_sq]
    linarith
  by_contra! h
  nlinarith [mul_nonneg (sub_nonneg.mpr h)
    (add_nonneg (transform_nonneg hx) (transform_nonneg hy.le))]

theorem OMA.solution : type_of% @OMA.S_mo_284154.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ d ds hd hs
    have hd' (a : R) : d * (d * a) = 0 := by rw [← mul_assoc, hd, zero_mul]
    have hs' (a : R) : ds * (ds * a) = 0 := by rw [← mul_assoc, hs, zero_mul]
    dsimp only
    repeat' apply And.intro
    all_goals
      simp only [add_mul, mul_add, sub_mul, mul_sub, mul_assoc, hd, hs, hd', hs',
        mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      <;> first | abel | noncomm_ring
  · intro lam ε t hl he
    dsimp only
    have hp : 0 < lam ^ ((1 + t) / 2) := Real.rpow_pos_of_pos hl _
    have hpow : lam ^ ((-1 + t) / 2) * lam = lam ^ ((1 + t) / 2) := by
      calc
        _ = lam ^ ((-1 + t) / 2) * lam ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hl]; congr 1 <;> ring
    have hv : lam ^ ((-1 + t) / 2) * (ε * lam) = ε * lam ^ ((1 + t) / 2) := by
      rw [mul_left_comm, hpow]
    have ha : |lam ^ ((-1 + t) / 2) * (ε * lam)| = lam ^ ((1 + t) / 2) := by
      have he' : |ε| = 1 := by rcases he with rfl | rfl <;> simp
      rw [hv, abs_mul, he', one_mul, abs_of_pos hp]
    exact ⟨hv, ha, ha.symm ▸ hp, by rw [ha, hv, mul_div_cancel_right₀ _ hp.ne']⟩
  · intro x
    refine ⟨transform_odd x, ?_⟩
    have hi : 0 < (1 + x ^ 2)⁻¹ := by positivity
    have hs := transform_sq x
    rw [← sq_abs] at hs
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ |boundedTransform x| + 1 by positivity)]
  · intro x y hxy
    by_cases hx : 0 ≤ x
    · exact transform_increases hx hxy
    · by_cases hy : y ≤ 0
      · have h := transform_increases (neg_nonneg.mpr hy) (neg_lt_neg hxy)
        rw [transform_odd, transform_odd] at h
        exact neg_lt_neg_iff.mp h
      · have h := transform_pos (neg_pos.mpr (lt_of_not_ge hx))
        rw [transform_odd] at h
        exact (neg_pos.mp h).trans (transform_pos (lt_of_not_ge hy))
  · have h : Tendsto (fun x : ℝ => 1 + x ^ 2) atTop atTop :=
      tendsto_atTop_mono (fun x => by dsimp [id]; nlinarith [sq_nonneg (2 * x - 1)]) tendsto_id
    have ht := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (tendsto_inv_atTop_zero.comp h)
    simpa only [Function.comp_apply, ← transform_sq, sub_zero] using ht
  · have h : Tendsto (fun x : ℝ => 1 + x ^ 2) atBot atTop :=
      tendsto_atTop_mono (fun x => by nlinarith [sq_nonneg (x + 1)]) tendsto_neg_atBot_atTop
    have ht := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (tendsto_inv_atTop_zero.comp h)
    simpa only [Function.comp_apply, ← transform_sq, sub_zero] using ht
