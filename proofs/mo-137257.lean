import OMAStatements.S_mo_137257

open OMA.S_mo_137257
open Real

lemma d1 (r : ℝ) : HasDerivAt h1 (-sin (2 * π * r) * (2 * π)) r := by
  have h := ((hasDerivAt_id r).const_mul (2 * π)).cos
  simp only [id_eq, mul_one] at h
  exact h

lemma d2 (r : ℝ) : HasDerivAt h2 (sin (2 * π * r) + r * (cos (2 * π * r) * (2 * π))) r := by
  have h := (hasDerivAt_id r).mul (((hasDerivAt_id r).const_mul (2 * π)).sin)
  simp only [id_eq, mul_one, one_mul] at h
  exact h

lemma Wf (r : ℝ) : W r = sin (2 * π * r) * cos (2 * π * r) + 2 * π * r := by
  unfold W
  rw [(d1 r).deriv, (d2 r).deriv]
  unfold h1 h2
  linear_combination (2 * π * r) * sin_sq_add_cos_sq (2 * π * r)

lemma Wf4 (r : ℝ) : W r = sin (4 * π * r) / 2 + 2 * π * r := by
  have e : 4 * π * r = 2 * (2 * π * r) := by ring
  rw [Wf, e, sin_two_mul]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_137257.main := by
  refine ⟨Wf, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rw [Wf4]
    have hx : 0 < 4 * π * r := by positivity
    have key : -(4 * π * r) < sin (4 * π * r) := by
      rcases le_or_gt (4 * π * r) π with h | h
      · have := sin_nonneg_of_nonneg_of_le_pi hx.le h
        linarith
      · have := neg_one_le_sin (4 * π * r)
        have := pi_gt_three
        linarith
    linarith
  · have hd : HasDerivAt (fun r => sin (4 * π * r) / 2) (2 * π) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).const_mul (4 * π)).sin).div_const 2
      simp only [id_eq, mul_one, mul_zero, cos_zero, one_mul] at h
      have e : 4 * π / 2 = 2 * π := by ring
      rwa [e] at h
    have h := hd.tendsto_slope_zero_right
    have h' := h.add_const (2 * π)
    have e : 2 * π + 2 * π = 4 * π := by ring
    rw [e] at h'
    refine h'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    simp only [zero_add, mul_zero, sin_zero, zero_div, sub_zero, smul_eq_mul]
    rw [Wf4]
    field_simp
  · intro s
    constructor
    · simp [form, h1, h2]
    · simp [form, h1, h2]
  · intro s r hs hs1 hr hr1 h
    simp only [form, Prod.mk.injEq] at h
    obtain ⟨ha, hb, hc⟩ := h
    rcases eq_or_lt_of_le hs1 with rfl | hs1'
    · simp at hc
    rcases eq_or_lt_of_le hs with rfl | hs0
    · simp only [sub_zero, one_mul, add_zero] at hb hc
      unfold h2 at hb
      unfold h1 at hc
      rcases mul_eq_zero.mp hb with rfl | hsin
      · simp at hc
      · have := sin_sq_add_cos_sq (2 * π * r)
        rw [hsin, hc] at this
        norm_num at this
    · have hsin : sin (π * r) = 0 := by
        have : s * (1 - s) ≠ 0 := mul_ne_zero hs0.ne' (by linarith)
        exact (mul_eq_zero.mp ha).resolve_left this
      have hr01 : r = 0 ∨ r = 1 := by
        rcases eq_or_lt_of_le hr with h0 | h0
        · exact Or.inl h0.symm
        rcases eq_or_lt_of_le hr1 with h1' | h1'
        · exact Or.inr h1'
        have : 0 < sin (π * r) := by
          refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
          nlinarith [pi_pos]
        linarith
      have hh : h1 r = 1 := by
        rcases hr01 with rfl | rfl <;> simp [h1]
      rw [hh] at hc
      linarith
