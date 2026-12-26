import OMAStatements.S_mo_457947

theorem OMA.solution : type_of% @OMA.S_mo_457947.main := by
  have factor (s c e u : ℝ) (hc : 0 < c) (he : e ≠ 0) :
      s / 4 * u + c / e * u ^ 2 = c / e * u * (u - (-e*s/(4*c))) := by
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro g s c e u hg hc he hu H
    have aux : s / 4 * u + c / e * u^2 ≤ 0 := by linarith
    constructor
    · rw [factor s c e u hc he.ne'] at aux
      by_contra! h
      have ha : 0 < u := lt_of_le_of_lt (le_max_left _ _) h
      have hb := sub_pos.mpr (lt_of_le_of_lt (le_max_right _ _) h)
      exact (not_lt_of_ge aux) (mul_pos (by positivity) hb)
    · intro hs
      have a : 0 ≤ c / e * u^2 := by positivity
      have b : 0 ≤ s / 4 * u := by positivity
      have z : u = 0 := by
        by_contra h
        have : 0 < s / 4 * u := by positivity
        linarith
      exact ⟨z,by linarith⟩
  · intro s c e M hc he
    let u := max M (max 0 (-e*s/(4*c)))
    have hu : 0 ≤ u := le_max_of_le_right (le_max_left _ _)
    have hb : -e*s/(4*c) ≤ u := le_max_of_le_right (le_max_right _ _)
    refine ⟨-(s/4*u+c/e*u^2),u,?_,le_max_left _ _,hu,by ring⟩
    rw [factor s c e u hc he.ne, neg_nonneg]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos hc.le he.le) hu)
      (sub_nonneg.mpr hb)
  · intro s c e hs hc he t
    exact ⟨div_pos (mul_pos_of_neg_of_neg (by linarith) hs) (by positivity),
      by rw [factor s c e t hc he.ne', show -e*s/(4*c) = t from rfl, sub_self, mul_zero]⟩
