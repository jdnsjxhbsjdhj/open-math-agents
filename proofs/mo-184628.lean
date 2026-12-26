import OMAStatements.S_mo_184628

open OMA.S_mo_184628

theorem OMA.solution : type_of% @OMA.S_mo_184628.main := by
  intro n a b ha hb t
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    unfold warpedMetric
    rw [real_inner_comm]
    ring
  · intro u hu
    have h1 : -(a t) ^ 2 * (u.1 * u.1) = 0 := by
      have := hu (u.1, 0)
      simpa [warpedMetric] using this
    have h2 : (b t) ^ 2 * inner ℝ u.2 u.2 = 0 := by
      have := hu (0, u.2)
      simpa [warpedMetric] using this
    have hu1 : u.1 = 0 := by
      have hsq : (a t) ^ 2 ≠ 0 := pow_ne_zero 2 (ha t)
      have := mul_eq_zero.mp (by linarith : (a t) ^ 2 * (u.1 * u.1) = 0)
      exact mul_self_eq_zero.mp (this.resolve_left hsq)
    have hu2 : u.2 = 0 := by
      have hsq : (b t) ^ 2 ≠ 0 := pow_ne_zero 2 (hb t)
      have := (mul_eq_zero.mp h2).resolve_left hsq
      exact inner_self_eq_zero.mp this
    exact Prod.ext hu1 hu2
  · intro s hs
    simp only [warpedMetric, inner_zero_right, mul_zero, add_zero]
    have h1 : 0 < (a t) ^ 2 := sq_pos_of_ne_zero (ha t)
    have h2 : 0 < s * s := mul_self_pos.mpr hs
    nlinarith
  · intro x hx
    simp only [warpedMetric, mul_zero, zero_add]
    exact mul_pos (sq_pos_of_ne_zero (hb t)) (real_inner_self_pos.mpr hx)
  · intro u v
    simp [warpedMetric]
