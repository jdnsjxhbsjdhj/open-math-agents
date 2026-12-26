import OMAStatements.S_mo_235311

open OMA.S_mo_235311

theorem OMA.solution : type_of% @OMA.S_mo_235311.main := by
  have levi (v w : ℝ × ℝ) : stdLevi v w = v.1 * w.1 + v.2 * w.2 := by
    change v.1 * w.1 - v.2 * -w.2 = _
    ring
  have pos (v : ℝ × ℝ) (hv : v ≠ 0) : 0 < stdLevi v v := by
    rw [levi]
    rcases v with ⟨x, y⟩
    change 0 < x * x + y * y
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by
        intro hy
        apply hv
        subst x
        subst y
        rfl
      simpa [hx] using mul_self_pos.mpr hy
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hx) (mul_self_nonneg y)
  have scale (φ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (c : ℝ)
      (hJ : ∀ v, φ (stdJ v) = stdJ (φ v))
      (hω : ∀ v w, stdOmega (φ v) (φ w) = c * stdOmega v w)
      (v w : ℝ × ℝ) : stdLevi (φ v) (φ w) = c * stdLevi v w := by
    unfold stdLevi
    rw [← hJ w]
    exact hω v (stdJ w)
  refine ⟨?_, levi, pos, ?_, ?_, ?_⟩
  · intro v
    apply Prod.ext
    · rfl
    · rfl
  · intro φ c hJ hω
    refine ⟨scale φ c hJ hω, ?_⟩
    intro hφ
    have hex : ∃ v, φ v ≠ 0 := by
      by_contra! hn
      apply hφ
      apply LinearMap.ext
      intro v
      exact hn v
    obtain ⟨v, hv⟩ := hex
    have hv' : v ≠ 0 := by
      intro he
      subst v
      exact hv (map_zero φ)
    have hp := pos (φ v) hv
    rw [scale φ c hJ hω] at hp
    exact pos_of_mul_pos_left hp (le_of_lt (pos v hv'))
  · intro v w
    change v.1 * -w.2 - -v.2 * w.1 = -(v.1 * w.2 - v.2 * w.1)
    ring
  · rintro ⟨φ, hJ, hω⟩
    have hs := scale φ (-1) hJ (by
      intro v w
      simpa only [neg_one_mul] using hω v w) (1, 0) (1, 0)
    rw [levi, levi] at hs
    norm_num at hs
    nlinarith [mul_self_nonneg (φ (1, 0)).1, mul_self_nonneg (φ (1, 0)).2]
