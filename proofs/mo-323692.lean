import OMAStatements.S_mo_323692

open OMA.S_mo_323692

theorem OMA.solution : type_of% @OMA.S_mo_323692.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V _ _ ω α J hω hα t ht v hv
    refine ⟨J v, ne_of_gt ?_⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    have a := hω v hv
    have b := hα v hv
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]
      simpa using a
    · have := mul_pos h b
      have := mul_nonneg (sub_nonneg.2 ht.2) a.le
      linarith
  · simp [ip]
  · intro f g h1 h2
    ext x
    have e : x = x.1 • (1, 0) + x.2 • (0, 1) := by
      ext <;> simp
    rw [e, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul, h1, h2]
  · intro f lam hl h1 h2
    have e : ((1, -1) : ℤ × ℤ) = (1, 0) - (0, 1) := by simp
    rw [e, map_sub, h1, h2]
    have p := Real.pi_pos
    constructor
    · intro h
      by_contra hc
      have : 1 ≤ lam ^ 2 := by nlinarith [not_lt.1 hc]
      nlinarith
    · intro h
      have : lam ^ 2 < 1 := by nlinarith
      nlinarith
  · let M : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]
    let a : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ := Matrix.toLinearMap₂' ℝ M
    have av : ∀ v w, a v w = v 0 * w 1 - v 1 * w 0 + v 2 * w 3 - v 3 * w 2 := by
      intro v w
      simp [a, M, Matrix.toLinearMap₂'_apply, Fin.sum_univ_four]
      ring
    have nd : ∀ v : Fin 4 → ℝ, v ≠ 0 → ∃ w, a v w ≠ 0 := by
      intro v hv
      refine ⟨![-v 1, v 0, -v 3, v 2], fun h => hv ?_⟩
      rw [av] at h
      simp at h
      have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
      have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
      have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
      have h3 : v 3 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
      funext i
      fin_cases i <;> assumption
    refine ⟨a, -a, ?_, nd, ?_, ?_⟩
    · intro v
      rw [av]
      ring
    · intro v hv
      obtain ⟨w, hw⟩ := nd v hv
      exact ⟨w, by simpa using hw⟩
    · ext v w
      simp
