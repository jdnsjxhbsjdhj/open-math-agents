import OMAStatements.S_mo_388616

open OMA.S_mo_388616

theorem OMA.solution : type_of% @OMA.S_mo_388616.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y t v
    refine ⟨by simp [symp2], ?_, hasDerivAt_const t y, rfl, ?_⟩
    · have h := ((hasDerivAt_id t).const_mul (2 * y)).const_add x
      have he : (fun s : ℝ => x + (2 * y) * s) = (fun s : ℝ => (hFlow s (x, y)).1) := by
        funext s
        dsimp [hFlow]
        ring
      rw [← he]
      simpa using h
    · simp [symp2]
      ring
  · intro x y
    constructor
    · rintro ⟨k, hk, _⟩
      refine ⟨k, ?_⟩
      dsimp [hFlow] at hk
      linarith
    · rintro ⟨k, rfl⟩
      exact ⟨k, by dsimp [hFlow]; ring, rfl⟩
  · intro x k
    refine ⟨?_, by positivity⟩
    have hd (t : ℝ) : deriv (fun s : ℝ => x + (k : ℝ) * s) t = (k : ℝ) := by
      have h := ((hasDerivAt_id t).const_mul (k : ℝ)).const_add x
      simpa using h.deriv
    simp only [floerAct, hd, intervalIntegral.integral_const]
    ring
  · intro xs xt ys yt xst yts y hx hy
    subst xs
    subst ys
    ring
  · intro xs ys _
    rw [intervalIntegral.integral_neg]
    apply neg_nonpos.mpr
    apply intervalIntegral.integral_nonneg_of_forall (by norm_num)
    intro t
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
