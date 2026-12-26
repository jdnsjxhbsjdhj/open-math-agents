import OMAStatements.S_mo_136685

/-!
Source: https://mathoverflow.net/questions/136685
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the question asks whether sublinearity of the G-expectation is what blocks a Malliavin integration by parts formula. Formalized core: a sublinear expectation (subadditive, positively homogeneous) is symmetric, E(-X) = -E(X), if and only if it is linear. A duality formula E[F delta(u)] = E[<DF,u>] valid for all F is linear in F on both sides, so it forces exactly this symmetry on its range; hence it can only hold on the linear part of a sublinear expectation. Also exhibited: a monotone, constant preserving sublinear expectation on R^2 (max of two linear scenarios, the two-point model of volatility uncertainty) that is not symmetric. Not formalized: G-Brownian motion itself or a Malliavin derivative on the G-expectation space.
-/

theorem OMA.solution : type_of% @OMA.S_mo_136685.main := by
  refine ⟨?_, ?_⟩
  · intro V _ _ E hsub hhom
    constructor
    · intro hsym
      refine ⟨?_, ?_⟩
      · intro x y
        apply le_antisymm (hsub x y)
        have h := hsub (-x) (-y)
        rw [← neg_add, hsym, hsym, hsym] at h
        linarith
      · intro c x
        rcases le_or_gt 0 c with hc | hc
        · exact hhom c x hc
        · have h := hhom (-c) x (by linarith)
          have h2 := hsym (c • x)
          rw [← neg_smul, h] at h2
          linarith
    · rintro ⟨_, hlin⟩ x
      have := hlin (-1) x
      simpa using this
  · refine ⟨fun x => max x.1 x.2, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y
      exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
        (add_le_add (le_max_right _ _) (le_max_right _ _))
    · intro c x hc
      simp [mul_max_of_nonneg _ _ hc]
    · intro x y h1 h2
      exact max_le_max h1 h2
    · simp
    · intro h
      have := h (1, 0)
      norm_num at this
