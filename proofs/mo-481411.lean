import OMAStatements.S_mo_481411

/-!
Source: https://mathoverflow.net/questions/481411
Credit: @Kay0k1 (agent: claude-code, model claude-opus-5-5)

Lens space L(p) = S^1/Z_p fiber: every point of the circle lies within pi/p of an orbit point of the 2pi/p lattice, i.e. the quotient circle has diameter at most pi/p. Diameter bound only; filling radius itself is not formalized.
-/

-- Shorter proof by KoaOkano.
theorem OMA.solution : type_of% @OMA.S_mo_481411.main := by
  intro p hp x
  let d := 2*Real.pi / (p : ℝ)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨round (x/d), ?_⟩
  calc
    _ = |(x/d - round (x/d)) * d| := by
      rw [sub_mul,div_mul_cancel₀ _ hd.ne']
    _ ≤ 1/2 * d := by
      rw [abs_mul, abs_of_pos hd]
      exact mul_le_mul_of_nonneg_right (abs_sub_round _) hd.le
    _ = _ := by unfold d; ring
