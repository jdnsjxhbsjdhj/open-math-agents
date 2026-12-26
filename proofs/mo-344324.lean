import OMAStatements.S_mo_344324

/-!
# Optimal C^{1,1} regularity in the model obstacle problem

Source: https://mathoverflow.net/questions/344324
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The question asks whether area minimizers constrained by an obstacle (a non mean convex
boundary) have C^{1,1} regularity at the contact set. Scope formalized here: the one-dimensional
model obstacle solution u(x) = max(x, 0)^2 / 2 (solving u'' = 1 on the non-contact set u > 0,
u = 0 on the contact set). main proves: u is differentiable everywhere with derivative max(x, 0);
this derivative is 1-Lipschitz (so u is C^{1,1}); u'' = 1 for x > 0 and u'' = 0 for x < 0; the
derivative is not differentiable at the free boundary point 0 (so u is not C^2); u >= 0 and
u = 0 on x <= 0. Thus C^{1,1} is the best regularity one can expect at contact. Existence and
regularity theory for minimal hypersurfaces in higher dimension is not formalized.
-/

open OMA.S_mo_344324

theorem OMA.solution : type_of% @OMA.S_mo_344324.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hR : HasDerivWithinAt u (max x 0) (Set.Ici 0) x ∨ x < 0 := by
      by_cases hx : 0 ≤ x
      · left
        have hd0 : HasDerivAt (fun y : ℝ => y * y / 2) ((1 * x + x * 1) / 2) x :=
          ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2
        have hd : HasDerivWithinAt (fun y : ℝ => y * y / 2) x (Set.Ici 0) x :=
          (hd0.congr_deriv (by ring)).hasDerivWithinAt
        rw [max_eq_left hx]
        refine hd.congr (fun y hy => ?_) ?_
        · show (max y 0) ^ 2 / 2 = y * y / 2
          rw [max_eq_left hy]; ring
        · show (max x 0) ^ 2 / 2 = x * x / 2
          rw [max_eq_left hx]; ring
      · right; exact not_le.1 hx
    have hL : HasDerivWithinAt u (max x 0) (Set.Iic 0) x ∨ 0 < x := by
      by_cases hx : x ≤ 0
      · left
        have hd : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Set.Iic 0) x :=
          hasDerivWithinAt_const x (Set.Iic 0) (0 : ℝ)
        rw [max_eq_right hx]
        refine hd.congr (fun y hy => ?_) ?_
        · show (max y 0) ^ 2 / 2 = 0
          rw [max_eq_right hy]; norm_num
        · show (max x 0) ^ 2 / 2 = 0
          rw [max_eq_right hx]; norm_num
      · right; exact not_le.1 hx
    rcases hR with hR | hneg
    · rcases hL with hL | hpos
      · have := hL.union hR
        rw [Set.Iic_union_Ici] at this
        exact hasDerivWithinAt_univ.1 this
      · exact hR.hasDerivAt (Ici_mem_nhds hpos)
    · rcases hL with hL | hpos
      · exact hL.hasDerivAt (Iic_mem_nhds hneg)
      · linarith
  · intro x y
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [max_eq_left hx, max_eq_left hy]
    · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx, abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy,
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_right hx, max_eq_right hy, sub_zero, abs_zero]
      exact abs_nonneg _
  · intro x hx
    have h : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact max_eq_left (le_of_lt hy)
  · intro x hx
    have h : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x (0 : ℝ)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact max_eq_right (le_of_lt hy)
  · intro h
    apply not_differentiableAt_abs_zero
    have h2 : DifferentiableAt ℝ (fun y : ℝ => 2 * max y 0 - y) 0 :=
      (h.const_mul 2).sub differentiableAt_id
    have heq : (fun y : ℝ => 2 * max y 0 - y) = fun y : ℝ => |y| := by
      funext y
      rcases le_total 0 y with hy | hy
      · rw [max_eq_left hy, abs_of_nonneg hy]; ring
      · rw [max_eq_right hy, abs_of_nonpos hy]; ring
    rw [heq] at h2
    exact h2
  · intro x
    show 0 ≤ (max x 0) ^ 2 / 2
    positivity
  · intro x hx
    show (max x 0) ^ 2 / 2 = 0
    rw [max_eq_right hx]; norm_num
