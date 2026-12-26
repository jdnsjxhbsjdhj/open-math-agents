import OMAStatements.S_mo_347813
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_347813.main := by
  intro c hc
  have hlog : ∀ x : ℝ, 0 < x → HasDerivAt (fun t => c * Real.log t) (c / x) x := by
    intro x hx
    rw [div_eq_mul_inv]
    exact (Real.hasDerivAt_log hx.ne').const_mul c
  refine ⟨fun x hx => ⟨mul_div_cancel₀ c hx.ne', hlog x hx⟩, ?_⟩
  intro z hz
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t => z t - c * Real.log t) 0 x := by
    intro x hx
    have h := (hz x hx).sub (hlog x hx)
    rw [sub_self] at h
    exact h
  refine ⟨z 1 - c * Real.log 1, fun x hx => ?_⟩
  have h := isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hd y hy).deriv) (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr one_pos)
  linarith
