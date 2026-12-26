import OMAStatements.S_mo_432198

/-!
# The grim reaper: a graphical curve shortening flow with unbounded gradient

Source: https://mathoverflow.net/questions/432198
Credit: @Kay0k1

The post recalls that mean curvature flow of entire graphs is defined for Lipschitz initial data
(Ecker and Huisken) and asks whether it can be defined for weaker data. A Lipschitz bound is
not what graphical mean curvature flow needs in order to exist classically: the equation only
involves the gradient through the bounded quantity u_xx / (1 + u_x^2), and there are smooth
graphical solutions whose gradient is unbounded at every time. The basic one is the grim
reaper u(x, t) = t - log cos x on (-pi/2, pi/2). Main verifies it: for every x in the
interval and every t, (1) the time derivative of u is 1; (2) the space derivative of u is
tan x; (3) the derivative of tan at x is 1 + tan^2 x, so u_xx = 1 + u_x^2; (4) hence the
graphical mean curvature flow equation u_t = u_xx / (1 + u_x^2) holds; (5) the gradient
u_x = tan takes arbitrarily large values on the interval, so no time slice is Lipschitz.
Scope: verification of this one explicit one-dimensional solution, which is a graph over a
bounded interval and is smooth. Entire graphs, Holder or merely continuous initial data,
existence and uniqueness results and the higher-dimensional flow are not formalized, and
the question for Holder data is not decided. Weak fit, flagged.
-/

open OMA.S_mo_432198

theorem OMA.solution : type_of% @OMA.S_mo_432198.main := by
  intro x t hx
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold u
    exact (hasDerivAt_id t).sub_const _
  · unfold u
    have h := ((Real.hasDerivAt_cos x).log hc.ne').const_sub t
    exact h.congr_deriv (by rw [Real.tan_eq_sin_div_cos]; ring)
  · have h := Real.hasDerivAt_tan hc.ne'
    refine h.congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    linarith [Real.sin_sq_add_cos_sq x]
  · exact (div_self (by positivity)).symm
  · intro M
    refine ⟨Real.arctan (M + 1), Real.arctan_mem_Ioo _, ?_⟩
    rw [Real.tan_arctan]
    linarith
