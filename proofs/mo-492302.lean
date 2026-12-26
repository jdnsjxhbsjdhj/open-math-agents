import OMAStatements.S_mo_492302

/-!
Source: https://mathoverflow.net/questions/492302
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the one-dimensional interval model of the collar-limit mechanism. In the
Schuricht and Schoenherr approach the boundary term of the Gauss-Green formula is not
an integral over a rectifiable boundary but a limit of averaged volume integrals over
thin inner neighbourhoods of the boundary, weighted by the gradient of the distance
function; the limit functional is a pure (finitely additive) measure concentrated on
the boundary. The theorem proves this formula for A = (a,b) and every C^1 function
F: the integral of F' over A equals the limit as delta -> 0+ of (1/delta) times the
integral of F over the inner collar at b minus the one at a (inner normal derivative
of the distance being +1 near a and -1 near b). Arbitrary Borel sets in R^n and the
construction of pure measures are not formalised.
-/

open OMA.S_mo_492302


theorem OMA.solution : type_of% @OMA.S_mo_492302.main := by
  intro F hF a b
  have hc : Continuous F := hF.continuous
  have key : ∀ (G : ℝ → ℝ), Continuous G → ∀ c : ℝ,
      Filter.Tendsto (fun δ : ℝ => δ⁻¹ * ∫ x in c..(c + δ), G x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (G c)) := by
    intro G hG c
    have h := (hG.integral_hasStrictDerivAt c c).hasDerivAt.tendsto_slope_zero_right
    simpa using h
  have hd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hftc : ∫ x in a..b, deriv F x = F b - F a := by
    apply intervalIntegral.integral_deriv_eq_sub
    · intro x _; exact hd x
    · exact (hF.continuous_deriv (by norm_num)).intervalIntegrable _ _
  rw [hftc]
  have h1 := key F hc a
  have h2 := key (fun x => F (-x)) (hc.comp continuous_neg) (-b)
  simp only [neg_neg] at h2
  have h3 := h2.sub h1
  refine h3.congr ?_
  intro δ
  rw [intervalIntegral.integral_comp_neg (fun x => F x)]
  have e : -(-b + δ) = b - δ := by ring
  rw [e, neg_neg]
  ring
