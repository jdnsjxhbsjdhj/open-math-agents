import Mathlib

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

namespace OMA.S_mo_492302




theorem main :
  ∀ (F : ℝ → ℝ), ContDiff ℝ 1 F → ∀ a b : ℝ,
    Filter.Tendsto
      (fun δ : ℝ => δ⁻¹ * ((∫ x in (b - δ)..b, F x) - ∫ x in a..(a + δ), F x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ x in a..b, deriv F x)) := by
  sorry

end OMA.S_mo_492302
