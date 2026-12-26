import Mathlib

/-!
Source: https://mathoverflow.net/questions/312273
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the question asks how to bound the sup norm of grad u for 2D incompressible Navier-Stokes on a bounded domain with no-slip boundary condition. Formalized: an exact benchmark on the unit disc showing what such a bound looks like and that it is attained. The swirling flow u = (1 - r^2) (-y, x) with pressure p = -(1 - r^2)^3 / 6 is a (stationary) solution of u_t - Laplace u + u . grad u + grad p = f, div u = 0 with forcing f = 8 (-y, x), it vanishes on the unit circle (no-slip), every entry of grad u is bounded by 2 on the closed disc, and the bound 2 = (1/4) sup |f| is attained at the boundary point (0, 1). So for this flow sup |grad u| is controlled linearly by sup |f| with an explicit sharp constant, and the maximum of the gradient sits on the boundary, where the vorticity equation gives no direct information. Not formalized: a general a priori estimate for arbitrary data.
-/

namespace OMA.S_mo_312273

theorem main :
  ∀ (u1 u2 p : ℝ → ℝ → ℝ),
    (∀ x y, u1 x y = -(1 - x ^ 2 - y ^ 2) * y) →
    (∀ x y, u2 x y = (1 - x ^ 2 - y ^ 2) * x) →
    (∀ x y, p x y = -(1 - x ^ 2 - y ^ 2) ^ 3 / 6) →
    (∀ x y, x ^ 2 + y ^ 2 = 1 → u1 x y = 0 ∧ u2 x y = 0) ∧
    (∀ x y, deriv (fun s => u1 s y) x + deriv (fun t => u2 x t) y = 0) ∧
    (∀ x y, -(deriv (deriv (fun s => u1 s y)) x + deriv (deriv (fun t => u1 x t)) y)
        + (u1 x y * deriv (fun s => u1 s y) x + u2 x y * deriv (fun t => u1 x t) y)
        + deriv (fun s => p s y) x = -8 * y) ∧
    (∀ x y, -(deriv (deriv (fun s => u2 s y)) x + deriv (deriv (fun t => u2 x t)) y)
        + (u1 x y * deriv (fun s => u2 s y) x + u2 x y * deriv (fun t => u2 x t) y)
        + deriv (fun t => p x t) y = 8 * x) ∧
    (∀ x y, x ^ 2 + y ^ 2 ≤ 1 →
        |deriv (fun s => u1 s y) x| ≤ 2 ∧ |deriv (fun t => u1 x t) y| ≤ 2 ∧
        |deriv (fun s => u2 s y) x| ≤ 2 ∧ |deriv (fun t => u2 x t) y| ≤ 2) ∧
    |deriv (fun t => u1 0 t) 1| = 2 := by
  sorry

end OMA.S_mo_312273
