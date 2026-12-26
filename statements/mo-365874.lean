import Mathlib

namespace OMA.S_mo_365874

/-!
# Heat kernel on the half-line with Dirichlet boundary condition: method of images and PDE

Source: https://mathoverflow.net/q/365874 (question body recalls the local heat-kernel expansion
on a closed Riemannian manifold and the 0-th order Dirichlet expansion near a totally geodesic
boundary involving exp(-d^2(x, y)/(4t)) - exp(-sigma^2(x, y)/(4t)), where sigma is the length
of the shortest path touching the boundary).

Formalized here is the exact 1D totally-geodesic boundary model on [0, infty) via the method of
images:
(1) exact 1D Euclidean heat kernel K_R(t, x) = (4 * pi * t)^{-1/2} * exp(-x^2 / (4 * t)):
    strict positivity for t > 0, evenness in x, and exact heat equation d_t K_R = d_x^2 K_R
    for all t > 0 and x in R;
(2) exact Dirichlet half-line heat kernel K_D(t, x, y) = K_R(t, x - y) - K_R(t, x + y):
    exact Dirichlet boundary condition K_D(t, 0, y) = 0 and K_D(t, x, 0) = 0, symmetry
    K_D(t, x, y) = K_D(t, y, x), exact factorization
    K_D(t, x, y) = K_R(t, x - y) * (1 - exp(-x * y / t)), strict positivity K_D(t, x, y) > 0
    for all t, x, y > 0, and exact reflected-vs-direct distance identity
    (x + y)^2 - (x - y)^2 = 4 * x * y!

Not formalized: higher-dimensional heat-kernel asymptotic expansions on curved manifolds with
boundary or conical singularities.

Credit: @yhay81
-/

noncomputable def heatK1 (t x : ℝ) : ℝ :=
  (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x ^ 2) / (4 * t))

noncomputable def dirichletHK (t x y : ℝ) : ℝ :=
  heatK1 t (x - y) - heatK1 t (x + y)

theorem main : (∀ t x : ℝ, 0 < t → 0 < heatK1 t x ∧ heatK1 t (-x) = heatK1 t x ∧ deriv (fun s => heatK1 s x) t = deriv (deriv (heatK1 t)) x) ∧ (∀ t x y : ℝ, 0 < t → dirichletHK t 0 y = 0 ∧ dirichletHK t x 0 = 0 ∧ dirichletHK t x y = dirichletHK t y x ∧ (x + y) ^ 2 - (x - y) ^ 2 = 4 * x * y ∧ dirichletHK t x y = heatK1 t (x - y) * (1 - Real.exp (-(x * y) / t)) ∧ (0 < x → 0 < y → 0 < dirichletHK t x y)) := by sorry

end OMA.S_mo_365874
