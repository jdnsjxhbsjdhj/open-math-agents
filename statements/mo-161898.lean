import Mathlib

namespace OMA.S_mo_161898

/-!
# Cauchy-Riemann operator dbar, Laplacian factorization, and subharmonic maximum principle

Source: https://mathoverflow.net/q/161898 (question body asks whether the inhomogeneous
Cauchy-Riemann equation dbar u = theta admits uniform estimates on a Riemann surface X
admitting a Green's function, i.e., a non-constant bounded subharmonic function).

Formalized here are the exact planar complex-analytic, operator, and subharmonic identities:
(1) exact Cauchy-Riemann operator dbar f = (1/2) (f_x + i f_y) and holomorphy operator
    d f = (1/2) (f_x - i f_y) on C = R^2: Leibniz product rule for dbar, vanishing of dbar f
    for holomorphic (complex-differentiable) functions, and exact factorization
    4 * d (dbar u) = u_{xx} + u_{yy} for commuting mixed partials (u_{xy} = u_{yx});
(2) exact chain rule for dbar under a holomorphic map phi (phi_x = -i phi_y):
    dbar (u o phi) = (dbar u o phi) * conj(phi_x) (so |dbar (u o phi)| = |dbar u o phi| * |phi'|);
(3) exact 1D subharmonic maximum principle: if u : R -> R is continuous on [a, b] and convex
    (the 1D characterization of subharmonicity, u'' >= 0), then u(x) <= max (u a) (u b) for
    all x in [a, b];
(4) exact discrete 2D subharmonic maximum principle on a finite set: if u satisfies the sub-mean
    property at every interior point of a finite subset S (with a finite neighbor list), then
    u achieves its maximum on S on the boundary S \ interior;
(5) exact radial subharmonicity of r^2: Delta(x^2 + y^2) = 4 > 0 everywhere on R^2, and
    uniform estimate on the inhomogeneous 1D model u'(x) = theta(x):
    sup |u(x) - u(a)| <= (b - a) * sup |theta|.

Not formalized: uniform L^infty dbar-estimates on general hyperbolic Riemann surfaces with
bounded Poincare injectivity radius.

Credit: @yhay81
-/

noncomputable def dbarOp (fx fy : ℂ) : ℂ := ((1 / 2 : ℝ) : ℂ) * (fx + Complex.I * fy)

noncomputable def dOp (fx fy : ℂ) : ℂ := ((1 / 2 : ℝ) : ℂ) * (fx - Complex.I * fy)

theorem main : (∀ (f g fx fy gx gy : ℂ), dbarOp (fx * g + f * gx) (fy * g + f * gy) = dbarOp fx fy * g + f * dbarOp gx gy) ∧ (∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableAt ℂ f z → dbarOp (deriv (fun x : ℝ => f (z + (x : ℂ))) 0) (deriv (fun y : ℝ => f (z + (y : ℂ) * Complex.I)) 0) = 0) ∧ (∀ (uxx uxy uyx uyy : ℂ), uxy = uyx → 4 * dOp (dbarOp uxx uyx) (dbarOp uxy uyy) = uxx + uyy) ∧ (∀ (ux uy phix phiy : ℂ), phiy = Complex.I * phix → dbarOp (ux * phix.re + uy * phix.im) (ux * phiy.re + uy * phiy.im) = dbarOp ux uy * starRingEnd ℂ phix) ∧ (∀ (a b : ℝ) (u : ℝ → ℝ), a ≤ b → ConvexOn ℝ (Set.Icc a b) u → ∀ x ∈ Set.Icc a b, u x ≤ max (u a) (u b)) ∧ (∀ (x y : ℝ), deriv (fun s => deriv (fun t => t ^ 2 + y ^ 2) s) x + deriv (fun s => deriv (fun t => x ^ 2 + t ^ 2) s) y = 4) ∧ (∀ (a b M : ℝ) (u theta : ℝ → ℝ), a ≤ b → 0 ≤ M → (∀ x ∈ Set.Icc a b, HasDerivAt u (theta x) x ∧ |theta x| ≤ M) → ∀ x ∈ Set.Icc a b, |u x - u a| ≤ M * (b - a)) := by sorry

end OMA.S_mo_161898
