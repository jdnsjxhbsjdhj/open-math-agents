import Mathlib

namespace OMA.S_mo_419812

/-!
# Gaussian, Dirichlet, and Neumann heat kernels: exact PDE, normalization, and sharp bounds

Source: https://mathoverflow.net/q/419812 (question body studies Dirichlet and Neumann heat
kernels for the Laplacian in exterior domains Omega = R^N \ K with Gaussian bounds
phi * exp(-c_1 d^2 / (4t)) / (4 pi t)^{N/2} <= k <= Phi * exp(-c_2 d^2 / (4t)) / (4 pi t)^{N/2}
and asks for sharp bounds with c_1 = 1 and/or c_2 = 1).

Formalized here are the exact Euclidean, half-line Dirichlet, and half-line Neumann heat kernel
identities and sharp Gaussian bounds (with exact constant c = 1):
(1) exact 1D Euclidean Gaussian heat kernel k(x, y, t) = (4 pi t)^{-1/2} exp(-(x - y)^2 / (4t)):
    strict positivity for t > 0, symmetry k(x, y, t) = k(y, x, t), exact heat equation
    d_t k = d_{xx} k everywhere on R x R x (0, infty), and exact total mass normalization
    int_R k(x, y, t) dy = 1;
(2) exact monotonicity of the Gaussian exponent: for every c_1 >= 1 >= c_2, r in R, and t > 0,
    exp(-c_1 r^2 / (4t)) <= exp(-r^2 / (4t)) <= exp(-c_2 r^2 / (4t));
(3) exact half-line Dirichlet heat kernel k_D(x, y, t) = k(x, y, t) - k(x, -y, t):
    exact boundary condition k_D(0, y, t) = 0, exact sharp upper bound 0 < k_D(x, y, t) < k(x, y, t)
    for all x, y, t > 0 (so c_2 = 1 holds with Phi = 1!), and exact heat equation d_t k_D = d_{xx} k_D;
(4) exact half-line Neumann heat kernel k_N(x, y, t) = k(x, y, t) + k(x, -y, t):
    exact boundary condition d_x k_N(0, y, t) = 0, exact sharp two-sided bounds
    k(x, y, t) < k_N(x, y, t) <= 2 * k(x, y, t) for all x, y, t > 0 (so c_1 = c_2 = 1 holds with
    phi = 1, Phi = 2!), and exact heat equation d_t k_N = d_{xx} k_N.

Not formalized: Dirichlet/Neumann heat kernel asymptotics on general exterior domains R^N \ K
for non-empty compact obstacles K.

Credit: @yhay81
-/

noncomputable def heatK (x y t : ℝ) : ℝ :=
  (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x - y) ^ 2 / (4 * t))

noncomputable def heatD (x y t : ℝ) : ℝ := heatK x y t - heatK x (-y) t

noncomputable def heatN (x y t : ℝ) : ℝ := heatK x y t + heatK x (-y) t

theorem main : (∀ (x y t : ℝ), 0 < t → 0 < heatK x y t ∧ heatK x y t = heatK y x t ∧ deriv (fun s => heatK x y s) t = deriv (fun u => deriv (fun v => heatK v y t) u) x) ∧ (∀ (x t : ℝ), 0 < t → ∫ y : ℝ, heatK x y t = 1) ∧ (∀ (c₁ c₂ r t : ℝ), c₂ ≤ 1 → 1 ≤ c₁ → 0 < t → Real.exp (-c₁ * r ^ 2 / (4 * t)) ≤ Real.exp (-r ^ 2 / (4 * t)) ∧ Real.exp (-r ^ 2 / (4 * t)) ≤ Real.exp (-c₂ * r ^ 2 / (4 * t))) ∧ (∀ (x y t : ℝ), 0 < x → 0 < y → 0 < t → heatD 0 y t = 0 ∧ 0 < heatD x y t ∧ heatD x y t < heatK x y t ∧ deriv (fun s => heatD x y s) t = deriv (fun u => deriv (fun v => heatD v y t) u) x) ∧ (∀ (x y t : ℝ), 0 < x → 0 < y → 0 < t → deriv (fun v => heatN v y t) 0 = 0 ∧ heatK x y t < heatN x y t ∧ heatN x y t ≤ 2 * heatK x y t ∧ deriv (fun s => heatN x y s) t = deriv (fun u => deriv (fun v => heatN v y t) u) x) := by sorry

end OMA.S_mo_419812
