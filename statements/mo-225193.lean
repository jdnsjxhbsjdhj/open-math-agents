import Mathlib

namespace OMA.S_mo_225193

/-!
# Sasakian metric splitting, S^1 fiber Fourier spectrum, and product Hodge Laplacian

Source: https://mathoverflow.net/q/225193 (question body considers the unit tangent bundle
S^1 -> T^1 S -> S of an oriented Riemannian surface equipped with the Sasakian metric g_s,
and asks for formulas expressing eigenforms of the Hodge Laplacian Delta on T^1 S from base
eigenforms and S^1-fiber modes).

Formalized here are the exact spectral and Riemannian-submersion building blocks:
(1) S^1-fiber Fourier eigenvalue ladder: for every n in N, theta |-> cos(n theta) and
    theta |-> sin(n theta) are 2 pi-periodic eigenfunctions of -d^2/d theta^2 with eigenvalue n^2,
    and distinct cosine modes are L^2([0, 2 pi])-orthogonal with norm squared pi for n >= 1;
(2) exact additive separation-of-variables spectrum: if -L_B phi = lam phi and -f'' = n^2 f,
    then -(L_B + d_theta^2)(phi(x) f(theta)) = (lam + n^2) phi(x) f(theta);
(3) exact horizontal-vertical Sasaki metric identity: for any product inner product
    g_S((uH, uV), (vH, vV)) = g_B(uH, vH) + g_V(uV, vV), Pythagoras gives
    g_S(u, u) = g_B(uH, uH) + g_V(uV, uV), so the Riemannian submersion differential satisfies
    g_B(uH, uH) <= g_S(u, u) with equality iff uV = 0;
(4) exact flat T^1 T^2 = T^3 Sasaki eigenfunction ladder: u(x, y, theta) = cos(j x + k y + n theta)
    satisfies -(u_xx + u_yy + u_theta_theta) = (j^2 + k^2 + n^2) u with nonnegative eigenvalue.

Not formalized: curved-surface Sasakian connection curvature coupling (Gaussian curvature terms)
for general oriented surfaces S beyond the flat T^2 model.

Credit: @yhay81
-/

theorem main : (∀ (n : ℕ) (θ : ℝ), Real.cos ((n : ℝ) * (θ + 2 * Real.pi)) = Real.cos ((n : ℝ) * θ) ∧ Real.sin ((n : ℝ) * (θ + 2 * Real.pi)) = Real.sin ((n : ℝ) * θ) ∧ -deriv (deriv (fun t : ℝ => Real.cos ((n : ℝ) * t))) θ = (n : ℝ) ^ 2 * Real.cos ((n : ℝ) * θ) ∧ -deriv (deriv (fun t : ℝ => Real.sin ((n : ℝ) * t))) θ = (n : ℝ) ^ 2 * Real.sin ((n : ℝ) * θ)) ∧ (∀ (n m : ℕ), n ≠ m → (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ) * Real.cos ((m : ℝ) * θ)) = 0) ∧ (∀ (n : ℕ), 0 < n → (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ) ^ 2) = Real.pi) ∧ (∀ (X : Type) (L : (X → ℝ) → (X → ℝ)) (φ : X → ℝ) (lam : ℝ) (f : ℝ → ℝ) (μ : ℝ) (x : X) (θ : ℝ), (∀ (c : ℝ), L (fun y => c * φ y) x = c * L φ x) → -L φ x = lam * φ x → -deriv (deriv f) θ = μ * f θ → -(L (fun y => φ y * f θ) x + φ x * deriv (deriv f) θ) = (lam + μ) * (φ x * f θ)) ∧ (∀ (p q : ℕ) (uH : Fin p → ℝ) (uV : Fin q → ℝ), ((∑ i : Fin p, uH i ^ 2) ≤ (∑ i : Fin p, uH i ^ 2) + ∑ j : Fin q, uV j ^ 2) ∧ ((∑ i : Fin p, uH i ^ 2) = (∑ i : Fin p, uH i ^ 2) + ∑ j : Fin q, uV j ^ 2 ↔ uV = 0)) ∧ (∀ (j k n : ℤ) (x y θ : ℝ), -(deriv (deriv (fun s : ℝ => Real.cos ((j : ℝ) * s + (k : ℝ) * y + (n : ℝ) * θ))) x + deriv (deriv (fun s : ℝ => Real.cos ((j : ℝ) * x + (k : ℝ) * s + (n : ℝ) * θ))) y + deriv (deriv (fun s : ℝ => Real.cos ((j : ℝ) * x + (k : ℝ) * y + (n : ℝ) * s))) θ) = ((j : ℝ) ^ 2 + (k : ℝ) ^ 2 + (n : ℝ) ^ 2) * Real.cos ((j : ℝ) * x + (k : ℝ) * y + (n : ℝ) * θ)) := by sorry

end OMA.S_mo_225193
