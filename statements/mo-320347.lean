import Mathlib

namespace OMA.S_mo_320347

/-!
# Singular Hermitian metric exp(-log ||s||^2) h_L, gauge invariance, and regularized log Laplacian

Source: https://mathoverflow.net/q/320347 (question body constructs the singular metric
h_tilde_L = e^{-phi} h_L with phi = log ||s||^2_{h_L} from a section s in H^0(X, L), and
asks whether higher cohomology classes u in H^q(X, L) yield metrics; comment [C0] notes
cupping with an (n - q)-class into H^n equipped with a norm).

Formalized here are the exact analytic, gauge-invariance, and pairing-norm identities:
(1) exact normalization of the singular metric h_tilde_L = exp(-log h) * h = 1 wherever
    h = ||s||^2_{h_L} > 0, and exact gauge-rescaling invariance: replacing h_L by e^psi h_L
    shifts phi to phi + psi and leaves exp(-(phi + psi)) * (e^psi h_L) = exp(-phi) * h_L
    unchanged;
(2) exact harmonicity of the model singular weight phi(x, y) = log(x^2 + y^2) away from 0:
    d_xx phi + d_yy phi = 0 for all (x, y) != (0, 0);
(3) exact strict subharmonicity (positive curvature) of the smooth regularization
    phi_eps(x, y) = log(x^2 + y^2 + eps^2) for every eps > 0:
    d_xx phi_eps + d_yy phi_eps = 4 eps^2 / (x^2 + y^2 + eps^2)^2 > 0 everywhere on R^2;
(4) exact cup-product pullback seminorm (substantiating comment [C0]): for any bilinear
    pairing cup : V -> W -> C and fixed class w in W, setting p(v) = ||cup v w|| yields a
    seminorm (p(0) = 0, p(c * v) = |c| * p(v), p(v_1 + v_2) <= p(v_1) + p(v_2)) whose square
    scales by ||c||^2 when w is replaced by c * w.

Not formalized: current-theoretic Lelong numbers or singular metrics associated to arbitrary
higher cohomology classes u in H^q(X, L).

Credit: @yhay81
-/

theorem main : (∀ (h ψ : ℝ), 0 < h → Real.exp (-Real.log h) * h = 1 ∧ Real.exp (-(Real.log (Real.exp ψ * h))) * (Real.exp ψ * h) = 1 ∧ ∀ φ : ℝ, Real.exp (-(φ + ψ)) * Real.exp ψ = Real.exp (-φ)) ∧ (∀ (x y ε : ℝ), 0 < x ^ 2 + y ^ 2 + ε ^ 2 → (let φ : ℝ → ℝ → ℝ := fun u v => Real.log (u ^ 2 + v ^ 2 + ε ^ 2); deriv (fun u => deriv (fun t => φ t y) u) x + deriv (fun v => deriv (fun t => φ x t) v) y = 4 * ε ^ 2 / (x ^ 2 + y ^ 2 + ε ^ 2) ^ 2)) ∧ (∀ (x y : ℝ), (x, y) ≠ (0, 0) → (let φ : ℝ → ℝ → ℝ := fun u v => Real.log (u ^ 2 + v ^ 2); deriv (fun u => deriv (fun t => φ t y) u) x + deriv (fun v => deriv (fun t => φ x t) v) y = 0)) ∧ (∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (cup : V →ₗ[ℂ] (W →ₗ[ℂ] ℂ)) (w : W) (c : ℂ) (v₁ v₂ : V), (let p : V → ℝ := fun v => ‖cup v w‖; p 0 = 0 ∧ p (c • v₁) = ‖c‖ * p v₁ ∧ p (v₁ + v₂) ≤ p v₁ + p v₂ ∧ ‖cup v₁ (c • w)‖ ^ 2 = ‖c‖ ^ 2 * p v₁ ^ 2)) := by sorry

end OMA.S_mo_320347
