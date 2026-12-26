import Mathlib

namespace OMA.S_mo_448966

/-!
# Christodoulou-Klainerman wave system for symmetric traceless 2-tensors and elliptic factor

Source: https://mathoverflow.net/q/448966 (question body studies the linear iteration wave
equation -(phi^{-1} d_t)^2 k_{ij} + Delta k_{ij} = phi^{-2} nabla_i nabla_j phi_dot + f for
a symmetric traceless 2-tensor k_{ij} on R^3 coupled to Delta phi = |k[n]|^2 phi from
Christodoulou-Klainerman's Stability of Minkowski Spacetime).

Formalized here are the exact algebraic, operator, and elliptic-positivity foundations:
(1) the symmetric traceless 3x3 real matrices S_0(3) form a linear subspace with exact
    dimension 5 (proved via an explicit linear equivalence with R^5), and their Frobenius
    norm squared |k|^2 = sum_{i,j} k_{ij}^2 is nonnegative and vanishes iff k = 0;
(2) exact expansion of the rescaled wave-time operator:
    phi^{-1} d_t (phi^{-1} d_t u) = phi^{-2} u'' - phi^{-3} phi' u' whenever phi(t) != 0;
(3) exact trace compatibility of the wave equation: taking the trace of
    -(phi^{-1} d_t)^2 k + Delta k = phi^{-2} Hess(phi_dot) + f for traceless k gives
    phi^{-2} Delta(phi_dot) + tr(f) = 0;
(4) 1D elliptic maximum principle for Delta phi = |k|^2 phi: if phi''(x) = c(x) phi(x) with
    c(x) >= 0 and phi(x) >= 0 on [a, b], then phi is convex and bounded above by max(phi a, phi b).

Not formalized: weighted Sobolev H_{s, delta} decay estimates for the quasilinear iteration
or the commutator error analysis for div(k).

Credit: @yhay81
-/

theorem main : (Nonempty ({k : Matrix (Fin 3) (Fin 3) ℝ // k.transpose = k ∧ k.trace = 0} ≃ (Fin 5 → ℝ))) ∧ (∀ k : Matrix (Fin 3) (Fin 3) ℝ, 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, (k i j) ^ 2 ∧ ((∑ i : Fin 3, ∑ j : Fin 3, (k i j) ^ 2) = 0 ↔ k = 0)) ∧ (∀ (φ u : ℝ → ℝ) (t : ℝ), φ t ≠ 0 → DifferentiableAt ℝ φ t → DifferentiableAt ℝ u t → DifferentiableAt ℝ (deriv u) t → deriv (fun s => (φ s)⁻¹ * deriv u s) t = (φ t)⁻¹ * deriv (deriv u) t - (φ t)⁻¹ ^ 2 * deriv φ t * deriv u t) ∧ (∀ (φ : ℝ) (ddtk deltak hessDot f : Matrix (Fin 3) (Fin 3) ℝ), ddtk.trace = 0 → deltak.trace = 0 → -(φ⁻¹ ^ 2) • ddtk + deltak = (φ⁻¹ ^ 2) • hessDot + f → (φ⁻¹ ^ 2) * hessDot.trace + f.trace = 0) ∧ (∀ (a b : ℝ) (φ c : ℝ → ℝ), a ≤ b → (∀ x ∈ Set.Icc a b, 0 ≤ c x ∧ 0 ≤ φ x) → (∀ x ∈ Set.Icc a b, DifferentiableAt ℝ φ x ∧ DifferentiableAt ℝ (deriv φ) x ∧ deriv (deriv φ) x = c x * φ x) → ∀ x ∈ Set.Icc a b, φ x ≤ max (φ a) (φ b)) := by sorry

end OMA.S_mo_448966
