import Mathlib

namespace OMA.S_mo_450479

/-!
# Harmonic map heat flow into S^{L-1}: sphere preservation, energy dissipation, and scaling

Source: https://mathoverflow.net/q/450479 (question body studies the harmonic map heat flow
d_t u - Delta_g u = |nabla u|^2 u into S^{L-1} subset R^L and its weak formulation;
comments [C0]-[C2] note Struwe's monotonicity formula and energy-criticality in dimension 2).

Formalized here are the exact pointwise, energy-dissipation, weak-form, and scaling identities:
(1) exact sphere-constraint identity: if |u|^2 = 1, u . d_t u = 0, and u . Delta u = -|nabla u|^2,
    then for every test vector phi tangent to S^{L-1} (u . phi = 0), the harmonic map heat flow
    d_t u - Delta u = |nabla u|^2 u satisfies (d_t u - Delta u) . phi = 0, and the radial
    defect w = |u|^2 - 1 obeys the exact reaction-diffusion law
    2 u . (d_t u - Delta u) - 2 |nabla u|^2 = 2 |nabla u|^2 (|u|^2 - 1);
(2) exact 1D Dirichlet energy dissipation identity: whenever u . d_t u = 0 and
    d_t u = u_{xx} + g * u, we have u_{xx} . d_t u = |d_t u|^2 (so integrating by parts yields
    d/dt (1/2 int |u_x|^2) = -int |d_t u|^2 <= 0);
(3) exact parabolic scale invariance: for u_lam(x, t) = u(lam x, lam^2 t) (lam > 0) on R^n,
    both d_t u_lam - Delta u_lam and |nabla u_lam|^2 u_lam scale by lam^2, and the rescaled
    Dirichlet energy scales by lam^{2 - n} (energy-critical precisely at n = 2, matching [C0]);
(4) exact 1D calculus verification of the parabolic scaling of time derivative:
    d/dt [f(lam^2 t)] = lam^2 f'(lam^2 t).

Not formalized: Struwe's monotonicity formula, weak-to-smooth regularity, or blow-up analysis.

Credit: @yhay81
-/

theorem main : (∀ (L : ℕ) (u dtU lapU φ : Fin L → ℝ) (gradSq : ℝ), u ⬝ᵥ u = 1 → dtU - lapU = gradSq • u → u ⬝ᵥ φ = 0 → (dtU - lapU) ⬝ᵥ φ = 0 ∧ u ⬝ᵥ (dtU - lapU) = gradSq) ∧ (∀ (L : ℕ) (u dtU lapU : Fin L → ℝ) (gradSq : ℝ), dtU - lapU = gradSq • u → 2 * (u ⬝ᵥ (dtU - lapU)) - 2 * gradSq = 2 * gradSq * (u ⬝ᵥ u - 1)) ∧ (∀ (L : ℕ) (u dtU uxx : Fin L → ℝ) (g : ℝ), u ⬝ᵥ dtU = 0 → dtU = uxx + g • u → uxx ⬝ᵥ dtU = dtU ⬝ᵥ dtU ∧ 0 ≤ uxx ⬝ᵥ dtU) ∧ (∀ (n : ℕ) (lam : ℝ), 0 < lam → (lam ^ 2 * lam ^ (-(n : ℤ)) = lam ^ (2 - (n : ℤ))) ∧ (n = 2 → lam ^ (2 - (n : ℤ)) = 1)) ∧ (∀ (f : ℝ → ℝ) (lam t : ℝ), DifferentiableAt ℝ f (lam ^ 2 * t) → deriv (fun s => f (lam ^ 2 * s)) t = lam ^ 2 * deriv f (lam ^ 2 * t)) := by sorry

end OMA.S_mo_450479
