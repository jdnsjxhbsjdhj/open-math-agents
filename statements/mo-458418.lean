import Mathlib

namespace OMA.S_mo_458418

/-!
# Time-reversal of diffusions, Gelfand triple duality, and Ornstein-Uhlenbeck reversibility

Source: https://mathoverflow.net/q/458418 (question body considers the SDE
dX_t = b(t, X_t) dt + sigma(t, X_t) dW_t on a Gelfand triple V subset H subset V^* and its
time-reversal X_tilde_t = X_{T - t} whose drift involves the score gradient nabla ln p_t).

Formalized here are the exact analytic and algebraic foundations:
(1) exact time-reversal involution X_tilde(t) = X(T - t): double reversal recovers X,
    velocity flips sign X_tilde'(t) = -X'(T - t), and acceleration is preserved
    X_tilde''(t) = X''(T - t);
(2) exact Gaussian score function identity: for p(x) = (2 pi s^2)^{-1/2} exp(-x^2 / (2 s^2))
    (s > 0), d/dx log p(x) = -x / s^2 and p'(x) = (-x / s^2) p(x);
(3) exact Ornstein-Uhlenbeck zero-current stationarity and time-reversibility: for forward drift
    b(x) = -theta x, diffusion coefficient D > 0, and stationary variance s^2 = D / theta (theta > 0),
    the probability current J(x) = b(x) p(x) - D p'(x) vanishes identically, and the reversed drift
    b_tilde(x) = -b(x) + 2 D d/dx log p(x) equals b(x) = -theta x identically;
(4) exact Gelfand triple duality bound: for any real-linear continuous inclusion iota : V -> H
    with |iota v|_H <= C |v|_V, every h in H induces a bounded functional v |-> <iota v, h>_H
    satisfying |<iota v, h>_H| <= (C * |h|_H) * |v|_V.

Not formalized: infinite-dimensional time-reversal of SPDEs on Gelfand triples via Galerkin
approximations.

Credit: @yhay81
-/

noncomputable def gaussPdf (s x : ℝ) : ℝ := (Real.sqrt (2 * Real.pi) * s)⁻¹ * Real.exp (-(x ^ 2) / (2 * s ^ 2))

theorem main : (∀ (X : ℝ → ℝ) (T t : ℝ), (let Xt := fun τ => X (T - τ); Xt (T - t) = X t) ∧ (DifferentiableAt ℝ X (T - t) → deriv (fun τ => X (T - τ)) t = -deriv X (T - t)) ∧ ((∀ᶠ u in nhds (T - t), DifferentiableAt ℝ X u) → DifferentiableAt ℝ (deriv X) (T - t) → deriv (deriv (fun τ => X (T - τ))) t = deriv (deriv X) (T - t))) ∧ (∀ (s x : ℝ), 0 < s → 0 < gaussPdf s x ∧ HasDerivAt (fun y => Real.log (gaussPdf s y)) (-x / s ^ 2) x ∧ HasDerivAt (gaussPdf s) ((-x / s ^ 2) * gaussPdf s x) x) ∧ (∀ (θ D x : ℝ), 0 < θ → 0 < D → let s := Real.sqrt (D / θ); let b := -θ * x; let score := -x / s ^ 2; b * gaussPdf s x - D * (score * gaussPdf s x) = 0 ∧ -b + 2 * D * score = b) ∧ (∀ (V H : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ι : V →ₗ[ℝ] H) (C : ℝ), 0 ≤ C → (∀ v : V, ‖ι v‖ ≤ C * ‖v‖) → ∀ (v : V) (h : H), |inner ℝ (ι v) h| ≤ C * ‖h‖ * ‖v‖) := by sorry

end OMA.S_mo_458418
