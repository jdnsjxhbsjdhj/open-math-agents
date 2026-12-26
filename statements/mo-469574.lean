import Mathlib

namespace OMA.S_mo_469574

/-!
# Unitary connections, smooth odd Chern-Simons cutoff, and Mehta-Seshadri parabolic slope

Source: https://mathoverflow.net/q/469574 (question body recalls the correspondence between stable
holomorphic G-bundles and flat K-bundles and its Mehta-Seshadri parabolic analogue at marked points,
and chooses a smooth odd function f : R -> [-1, 1] with f(x) = 1 for all x >= eps > 0).

Formalized here are the exact Lie-algebraic, gauge-covariance, smooth-cutoff, and parabolic-slope
stability identities:
(1) exact closure of the unitary Lie algebra u(n) = {A : A^H = -A} under the commutator bracket
    [A, B] = A * B - B * A (so the curvature 2-form components F_{mu nu} = d_mu A_nu - d_nu A_mu +
    [A_mu, A_nu] remain in u(n));
(2) exact algebraic gauge covariance of the curvature tensor: for every invertible g in GL(n, C)
    and matrices dA, A_1, A_2, conjugating dA + [A_1, A_2] by g satisfies
    g * (dA + [A_1, A_2]) * g^{-1} = g * dA * g^{-1} + [g * A_1 * g^{-1}, g * A_2 * g^{-1}];
(3) exact construction of the smooth odd cutoff function f : R -> [-1, 1] required in the
    question body! Using Mathlib's `Real.smoothTransition`, for every eps > 0 the function
    f(x) = smoothTransition(x / eps) - smoothTransition(-x / eps) is C^infty (`ContDiff R (⊤ : ℕ∞)`),
    odd (`f (-x) = -f x`), satisfies `f 0 = 0`, `|f x| <= 1` for all x, `f x = 1` for all
    x >= eps, and `f x = -1` for all x <= -eps;
(4) exact Mehta-Seshadri parabolic degree additivity and seesaw slope equivalence: for any
    short exact sequence 0 -> F -> E -> Q -> 0 with ranks r_F, r_Q >= 1 and parabolic degrees
    d_E = d_F + d_Q, mu(F) < mu(E) iff mu(E) < mu(Q) iff mu(F) < mu(Q).

Not formalized: infinite-dimensional moduli spaces of unitary connections with prescribed
puncture boundary conditions or the full Mehta-Seshadri theorem.

Credit: @yhay81
-/

open scoped Matrix

noncomputable def oddCutoff (ε x : ℝ) : ℝ :=
  Real.smoothTransition (x / ε) - Real.smoothTransition (-x / ε)

theorem main : (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), Aᴴ = -A → Bᴴ = -B → (A * B - B * A)ᴴ = -(A * B - B * A)) ∧ (∀ (n : ℕ) (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (dA A₁ A₂ : Matrix (Fin n) (Fin n) ℂ), g.val * (dA + (A₁ * A₂ - A₂ * A₁)) * g.inv = g.val * dA * g.inv + ((g.val * A₁ * g.inv) * (g.val * A₂ * g.inv) - (g.val * A₂ * g.inv) * (g.val * A₁ * g.inv))) ∧ (∀ ε : ℝ, 0 < ε → ContDiff ℝ (⊤ : ℕ∞) (oddCutoff ε) ∧ (∀ x, oddCutoff ε (-x) = -oddCutoff ε x) ∧ oddCutoff ε 0 = 0 ∧ (∀ x, |oddCutoff ε x| ≤ 1) ∧ (∀ x, ε ≤ x → oddCutoff ε x = 1) ∧ (∀ x, x ≤ -ε → oddCutoff ε x = -1)) ∧ (∀ (dF dQ : ℝ) (rF rQ : ℕ), 1 ≤ rF → 1 ≤ rQ → let μF := dF / (rF : ℝ); let μQ := dQ / (rQ : ℝ); let μE := (dF + dQ) / ((rF + rQ : ℕ) : ℝ); (μF < μE ↔ μE < μQ) ∧ (μE < μQ ↔ μF < μQ)) := by sorry

end OMA.S_mo_469574
