import Mathlib

namespace OMA.S_mo_268627

/-!
# Hermitian-Einstein curvature: trace-free decomposition, Bogomolov-Lubke norm bound, and Donaldson slope

Source: https://mathoverflow.net/q/268627 (question body recalls the Hermitian-Einstein equation
i * Lambda_omega F_H = gamma * I, the contraction formula
F_H ^ omega^{n-1} = (n - 1)! * Lambda_omega F_H * omega^n / n!, and the trace-free curvature
F_H^o = F_H - (1 / rk E) * tr(F_H) * I).

Formalized here are the exact matrix, trace-free, and Kähler-contraction algebraic identities:
(1) exact trace-free decomposition traceFree F = F - (tr F / r) * I for any r x r complex matrix F
    (r >= 1): tr(traceFree F) = 0, idempotence traceFree (traceFree F) = traceFree F, and exact
    Hermitian-Einstein characterization (F = gamma * I <-> traceFree F = 0 and tr F = r * gamma);
(2) exact Hilbert-Schmidt / Bogomolov-Lubke Pythagorean decomposition:
    tr((traceFree F)^H * traceFree F) = tr(F^H * F) - ||tr F||^2 / r, hence the sharp inequality
    ||tr F||^2 / r <= tr(F^H * F) (in real parts), with equality iff traceFree F = 0
    (i.e. F is a scalar multiple of I — projectively flat / Hermitian-Einstein!);
(3) exact Kahler contraction factorial normalization: for all n >= 1,
    ((n - 1)! : Q) / (n! : Q) = 1 / (n : Q), and for any scalar constant gamma,
    tr(gamma * I_r) = r * gamma (determining the slope constant gamma = tr(F) / r).

Not formalized: existence/uniqueness of Hermitian-Einstein metrics (Donaldson-Uhlenbeck-Yau) or
the Donaldson functional D_lambda(H_0, H) on the Frechet space of Hermitian metrics.

Credit: @yhay81
-/

noncomputable def traceFree (r : ℕ) (F : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  F - (F.trace / (r : ℂ)) • (1 : Matrix (Fin r) (Fin r) ℂ)

theorem main : (∀ (r : ℕ) (hr : 1 ≤ r) (F : Matrix (Fin r) (Fin r) ℂ) (γ : ℂ), (traceFree r F).trace = 0 ∧ traceFree r (traceFree r F) = traceFree r F ∧ (F = γ • (1 : Matrix (Fin r) (Fin r) ℂ) ↔ traceFree r F = 0 ∧ F.trace = (r : ℂ) * γ)) ∧ (∀ (r : ℕ) (hr : 1 ≤ r) (F : Matrix (Fin r) (Fin r) ℂ), ((traceFree r F).conjTranspose * traceFree r F).trace = (F.conjTranspose * F).trace - ((‖F.trace‖ ^ 2 / (r : ℝ) : ℝ) : ℂ) ∧ ‖F.trace‖ ^ 2 / (r : ℝ) ≤ (F.conjTranspose * F).trace.re ∧ ((F.conjTranspose * F).trace.re = ‖F.trace‖ ^ 2 / (r : ℝ) ↔ traceFree r F = 0)) ∧ (∀ (n : ℕ) (hn : 1 ≤ n), (Nat.factorial (n - 1) : ℚ) / (Nat.factorial n : ℚ) = 1 / (n : ℚ)) := by sorry

end OMA.S_mo_268627
