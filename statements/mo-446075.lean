import Mathlib

namespace OMA.S_mo_446075

/-!
# Haar-measure averaging on compact groups, Fourier orthogonality, and non-compact obstruction

Source: https://mathoverflow.net/q/446075 (question body forms the formal average
Gamma = int_G d mu(g) g over a Lie group using left-Haar measure to get G Gamma = Gamma;
comment [C0] corrects this: one cannot integrate the identity function into G, but one can
average functions/representations over a compact group using normalized Haar measure).

Formalized here are the exact algebraic and analytic averaging theorems (substantiating
comment [C0]):
(1) finite-group Haar averaging operator P(v) = |G|^{-1} sum_{g in G} rho(g)(v) for any
    linear representation rho : G ->* (V ->ₗ[R] V): left-invariant (rho(h)(P v) = P v),
    idempotent (P(P v) = P v), and exact projection onto the fixed subspace {v | forall g, rho(g) v = v};
(2) circle S^1 = R / 2 pi Z Haar averaging (2 pi)^{-1} int_0^{2 pi} f(theta) d theta:
    fixes constants and annihilates every nontrivial Fourier mode exp(i n theta) (n in Z, n != 0);
(3) left-translation invariance of the Haar average for any continuous 2 pi-periodic function
    f : R -> R: int_0^{2 pi} f(theta + alpha) d theta = int_0^{2 pi} f(theta) d theta;
(4) non-compact obstruction (substantiating comment [C0]'s compactness caveat): the constant
    function 1 on R is not integrable with respect to Lebesgue measure, so no normalized Haar
    average exists on R.

Not formalized: Haar measures on source fibers of general non-compact Weinstein Lie groupoids.

Credit: @yhay81
-/

theorem main : (∀ (G V : Type) [Group G] [Fintype G] [AddCommGroup V] [Module ℝ V] (ρ : G →* (V →ₗ[ℝ] V)), let P : V → V := fun v => ((Fintype.card G : ℝ)⁻¹) • ∑ g : G, ρ g v; (∀ (h : G) (v : V), ρ h (P v) = P v) ∧ (∀ v : V, P (P v) = P v) ∧ (∀ v : V, P v = v ↔ ∀ g : G, ρ g v = v)) ∧ (∀ c : ℝ, (2 * Real.pi)⁻¹ * (∫ _ in (0 : ℝ)..(2 * Real.pi), c) = c) ∧ (∀ n : ℤ, n ≠ 0 → (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))) = 0) ∧ (∀ (f : ℝ → ℝ) (α : ℝ), Continuous f → Function.Periodic f (2 * Real.pi) → (∫ θ in (0 : ℝ)..(2 * Real.pi), f (θ + α)) = ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) ∧ ¬ MeasureTheory.Integrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume := by sorry

end OMA.S_mo_446075
