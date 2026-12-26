import Mathlib

namespace OMA.S_mo_507293

/-!
# Local Lipschitz contractibility and geodesic nonbranching in Euclidean/inner-product spaces

Source: https://mathoverflow.net/q/507293 (question body considers a noncollapsed RCD(K, N) space
and a regular point x in X^{reg}, asking for a neighborhood basis U ni x admitting Lipschitz
homotopies Phi : [0, 1] x U -> U from id_U to the constant map x, and discusses geodesic
nonbranching).

Formalized here are the exact Euclidean / inner-product model theorems (matching the smooth model
of X^{reg}):
(1) exact Lipschitz straight-line contraction on every closed ball B(x_0, r) in any real normed
    space E (r >= 0): Phi(t, y) = (1 - t) • y + t • x_0 preserves B(x_0, r), connects
    Phi(0, y) = y to Phi(1, y) = x_0, and satisfies the exact Lipschitz bound
    ||Phi(t_1, y_1) - Phi(t_2, y_2)|| <= r * |t_1 - t_2| + ||y_1 - y_2|| (hence globally
    Lipschitz with constant max(1, r) on [0, 1] x B(x_0, r)!);
(2) exact unique geodesic nonbranching in any real inner product space E (Cauchy-Schwarz equality
    criterion!): if gamma_1, gamma_2 : [0, 1] -> E satisfy ||gamma_i(s) - gamma_i(t)|| = |s - t| * d
    for all s, t in [0, 1] and agree on two distinct points 0 and eps (0 < eps <= 1), then
    gamma_1(t) = gamma_2(t) for ALL t in [0, 1] (no geodesic branching!).

Not formalized: Kapovich's Holder manifold theorem on noncollapsed RCD(K, N) spaces or
Lipschitz-homotopy approximation in non-smooth metric measure spaces.

Credit: @yhay81
-/

universe u

def straightHomotopy {E : Type u} [AddCommGroup E] [Module ℝ E] (x₀ : E) (t : ℝ) (y : E) : E :=
  (1 - t) • y + t • x₀

theorem main : (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (x₀ : E) (r : ℝ), 0 ≤ r → (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Metric.closedBall x₀ r, straightHomotopy x₀ t y ∈ Metric.closedBall x₀ r) ∧ (∀ y, straightHomotopy x₀ 0 y = y) ∧ (∀ y, straightHomotopy x₀ 1 y = x₀) ∧ (∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1, ∀ y₁ ∈ Metric.closedBall x₀ r, ∀ y₂ ∈ Metric.closedBall x₀ r, ‖straightHomotopy x₀ t₁ y₁ - straightHomotopy x₀ t₂ y₂‖ ≤ r * |t₁ - t₂| + ‖y₁ - y₂‖)) ∧ (∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℝ) (γ₁ γ₂ : ℝ → E) (ε : ℝ), 0 ≤ d → 0 < ε → ε ≤ 1 → (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ₁ s - γ₁ t‖ = |s - t| * d ∧ ‖γ₂ s - γ₂ t‖ = |s - t| * d) → γ₁ 0 = γ₂ 0 → γ₁ ε = γ₂ ε → ∀ t ∈ Set.Icc (0 : ℝ) 1, γ₁ t = γ₂ t) := by sorry

end OMA.S_mo_507293
