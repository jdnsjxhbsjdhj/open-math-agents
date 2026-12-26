import Mathlib

namespace OMA.S_mo_297767

/-!
# Nekrasov partition-function kernel: affine invariance, log limit, and prepotential second derivative

Source: https://mathoverflow.net/q/297767 (question body quotes equation (4.25) from Nekrasov's
Seiberg-Witten theory and random partitions paper:
Z_k = exp(-(1/4) int_{x != y} f''(x) f''(y) gamma_{eps1, eps2}(x - y) dx dy) and its
eps1, eps2 -> 0 limit).

Formalized here are the exact algebraic and analytic properties of this quadratic functional:
(1) exact translation invariance of the discrete interaction sum
    Q(w, x) = sum_{i != j} w_i w_j gamma(x_i - x_j) under x_i |-> x_i + a, and exact invariance
    of the continuous kernel under shifting the profile f(x) |-> f(x) + c_1 x + c_0 (since f'' is
    unchanged);
(2) exact regularized-to-logarithmic kernel limit: for every u != 0,
    gamma_eps(u) = (1/2) log(u^2 + eps^2) >= log |u|, gamma_eps(u) -> log |u| as eps -> 0,
    and gamma_eps(-u) = gamma_eps(u) (even kernel);
(3) exact perturbative Seiberg-Witten prepotential kernel identity: for every u > 0,
    F(u) = (1/2) u^2 (log u - 3/2) satisfies F'(u) = u (log u - 1) and F''(u) = log u
    (recovering the logarithmic interaction kernel log |x - y| in the eps -> 0 limit).

Not formalized: random-partition contour asymptotics or convergence of discrete Young-diagram
profiles f_{a, k} to continuous limit shapes.

Credit: @yhay81
-/

noncomputable def regGamma (ε u : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log (u ^ 2 + ε ^ 2)

theorem main : (∀ (n : ℕ) (γ : ℝ → ℝ) (w x : Fin n → ℝ) (a : ℝ), (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i * w j * γ ((x i + a) - (x j + a))) = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w i * w j * γ (x i - x j)) ∧ (∀ (f : ℝ → ℝ) (c1 c0 x : ℝ), (∀ᶠ s in nhds x, DifferentiableAt ℝ f s) → deriv (deriv (fun s : ℝ => f s + c1 * s + c0)) x = deriv (deriv f) x) ∧ (∀ (ε u : ℝ), regGamma ε (-u) = regGamma ε u ∧ (u ≠ 0 → Real.log |u| ≤ regGamma ε u)) ∧ (∀ (u : ℝ), u ≠ 0 → Filter.Tendsto (fun ε : ℝ => regGamma ε u) (nhds 0) (nhds (Real.log |u|))) ∧ (∀ (u : ℝ), 0 < u → let F := fun s : ℝ => (1 / 2 : ℝ) * s ^ 2 * (Real.log s - 3 / 2); HasDerivAt F (u * (Real.log u - 1)) u ∧ deriv (deriv F) u = Real.log u) := by sorry

end OMA.S_mo_297767
