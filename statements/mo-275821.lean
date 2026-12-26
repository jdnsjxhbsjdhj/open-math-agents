import Mathlib

namespace OMA.S_mo_275821

/-!
# Poisson transmission problem: weak coercivity, uniqueness, and exact 1D interface jump

Source: https://mathoverflow.net/q/275821 (question body formulates the two-phase Poisson
transmission problem -mu_i Delta u_i = f_i on Omega_i with u_1 = 0 on Gamma_1, u_2 = 0 on Gamma_2,
u_1 = u_2 on Gamma, and mu_1 u_1 . n_1 = -mu_2 u_2 . n_2 on Gamma, notes Lax-Milgram uniqueness
in H^1_0(Omega), and asks about regularity across the interface).

Formalized here are the exact coercivity, uniqueness, explicit 1D solution, weak formulation, and
interface-gradient-jump identities:
(1) exact Lax-Milgram ellipticity / coercivity and continuity bounds for the transmission bilinear
    form a(u, v) = mu_1 E_1(u, v) + mu_2 E_2(u, v) with mu_1, mu_2 > 0:
    min(mu_1, mu_2) (E_1 + E_2) <= a(u, u) <= max(mu_1, mu_2) (E_1 + E_2), and uniqueness of the
    weak solution (if a(u_1, v) = a(u_2, v) for all v and E_i(u, u) = 0 implies u = 0, then
    u_1 = u_2);
(2) exact 1D Poisson transmission solution on [0, 1] split at interface c in (0, 1) with
    mu_1, mu_2 > 0 and unit forcing f_1 = f_2 = 1:
    u_1(x) = (-x^2 / 2 + A x) / mu_1 on [0, c],
    u_2(x) = (-(x - 1)^2 / 2 + (A - 1) (x - 1)) / mu_2 on [c, 1],
    where A = (mu_2 * c^2 / 2 - mu_1 * (1 - c)^2 / 2 + mu_1 * (1 - c)) / (mu_2 * c + mu_1 * (1 - c))
    satisfies both ODEs -mu_i u_i'' = 1, both Dirichlet BCs u_1(0) = 0 and u_2(1) = 0, continuity
    u_1(c) = u_2(c), and exact flux balance mu_1 u_1'(c) = mu_2 u_2'(c);
(3) exact weak-formulation identity for every C^1 test function v with v(0) = v(1) = 0:
    mu_1 int_0^c u_1'(x) v'(x) dx + mu_2 int_c^1 u_2'(x) v'(x) dx = int_0^1 v(x) dx;
(4) exact failure of C^1 / global H^2 regularity across Gamma when mu_1 != mu_2 and the flux
    mu_1 u_1'(c) is nonzero: u_1'(c) != u_2'(c).

Not formalized: higher-dimensional H^2 regularity on curved interfaces in R^2 and R^3 or
corner singularities near Gamma cap d Omega.

Credit: @yhay81
-/

universe u

noncomputable def transA (μ₁ μ₂ c : ℝ) : ℝ :=
  (μ₂ * c ^ 2 / 2 - μ₁ * (1 - c) ^ 2 / 2 + μ₁ * (1 - c)) / (μ₂ * c + μ₁ * (1 - c))

noncomputable def sol1 (μ₁ μ₂ c x : ℝ) : ℝ :=
  (-x ^ 2 / 2 + transA μ₁ μ₂ c * x) / μ₁

noncomputable def sol2 (μ₁ μ₂ c x : ℝ) : ℝ :=
  (-(x - 1) ^ 2 / 2 + (transA μ₁ μ₂ c - 1) * (x - 1)) / μ₂

theorem main : (∀ (μ₁ μ₂ E₁ E₂ : ℝ), 0 < μ₁ → 0 < μ₂ → 0 ≤ E₁ → 0 ≤ E₂ → min μ₁ μ₂ * (E₁ + E₂) ≤ μ₁ * E₁ + μ₂ * E₂ ∧ μ₁ * E₁ + μ₂ * E₂ ≤ max μ₁ μ₂ * (E₁ + E₂)) ∧ (∀ (V : Type u) [AddCommGroup V] (a : V → V → ℝ) (l : V → ℝ), (∀ u v w, a (u - v) w = a u w - a v w) → (∀ w, a w w = 0 → w = 0) → ∀ u₁ u₂, (∀ v, a u₁ v = l v) → (∀ v, a u₂ v = l v) → u₁ = u₂) ∧ (∀ (μ₁ μ₂ c : ℝ), 0 < μ₁ → 0 < μ₂ → 0 < c → c < 1 → sol1 μ₁ μ₂ c 0 = 0 ∧ sol2 μ₁ μ₂ c 1 = 0 ∧ sol1 μ₁ μ₂ c c = sol2 μ₁ μ₂ c c ∧ (∀ x, -μ₁ * deriv (fun s => deriv (sol1 μ₁ μ₂ c) s) x = 1) ∧ (∀ x, -μ₂ * deriv (fun s => deriv (sol2 μ₁ μ₂ c) s) x = 1) ∧ μ₁ * deriv (sol1 μ₁ μ₂ c) c = μ₂ * deriv (sol2 μ₁ μ₂ c) c ∧ (μ₁ ≠ μ₂ → deriv (sol1 μ₁ μ₂ c) c ≠ 0 → deriv (sol1 μ₁ μ₂ c) c ≠ deriv (sol2 μ₁ μ₂ c) c)) ∧ (∀ (μ₁ μ₂ c : ℝ) (v v' : ℝ → ℝ), 0 < μ₁ → 0 < μ₂ → 0 < c → c < 1 → v 0 = 0 → v 1 = 0 → (∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt v (v' x) x) → ContinuousOn v (Set.Icc 0 1) → ContinuousOn v' (Set.Icc 0 1) → μ₁ * (∫ x in (0 : ℝ)..c, deriv (sol1 μ₁ μ₂ c) x * v' x) + μ₂ * (∫ x in c..1, deriv (sol2 μ₁ μ₂ c) x * v' x) = ∫ x in (0 : ℝ)..1, v x) := by sorry

end OMA.S_mo_275821
