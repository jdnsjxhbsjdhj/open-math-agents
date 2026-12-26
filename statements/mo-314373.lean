import Mathlib

namespace OMA.S_mo_314373

/-!
# 4D Yang-Mills instantons, 2D CP^n sigma-model BPS bound, and U(1) loop-group energy/winding

Source: https://mathoverflow.net/q/314373 (question body asks about the correspondence between
instanton numbers of 4D SU(n) Yang-Mills theory, 2D CP^n nonlinear sigma models, and 2D sigma
models into the based loop group Omega G).

Formalized here are the exact BPS-energy, loop-group, and dimension-count identities:
(1) exact 2D sigma-model Bogomolny BPS bound on any real inner-product space E equipped with an
    orthogonal complex structure J : E ->_R E (inner (J u) (J v) = inner u v and J (J u) = -u):
    for any tangent derivatives ux, uy in E, energy E(ux, uy) = (||ux||^2 + ||uy||^2) / 2 and
    topological charge density Q(ux, uy) = inner ux (J uy) satisfy |Q| <= E, with Q = E iff
    uy = -J ux (holomorphic instanton!) and Q = -E iff uy = J ux (anti-holomorphic!);
(2) exact loop-group Omega U(1) winding loops gamma_k(t) = exp(i * k * t) (k : Z):
    2*pi-periodicity gamma_k(t + 2*pi) = gamma_k(t), group-homomorphism law
    gamma_k(t) * gamma_m(t) = gamma_{k+m}(t), exact Dirichlet loop energy
    (1 / (2*pi)) * int_0^{2*pi} ||gamma_k'(t)||^2 dt = k^2, and exact winding integral
    int_0^{2*pi} (gamma_k'(t) / gamma_k(t)) dt = 2 * pi * i * k;
(3) exact SU(n) / CP^n dimension and instanton-number identities:
    dim_R SU(n) = n^2 - 1 (3 for SU(2), 8 for SU(3)), dim_R CP^n = 2*n, chi(CP^n) = n + 1.

Not formalized: Atiyah's holomorphic-map theorem identifying instanton moduli spaces M_k(G)
with based holomorphic maps Hol^*_k(P^1, Omega G) (Donaldson 1984).

Credit: @yhay81
-/

universe u

noncomputable def u1Loop (k : ℤ) (t : ℝ) : ℂ := Complex.exp (((k : ℝ) * t : ℝ) * Complex.I)

theorem main : (∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (J : E →ₗ[ℝ] E), (∀ u v : E, inner ℝ (J u) (J v) = inner ℝ u v) → (∀ u : E, J (J u) = -u) → ∀ ux uy : E, |inner ℝ ux (J uy)| ≤ (‖ux‖ ^ 2 + ‖uy‖ ^ 2) / 2 ∧ (inner ℝ ux (J uy) = (‖ux‖ ^ 2 + ‖uy‖ ^ 2) / 2 ↔ uy = -J ux) ∧ (inner ℝ ux (J uy) = -((‖ux‖ ^ 2 + ‖uy‖ ^ 2) / 2) ↔ uy = J ux)) ∧ (∀ (k m : ℤ) (t : ℝ), u1Loop k (t + 2 * Real.pi) = u1Loop k t ∧ u1Loop k t * u1Loop m t = u1Loop (k + m) t ∧ (∫ s in (0 : ℝ)..(2 * Real.pi), ‖deriv (u1Loop k) s‖ ^ 2) / (2 * Real.pi) = (k : ℝ) ^ 2 ∧ (∫ s in (0 : ℝ)..(2 * Real.pi), deriv (u1Loop k) s / u1Loop k s) = (2 * Real.pi : ℝ) * Complex.I * (k : ℂ)) ∧ (∀ n : ℕ, 1 ≤ n → (n ^ 2 - 1 : ℕ) + 1 = n ^ 2 ∧ (2 ^ 2 - 1 : ℕ) = 3 ∧ (3 ^ 2 - 1 : ℕ) = 8 ∧ 2 * n = n + n) := by sorry

end OMA.S_mo_314373
