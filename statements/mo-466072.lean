import Mathlib

namespace OMA.S_mo_466072

/-!
# ADM Einstein formalism: constraints, volume evolution, and Kasner vacuum solution

Source: https://mathoverflow.net/q/466072 (question body writes the ADM evolution equations
d_t h = -2 N k + L_X h, d_t k = N[Ric(h) + tr_h(k) k - 2(k x k)] - Hess_h(N) + L_X k and
constraints ||k||_h^2 - tr_h(k)^2 - Scal(h) = 0, nabla tr(k) - div(k) = 0).

Formalized here are the exact algebraic and dynamical identities of the ADM system:
(1) exact Hamiltonian constraint for a totally umbilical slice k = lam * h in dimension n:
    ||k||_h^2 - (tr_h k)^2 = -n(n - 1) lam^2 <= 0, so the ADM constraint forces
    Scal(h) = -n(n - 1) lam^2 (matching hyperbolic/constant-mean-curvature slices in GR);
(2) exact momentum constraint reduction for a pure-trace tensor k_{ij} = lam h_{ij}:
    d_i(tr k) - sum_j (d_j lam) delta^j_i = (n - 1) d_i lam, so nabla tr(k) = div(k) iff
    nabla lam = 0 (Schur/CMC rigidity for n >= 2);
(3) exact ADM volume-element evolution (shift X = 0): for any positive diagonal metric
    h(t) = diag(h_i(t)) solving h_i'(t) = -2 N k_i with tr_h(k) = sum_i k_i / h_i,
    d/dt log(sqrt(prod_i h_i(t))) = -N * tr_h(k) (mean curvature drives volume contraction);
(4) exact Kasner vacuum ADM solution (N = 1, X = 0, Ric(h) = 0): for h_i(t) = t^{2 p_i} (t > 0)
    and k_i(t) = -(1/2) h_i'(t), the exact Hamiltonian constraint ||k||_h^2 - (tr_h k)^2 = 0
    holds whenever sum p_i = 1 and sum p_i^2 = 1, with explicit witness (p_1, p_2, p_3) = (-1/3, 2/3, 2/3).

Not formalized: linearized Einstein equations around general curved spacetimes or local
well-posedness of the Cauchy problem.

Credit: @yhay81
-/

theorem main : (∀ (n : ℕ) (lam : ℝ), (∑ _i : Fin n, lam ^ 2) - ((∑ _i : Fin n, lam) ^ 2) = -((n : ℝ) * ((n : ℝ) - 1) * lam ^ 2) ∧ -((n : ℝ) * ((n : ℝ) - 1) * lam ^ 2) ≤ 0) ∧ (∀ (n : ℕ) (g : Fin n → ℝ) (i : Fin n), 2 ≤ n → ((n : ℝ) * g i - g i = 0 ↔ g i = 0)) ∧ (∀ (n : ℕ) (h h' k : Fin n → ℝ) (N : ℝ) (t : ℝ) (H : Fin n → ℝ → ℝ), (∀ i : Fin n, 0 < h i) → (∀ i : Fin n, H i t = h i) → (∀ i : Fin n, HasDerivAt (H i) (h' i) t) → (∀ i : Fin n, h' i = -2 * N * k i) → HasDerivAt (fun s : ℝ => Real.log (Real.sqrt (∏ i : Fin n, H i s))) (-N * ∑ i : Fin n, k i / h i) t) ∧ (∀ (p : Fin 3 → ℝ) (t : ℝ), 0 < t → (∑ i : Fin 3, p i) = 1 → (∑ i : Fin 3, p i ^ 2) = 1 → let h := fun i : Fin 3 => t ^ (2 * p i); let k := fun i : Fin 3 => -(1 / 2 : ℝ) * (2 * p i * t ^ (2 * p i - 1)); (∑ i : Fin 3, (k i / h i) ^ 2) - (∑ i : Fin 3, k i / h i) ^ 2 = 0) ∧ (let p : Fin 3 → ℝ := ![-1 / 3, 2 / 3, 2 / 3]; (∑ i : Fin 3, p i) = 1 ∧ (∑ i : Fin 3, p i ^ 2) = 1) := by sorry

end OMA.S_mo_466072
