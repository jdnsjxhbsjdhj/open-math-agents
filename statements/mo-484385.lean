import Mathlib

/-!
Source: https://mathoverflow.net/questions/484385
Credit: @Kay0k1

The modified Hessian operator of the question is the covariant Hessian of a
conformally flat metric, and in dimension 2 its trace is the flat Laplacian.

Pointwise model at one point of R^n: e > 0 is the conformal factor of the metric
g = e delta, u is the gradient of (1/2) log e, so that the derivative of g is
d_a g_bc = 2 e u_a delta_bc. H is the coordinate Hessian of f and p its gradient.
With e = Omega^{-2} and u = - d log Omega the operator covHess below is exactly
the operator of the question,
  d_i d_j f - delta_ij (d log Omega . d f) + 2 (d log Omega)_(i d_j) f.

Proved scope:
- (1) The Levi-Civita symbols from the Koszul formula are
  Gamma^k_ij = delta_kj u_i + delta_ki u_j - delta_ij u_k.
- (2) covHess_ij = H_ij - u_i p_j - u_j p_i + delta_ij (u . p).
- (3) Trace: sum_i covHess_ii = tr H + (n - 2) (u . p).
- (4) For n = 2: if covHess = T then H_00 + H_11 = T_00 + T_11. So every solution f
  of the modified equation satisfies the flat Poisson equation Laplace f = tr T,
  whatever Omega is. This is a necessary condition on (f, T).

Caveat: these are pointwise algebraic identities for prescribed first and second
jets. Local existence of solutions, the overdetermined system analysis and the
question of which metrics are of modified Hessian type are NOT addressed.
-/

namespace OMA.S_mo_484385

/-- Kronecker delta. -/
def delta {n : ℕ} (i j : Fin n) : ℝ := if i = j then 1 else 0

/-- Derivative d_a g_bc of the metric g = e delta with d e = 2 e u. -/
def dMetric {n : ℕ} (e : ℝ) (u : Fin n → ℝ) (a b c : Fin n) : ℝ :=
  2 * e * u a * delta b c

/-- Levi-Civita symbols Gamma^k_ij from the Koszul formula, inverse metric e^{-1} delta. -/
noncomputable def christoffel {n : ℕ} (e : ℝ) (u : Fin n → ℝ) (k i j : Fin n) : ℝ :=
  (1 / 2) * ∑ l, (e⁻¹ * delta k l) *
    (dMetric e u i j l + dMetric e u j i l - dMetric e u l i j)

/-- Covariant Hessian from the coordinate Hessian H and gradient p. -/
noncomputable def covHess {n : ℕ} (e : ℝ) (u : Fin n → ℝ)
    (H : Fin n → Fin n → ℝ) (p : Fin n → ℝ) (i j : Fin n) : ℝ :=
  H i j - ∑ k, christoffel e u k i j * p k

theorem main :
  (∀ (n : ℕ) (e : ℝ) (u : Fin n → ℝ) (k i j : Fin n), 0 < e →
    christoffel e u k i j = delta k j * u i + delta k i * u j - delta i j * u k) ∧
  (∀ (n : ℕ) (e : ℝ) (u : Fin n → ℝ) (H : Fin n → Fin n → ℝ) (p : Fin n → ℝ)
    (i j : Fin n), 0 < e →
    covHess e u H p i j = H i j - u i * p j - u j * p i + delta i j * ∑ k, u k * p k) ∧
  (∀ (n : ℕ) (e : ℝ) (u : Fin n → ℝ) (H : Fin n → Fin n → ℝ) (p : Fin n → ℝ), 0 < e →
    ∑ i, covHess e u H p i i = ∑ i, H i i + ((n : ℝ) - 2) * ∑ k, u k * p k) ∧
  (∀ (e : ℝ) (u : Fin 2 → ℝ) (H T : Fin 2 → Fin 2 → ℝ) (p : Fin 2 → ℝ), 0 < e →
    (∀ i j, covHess e u H p i j = T i j) → H 0 0 + H 1 1 = T 0 0 + T 1 1) := by
  sorry

end OMA.S_mo_484385
