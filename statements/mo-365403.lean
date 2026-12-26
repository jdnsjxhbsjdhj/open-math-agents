import Mathlib

namespace OMA.S_mo_365403

/-!
# Dominant energy condition cone, Hamiltonian constraint, and Minkowski Cauchy slice intersections

Source: https://mathoverflow.net/q/365403 (question body asks whether two initial data sets
(M, g_1, k_1) and (M, g_2, k_2) can be filled in by a time-oriented Lorentzian spacetime
satisfying the dominant energy condition with every maximal timelike geodesic meeting both
Cauchy surfaces exactly once).

Formalized here are the exact algebraic and Minkowski-geometric foundations of the dominant
energy condition (DEC) and Cauchy initial data:
(1) exact Minkowski-dual characterization of DEC: a pair (mu, S) in R x R^n satisfies
    0 <= mu and |S|^2 <= mu^2 iff for every future-directed timelike vector (v0, v)
    (v0 > 0, |v|^2 < v0^2), we have -mu * v0 + <S, v> <= 0;
(2) convex-cone closure of DEC vectors under addition and nonnegative scalar multiplication;
(3) exact Hamiltonian constraint algebra for a totally umbilical initial data slice k = lam * g
    in dimension n: (tr k)^2 - |k|^2 = n(n - 1) lam^2 >= 0, and in the time-symmetric case
    k = 0, nonnegative energy density mu >= 0 gives nonnegative scalar curvature R_g >= 0;
(4) unique intersection of every maximal future-directed timelike line gamma(t) = p + t u
    (u0 > 0, |u|^2 < u0^2) with two constant-time Cauchy slices {x0 = c1} and {x0 = c2}.

Not formalized: existence of interpolating globally hyperbolic spacetimes satisfying the
dominant energy condition for general initial data sets (M, g_1, k_1), (M, g_2, k_2).

Credit: @yhay81
-/

def isDEC {n : ℕ} (μ : ℝ) (S : Fin n → ℝ) : Prop :=
  0 ≤ μ ∧ (∑ i : Fin n, S i ^ 2) ≤ μ ^ 2

theorem main : (∀ (n : ℕ) (μ : ℝ) (S : Fin n → ℝ), isDEC μ S ↔ ∀ (v0 : ℝ) (v : Fin n → ℝ), 0 < v0 → (∑ i : Fin n, v i ^ 2) < v0 ^ 2 → -μ * v0 + ∑ i : Fin n, S i * v i ≤ 0) ∧ (∀ (n : ℕ) (μ1 μ2 c : ℝ) (S1 S2 : Fin n → ℝ), 0 ≤ c → isDEC μ1 S1 → isDEC μ2 S2 → isDEC (μ1 + μ2) (fun i => S1 i + S2 i) ∧ isDEC (c * μ1) (fun i => c * S1 i)) ∧ (∀ (n : ℕ) (lam : ℝ), ((n : ℝ) * lam) ^ 2 - (∑ _i : Fin n, lam ^ 2) = (n : ℝ) * ((n : ℝ) - 1) * lam ^ 2 ∧ 0 ≤ (n : ℝ) * ((n : ℝ) - 1) * lam ^ 2) ∧ (∀ (R μ : ℝ), 16 * Real.pi * μ = R → (0 ≤ μ ↔ 0 ≤ R)) ∧ (∀ (n : ℕ) (p0 c1 c2 u0 : ℝ) (u : Fin n → ℝ), 0 < u0 → (∑ i : Fin n, u i ^ 2) < u0 ^ 2 → (∃! t1 : ℝ, p0 + t1 * u0 = c1) ∧ (∃! t2 : ℝ, p0 + t2 * u0 = c2)) := by sorry

end OMA.S_mo_365403
