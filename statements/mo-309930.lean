import Mathlib

namespace OMA.S_mo_309930

/-!
# Eells-Elworthy-Malliavin stochastic development: orthonormal frame lift and right O(n)-equivariance

Source: https://mathoverflow.net/q/309930 (question body defines the Eells-Elworthy-Malliavin
horizontal rolling ODE d B_t = e(B_t) o d X_t on the orthonormal frame bundle OM of a Riemannian
manifold M, projecting down to the stochastic development on M).

Formalized here are the exact orthonormal-frame kinematics and gauge-equivariance identities:
(1) exact development/anti-development inversion and isometry: for any orthogonal frame matrix
    B in O(n) (B^T B = 1, hence B B^T = 1), v = B u iff u = B^T v, and sum_i v_i^2 = sum_i u_i^2;
(2) exact Lie-algebra horizontality of frame paths: if B : R -> O(n) is differentiable at t,
    then Omega = B(t)^T B'(t) is skew-symmetric (Omega^T = -Omega) and traceless (tr Omega = 0);
(3) exact right O(n)-equivariance (independence of initial frame choice): for any constant
    R in O(n), replacing (B, u) by (B R, R^T u) leaves the developed velocity (B R)(R^T u) = B u
    strictly invariant;
(4) concrete equatorial geodesic frame on S^2: gamma(t) = (cos t, sin t, 0) with frame
    B(t) = [(-sin t, 0, cos t), (cos t, 0, sin t), (0, 1, 0)] lies in SO(3), satisfies
    gamma'(t) = B(t) e_1, and has parallel normal column e_2' = 0.

Not formalized: Stratonovich SDE existence on frame bundles of curved manifolds or projection
to Brownian motion / semimartingales on product/quotient manifolds.

Credit: @yhay81
-/

theorem main : (∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ), B.transpose * B = 1 → (v = B.mulVec u ↔ u = B.transpose.mulVec v) ∧ dotProduct (B.mulVec u) (B.mulVec u) = dotProduct u u) ∧ (∀ (n : ℕ) (B : ℝ → Matrix (Fin n) (Fin n) ℝ) (B' : Matrix (Fin n) (Fin n) ℝ) (t : ℝ), (∀ s : ℝ, (B s).transpose * B s = 1) → (∀ i j : Fin n, HasDerivAt (fun s => B s i j) (B' i j) t) → let Ω := (B t).transpose * B'; Ω.transpose = -Ω ∧ Ω.trace = 0) ∧ (∀ (n : ℕ) (B R : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ), R * R.transpose = 1 → (B * R).mulVec (R.transpose.mulVec u) = B.mulVec u) ∧ (∀ (t : ℝ), let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![-Real.sin t, 0, Real.cos t], ![Real.cos t, 0, Real.sin t], ![0, 1, 0]]; let γ : ℝ → Fin 3 → ℝ := fun s => ![Real.cos s, Real.sin s, 0]; B.transpose * B = 1 ∧ B.det = 1 ∧ (fun i : Fin 3 => deriv (fun s => γ s i) t) = B.mulVec ![1, 0, 0] ∧ (fun i : Fin 3 => deriv (deriv (fun s => γ s i)) t) = -γ t ∧ dotProduct (fun i : Fin 3 => deriv (fun s => γ s i) t) (fun i : Fin 3 => deriv (fun s => γ s i) t) = 1) := by sorry

end OMA.S_mo_309930
