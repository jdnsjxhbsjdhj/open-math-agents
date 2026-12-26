import Mathlib

namespace OMA.S_mo_222297

/-!
# Polyakov action density: 2D Weyl invariance, Dirichlet reduction, and Nambu-Goto bound

Source: https://mathoverflow.net/q/222297 (question body writes the intrinsic Polyakov action
S_P[X, h] = int_Sigma dvol_Sigma X^* g((dX tensor dX)(gamma_h)) = int_Sigma d^2 sigma sqrt(h)
h^{ab} partial_a X^mu partial_b X^nu g_{mu nu} for a smooth map X : Sigma -> M between
(pseudo-)Riemannian manifolds).

Formalized here are the exact pointwise algebraic properties of the Polyakov action density:
(1) exact 2D Weyl (conformal) invariance: for every invertible 2x2 real matrix h and every
    scaling factor lam > 0, sqrt(|det(lam h)|) (lam h)^{-1} = sqrt(|det h|) h^{-1}, and
    hence the 2D Polyakov density is strictly invariant under h |-> lam h (contrasted with
    the d = 3 scaling failure lam^{3/2 - 1} = sqrt(lam) != 1 for lam = 4);
(2) exact reduction to the Euclidean Dirichlet energy: for any conformal 2D metric h = c I_2
    (c > 0) and any two tangent-image vectors u, v in R^n, the Polyakov density equals
    sum_k u_k^2 + sum_k v_k^2, is nonnegative, and vanishes iff u = 0 and v = 0;
(3) exact Polyakov-vs-Nambu-Goto area inequality: for any u, v in R^n,
    4 (|u|^2 |v|^2 - <u, v>^2) <= (|u|^2 + |v|^2)^2 (and hence 2 sqrt(area^2) <= density),
    with equality iff u and v are conformal (|u|^2 = |v|^2 and <u, v> = 0);
(4) positive-definiteness for general 2x2 positive-definite symmetric worldsheet metrics h:
    polyakov2D h u v >= 0 and equals 0 iff u = 0 and v = 0.

Not formalized: supersymmetric Green-Schwarz extension and global Hodge-star equivalence on
arbitrary worldsheet manifolds.

Credit: @yhay81
-/

noncomputable def polyakov2D {n : ℕ} (h : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin n → ℝ) : ℝ :=
  Real.sqrt |h.det| * (h⁻¹ 0 0 * (∑ k : Fin n, u k ^ 2) + (h⁻¹ 0 1 + h⁻¹ 1 0) * (∑ k : Fin n, u k * v k) + h⁻¹ 1 1 * (∑ k : Fin n, v k ^ 2))

theorem main : (∀ (n : ℕ) (h : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin n → ℝ) (lam : ℝ), IsUnit h.det → 0 < lam → (Real.sqrt |(lam • h).det| • (lam • h)⁻¹ = Real.sqrt |h.det| • h⁻¹) ∧ polyakov2D (lam • h) u v = polyakov2D h u v) ∧ (∀ (lam : ℝ), 0 < lam → lam ≠ 1 → lam ^ ((3 : ℝ) / 2 - 1) ≠ 1) ∧ (∀ (n : ℕ) (c : ℝ) (u v : Fin n → ℝ), 0 < c → polyakov2D (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) u v = (∑ k : Fin n, u k ^ 2) + ∑ k : Fin n, v k ^ 2 ∧ 0 ≤ polyakov2D (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) u v ∧ (polyakov2D (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) u v = 0 ↔ u = 0 ∧ v = 0)) ∧ (∀ (n : ℕ) (u v : Fin n → ℝ), 0 ≤ (∑ k : Fin n, u k ^ 2) * (∑ k : Fin n, v k ^ 2) - (∑ k : Fin n, u k * v k) ^ 2 ∧ 2 * Real.sqrt ((∑ k : Fin n, u k ^ 2) * (∑ k : Fin n, v k ^ 2) - (∑ k : Fin n, u k * v k) ^ 2) ≤ (∑ k : Fin n, u k ^ 2) + ∑ k : Fin n, v k ^ 2 ∧ (2 * Real.sqrt ((∑ k : Fin n, u k ^ 2) * (∑ k : Fin n, v k ^ 2) - (∑ k : Fin n, u k * v k) ^ 2) = (∑ k : Fin n, u k ^ 2) + ∑ k : Fin n, v k ^ 2 ↔ (∑ k : Fin n, u k ^ 2) = ∑ k : Fin n, v k ^ 2 ∧ ∑ k : Fin n, u k * v k = 0)) ∧ (∀ (n : ℕ) (h : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin n → ℝ), h 0 1 = h 1 0 → 0 < h 0 0 → 0 < h.det → 0 ≤ polyakov2D h u v ∧ (polyakov2D h u v = 0 ↔ u = 0 ∧ v = 0)) := by sorry

end OMA.S_mo_222297
