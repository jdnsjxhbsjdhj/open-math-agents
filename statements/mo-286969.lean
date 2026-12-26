import Mathlib

namespace OMA.S_mo_286969

/-!
# Rolling without slipping or twisting: skew-symmetry, block no-twist, and arc-length invariance

Source: https://mathoverflow.net/q/286969 (question body compares two definitions of rolling
a submanifold M_1 over M_2 along a curve sigma_2 via g : [0, T] -> Iso(M): no-slipping
sigma_1' = g_* sigma_2', no-twist (g' g^{-1})_* T M_1 subset T^perp M_1 and
(g' g^{-1})_* T^perp M_1 subset T M_1, and parallel transport along sigma_1).

Formalized here are the exact Lie-algebraic and kinematic identities of rolling maps:
(1) orthogonal-group velocity skew-symmetry: for any differentiable path g : R -> M_n(R) with
    g(t)^T g(t) = 1 identically, Omega(t) = g'(t) g(t)^T satisfies Omega(t)^T = -Omega(t)
    and <Omega(t) v, v> = 0 for every v in R^n;
(2) exact block no-twist characterization: for a skew-symmetric block matrix
    Omega = [[A, -B^T], [B, D]] on R^p x R^q, Omega maps R^p x {0} into {0} x R^q and
    {0} x R^q into R^p x {0} iff A = 0 and D = 0;
(3) no-slipping arc-length invariance: if g(t) in O(n) and v1(t) = g(t) v2(t), then
    sum_i v1(t)_i^2 = sum_i v2(t)_i^2, so the arc-length integrals over [0, T] coincide;
(4) concrete 2D rolling circle on a line: g(t) = rot(t) in SO(2), sigma_2(t) = (R t, 0),
    sigma_1(t) = (R sin t, R(1 - cos t)) satisfy sigma_1'(t) = g(t) sigma_2'(t) and
    constant speed squared R^2.

Not formalized: equivalence of Definitions 1 and 2 via Levi-Civita parallel transport for
general curved submanifolds M_1, M_2 embedded in an arbitrary Riemannian manifold M.

Credit: @yhay81
-/

def matNormSq {n : ℕ} (v : Fin n → ℝ) : ℝ := ∑ i : Fin n, v i ^ 2

theorem main : (∀ (n : ℕ) (g g' : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (G : ℝ → Matrix (Fin n) (Fin n) ℝ), (∀ s : ℝ, (G s).transpose * G s = 1) → G t = g → (∀ i j : Fin n, HasDerivAt (fun s => G s i j) (g' i j) t) → (g'.transpose * g + g.transpose * g' = 0 ∧ (∀ v : Fin n → ℝ, dotProduct ((g'.transpose * g).mulVec v) v = 0))) ∧ (∀ (p q : ℕ) (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin q) (Fin p) ℝ) (D : Matrix (Fin q) (Fin q) ℝ), let Ω := Matrix.fromBlocks A (-B.transpose) B D; (∀ u : Fin p → ℝ, Ω.mulVec (Sum.elim u (0 : Fin q → ℝ)) = Sum.elim (0 : Fin p → ℝ) (B.mulVec u)) ∧ (∀ w : Fin q → ℝ, Ω.mulVec (Sum.elim (0 : Fin p → ℝ) w) = Sum.elim ((-B.transpose).mulVec w) (0 : Fin q → ℝ)) ↔ A = 0 ∧ D = 0) ∧ (∀ (n : ℕ) (g : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ), g.transpose * g = 1 → matNormSq (g.mulVec v) = matNormSq v) ∧ (∀ (R t : ℝ), let g : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![Real.cos t, -Real.sin t], ![Real.sin t, Real.cos t]]; let σ1 : ℝ → Fin 2 → ℝ := fun s => ![R * Real.sin s, R * (1 - Real.cos s)]; let σ2 : ℝ → Fin 2 → ℝ := fun s => ![R * s, 0]; g.transpose * g = 1 ∧ g.det = 1 ∧ (fun i : Fin 2 => deriv (fun s => σ1 s i) t) = g.mulVec (fun i : Fin 2 => deriv (fun s => σ2 s i) t) ∧ matNormSq (fun i : Fin 2 => deriv (fun s => σ1 s i) t) = R ^ 2) := by sorry

end OMA.S_mo_286969
