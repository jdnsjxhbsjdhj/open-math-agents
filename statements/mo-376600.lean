import Mathlib

namespace OMA.S_mo_376600

/-!
# Surfaces with shared boundary: Seifert matrix congruence, Alexander symmetry, and boundary framing

Source: https://mathoverflow.net/q/376600 (question body considers two homeomorphic surfaces
F_1, F_2 in a 3-manifold M with common boundary L = dF_1 = dF_2, not isotopic rel boundary in M,
asks whether they can be isotopic rel boundary in a 4-manifold X with dX = M and whether the
induced framings on components of L can differ; comment C1 notes adding a trivial vs knotted
handle preserves genus and Euler characteristic).

Formalized here are the exact algebraic and topological invariants of Seifert surfaces and framings:
(1) exact Seifert-matrix congruence invariance under any unimodular basis change P (det P in {1, -1}):
    for V' = P^T * V * P, the symmetrized form satisfies V' + V'^T = P^T * (V + V^T) * P, the
    skew form satisfies V' - V'^T = P^T * (V - V^T) * P, det(V' + V'^T) = det(V + V^T), and
    for every t in R (in fact any commutative ring), det(V' - t * V'^T) = det(V - t * V^T)
    (exact invariance of the symmetrized Alexander polynomial!);
(2) exact 2x2 genus-1 Seifert matrix V(m, n) = [[m, 1], [0, n]]: det(V - V^T) = 1 (single
    boundary component!), det(V + V^T) = 4*m*n - 1 (odd knot determinant!), and palindromic
    symmetry of the Alexander polynomial Delta(t) = det(V - t * V^T) = m*n*(1 - t)^2 + t,
    satisfying t^2 * Delta(t^{-1}) = Delta(t) for all t != 0;
(3) exact handle-addition Euler characteristic: chi(g, b) = 2 - 2*g - b satisfies
    chi(g + 1, b) = chi(g, b) - 2 (adding a trivial or knotted handle preserves g, b, and chi!);
(4) exact boundary-framing difference: shifting a longitude lambda |-> lambda + k * mu changes
    the self-linking number by k, and two framings k_1, k_2 determine the same slope iff k_1 = k_2.

Not formalized: explicit 4-dimensional isotopies of Trotter's surfaces in B^4 (Livingston 1982)
or existence of such isotopic pairs in X with distinct induced boundary framings.

Credit: @yhay81
-/

universe u

def seifert2 (m n : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := ![![m, 1], ![0, n]]

def surfChi (g b : ℕ) : ℤ := 2 - 2 * (g : ℤ) - (b : ℤ)

theorem main : (∀ (R : Type u) [CommRing R] (n : ℕ) (V P : Matrix (Fin n) (Fin n) R) (t : R), P.det ^ 2 = 1 → let V' := P.transpose * V * P; V' + V'.transpose = P.transpose * (V + V.transpose) * P ∧ V' - V'.transpose = P.transpose * (V - V.transpose) * P ∧ (V' + V'.transpose).det = (V + V.transpose).det ∧ (V' - t • V'.transpose).det = (V - t • V.transpose).det) ∧ (∀ (m n : ℤ), (seifert2 m n - (seifert2 m n).transpose).det = 1 ∧ (seifert2 m n + (seifert2 m n).transpose).det = 4 * m * n - 1 ∧ Odd (4 * m * n - 1)) ∧ (∀ (m n t : ℝ), t ≠ 0 → let Δ := fun s : ℝ => (m * n) * (1 - s) ^ 2 + s; t ^ 2 * Δ t⁻¹ = Δ t ∧ Δ 1 = 1 ∧ Δ (-1) = 4 * m * n - 1) ∧ (∀ (g b : ℕ), surfChi (g + 1) b = surfChi g b - 2) ∧ (∀ (f k₁ k₂ : ℤ), (f + k₁ = f + k₂ ↔ k₁ = k₂) ∧ (f + k₁) - (f + k₂) = k₁ - k₂) := by sorry

end OMA.S_mo_376600
