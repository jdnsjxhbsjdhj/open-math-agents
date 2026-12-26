import Mathlib

namespace OMA.S_mo_442283

/-!
# Polyhedral Alexandrov manifolds: codimension-2 cone angle, discrete Gauss-Bonnet, and tetrahedra

Source: https://mathoverflow.net/q/442283 (question body considers a Euclidean polyhedral manifold
P and asks why cone angle <= 2 pi at every codimension-2 hyper-edge characterizes non-negative
curvature in the Alexandrov sense).

Formalized here are the exact angle-defect, discrete Gauss-Bonnet, and Euclidean 3-simplex
dihedral-angle bounds:
(1) exact nonnegative angle defect equivalence: for m simplices meeting at a codimension-2 hinge
    with dihedral angles theta_1, ..., theta_m, cone angle sum theta_i <= 2 pi iff the angle
    defect delta = 2 pi - sum theta_i >= 0;
(2) exact spherical-triangle excess / Alexandrov curvature >= 0 comparison: for a spherical
    triangle of area A > 0 and angles alpha, beta, gamma satisfying Girard's formula
    alpha + beta + gamma - pi = A, we have alpha + beta + gamma > pi (strictly exceeding the
    Euclidean sum pi);
(3) exact discrete Gauss-Bonnet theorem on a closed triangulated 2-manifold (V vertices, E edges,
    F triangles with 3 * F = 2 * E and each triangle's angle sum equal to pi):
    sum_v (2 pi - cone(v)) = 2 pi * (V - E + F) = 2 pi * chi(M); hence if every vertex has
    cone angle <= 2 pi, then chi(M) >= 0 (and if some vertex has cone angle < 2 pi, chi(M) > 0!);
(4) exact regular Euclidean 3-simplex (tetrahedron) hinge packing bound: since the dihedral angle
    theta_tet = arccos(1 / 3) satisfies pi / 3 < theta_tet < 2 pi / 5 (because
    cos(2 pi / 5) = (sqrt 5 - 1) / 4 < 1 / 3 < 1 / 2 = cos(pi / 3)), at most 5 regular tetrahedra
    can pack around an edge with cone angle <= 2 pi (5 * theta_tet < 2 pi < 6 * theta_tet!).

Not formalized: induction on link dimension proving global Alexandrov Toponogov comparison on
general n-dimensional Euclidean polyhedral manifolds.

Credit: @yhay81
-/

theorem main : (∀ (m : ℕ) (θ : Fin m → ℝ), (∑ i : Fin m, θ i) ≤ 2 * Real.pi ↔ 0 ≤ 2 * Real.pi - ∑ i : Fin m, θ i) ∧ (∀ (α β γ A : ℝ), 0 < A → α + β + γ - Real.pi = A → Real.pi < α + β + γ) ∧ (∀ (V E F : ℕ) (cone : Fin V → ℝ), 3 * F = 2 * E → (∑ v : Fin V, cone v) = (F : ℝ) * Real.pi → (∑ v : Fin V, (2 * Real.pi - cone v)) = 2 * Real.pi * ((V : ℝ) - (E : ℝ) + (F : ℝ)) ∧ ((∀ v, cone v ≤ 2 * Real.pi) → 0 ≤ (V : ℝ) - (E : ℝ) + (F : ℝ)) ∧ ((∀ v, cone v ≤ 2 * Real.pi) → (∃ v, cone v < 2 * Real.pi) → 0 < (V : ℝ) - (E : ℝ) + (F : ℝ))) ∧ (Real.pi / 3 < Real.arccos (1 / 3) ∧ Real.arccos (1 / 3) < 2 * Real.pi / 5 ∧ 5 * Real.arccos (1 / 3) < 2 * Real.pi ∧ 2 * Real.pi < 6 * Real.arccos (1 / 3)) := by sorry

end OMA.S_mo_442283
