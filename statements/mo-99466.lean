import Mathlib

namespace OMA.S_mo_99466

/-!
# Euclidean cone metric axioms and non-uniqueness of geodesics at a positive-curvature apex

Source: https://mathoverflow.net/q/99466 (question body discusses compatible metrics on manifolds
and highlights the Euclidean cone over a round sphere as a metric space that is not smooth at the
apex).

Formalized here are the exact metric axioms and apex singularity geometry of the Euclidean cone
C(X) over any metric space (X, d) with cone distance
d_C((r1, x1), (r2, x2)) = sqrt(r1^2 + r2^2 - 2 r1 r2 cos(min(d(x1, x2), pi))):
(1) nonnegativity, symmetry, radial scaling homogeneity d_C((lam r1, x1), (lam r2, x2)) =
    lam * d_C((r1, x1), (r2, x2)) for lam >= 0, apex distance d_C((0, x), (r, y)) = r, and
    definiteness d_C = 0 iff (r1 = 0 and r2 = 0) or (r1 = r2 and x1 = x2);
(2) exact triangle inequality on C(X) for every metric space (X, d) (via 2D Euclidean realization
    using monotonicity of cos on [0, pi]);
(3) concrete non-smoothness / geodesic branching at the apex: on the circle S^1 of circumference
    pi (deficit angle 2 pi - pi = pi > 0, positive Alexandrov curvature at the apex), the points
    u = (1, 0) and v = (1, pi/2) have distance sqrt(2) and admit two distinct metric midpoints
    m1 = (1/sqrt(2), pi/4) and m2 = (1/sqrt(2), 3 pi/4) (both satisfying d_C(u, m_i) = d_C(m_i, v)
    = sqrt(2)/2).

Not formalized: classification of Busemann G-spaces or Alexandrov curvature >= 1 metrics on
exotic spheres (the open questions discussed in the post).

Credit: @yhay81
-/

noncomputable def coneDist {X : Type} (d : X → X → ℝ) (r1 : ℝ) (x1 : X) (r2 : ℝ) (x2 : X) : ℝ := Real.sqrt (r1 ^ 2 + r2 ^ 2 - 2 * r1 * r2 * Real.cos (min (d x1 x2) Real.pi))

noncomputable def circDistPi (a b : ℝ) : ℝ := min |a - b| (Real.pi - |a - b|)

theorem main : (∀ (X : Type) (d : X → X → ℝ) (r1 r2 lam : ℝ) (x1 x2 : X), (∀ x y, 0 ≤ d x y) → (∀ x y, d x y = d y x) → (∀ x y, d x y = 0 ↔ x = y) → 0 ≤ r1 → 0 ≤ r2 → 0 ≤ lam → 0 ≤ coneDist d r1 x1 r2 x2 ∧ coneDist d r1 x1 r2 x2 = coneDist d r2 x2 r1 x1 ∧ coneDist d 0 x1 r2 x2 = r2 ∧ coneDist d (lam * r1) x1 (lam * r2) x2 = lam * coneDist d r1 x1 r2 x2 ∧ (coneDist d r1 x1 r2 x2 = 0 ↔ (r1 = 0 ∧ r2 = 0) ∨ (r1 = r2 ∧ x1 = x2))) ∧ (∀ (X : Type) (d : X → X → ℝ) (r1 r2 r3 : ℝ) (x1 x2 x3 : X), (∀ x y, 0 ≤ d x y) → (∀ x y, d x y = d y x) → (∀ x y z, d x z ≤ d x y + d y z) → 0 ≤ r1 → 0 ≤ r2 → 0 ≤ r3 → coneDist d r1 x1 r3 x3 ≤ coneDist d r1 x1 r2 x2 + coneDist d r2 x2 r3 x3) ∧ (let u : ℝ × ℝ := (1, 0); let v : ℝ × ℝ := (1, Real.pi / 2); let m1 : ℝ × ℝ := (1 / Real.sqrt 2, Real.pi / 4); let m2 : ℝ × ℝ := (1 / Real.sqrt 2, 3 * Real.pi / 4); m1 ≠ m2 ∧ coneDist circDistPi u.1 u.2 v.1 v.2 = Real.sqrt 2 ∧ coneDist circDistPi u.1 u.2 m1.1 m1.2 = Real.sqrt 2 / 2 ∧ coneDist circDistPi m1.1 m1.2 v.1 v.2 = Real.sqrt 2 / 2 ∧ coneDist circDistPi u.1 u.2 m2.1 m2.2 = Real.sqrt 2 / 2 ∧ coneDist circDistPi m2.1 m2.2 v.1 v.2 = Real.sqrt 2 / 2) := by sorry

end OMA.S_mo_99466
