import Mathlib

/-!
# Hopf Fibration S³ → S², Coset Quotient S³/S¹ ≃ S², and the Cross-Product Jacobi Identity

Source: https://mathoverflow.net/q/220886 (question body).

The OP compares the geometry of the Hopf fibration `S³ → S³ / S¹ ≅ S²` (every pair of
Hopf fibers is linked, and every triple of oriented fibers carries a coherent orientation
from `S²`) with the Lie algebra axioms on `ℝ³`:
- `(ii)` skew-symmetry `[u, v] + [v, u] = 0`, and
- `(iii)` Jacobi identity `[u, [v, w]] + [v, [w, u]] + [w, [u, v]] = 0`.

We formalize:
1. **Exact Hopf map `h : ℂ² → ℝ³`** (`(z₁, z₂) ↦ (2 Re(z₁ z̄₂), 2 Im(z₁ z̄₂), |z₁|² - |z₂|²)`):
   - exact sphere norm identity `‖h(z₁, z₂)‖² = (|z₁|² + |z₂|²)²` (so `h` maps `S³` into `S²`),
   - exact `S¹` fiber invariance: `h(u · z₁, u · z₂) = h(z₁, z₂)` for all `u ∈ ℂ` with `‖u‖ = 1`,
   - exact fiber characterization: for `(z₁, z₂), (w₁, w₂) ∈ S³`,
     `h(z₁, z₂) = h(w₁, w₂) ↔ ∃ u : ℂ, ‖u‖ = 1 ∧ w₁ = u * z₁ ∧ w₂ = u * z₂`
     (identifying the Hopf cosets `S³ / S¹` with `S²`!),
   - exact surjectivity onto `S²` (every `(x, y, z) ∈ ℝ³` with `x² + y² + z² = 1` lies in
     the image of `S³`).
2. **Exact `ℝ³` cross-product Lie algebra `(ii)` and `(iii)`:**
   - bilinearity,
   - `(ii)` skew-symmetry `u × v + v × u = 0`,
   - `(iii)` Jacobi identity `u × (v × w) + v × (w × u) + w × (u × v) = 0`,
   - Lagrange identity `(u × v) · (u × v) + (u · v)² = ‖u‖² ‖v‖²`,
   - scalar triple product orientation invariance `det(u, v, w) = u · (v × w) = v · (w × u) = w · (u × v)`.

Not formalized: the topological linking number `±1` of two Hopf circles in `S³` or the
braid-group orientation discussion omitted from the truncated post.

Credit: @yhay81
-/

namespace OMA.S_mo_220886

/-- Hopf map `h : ℂ × ℂ → ℝ × ℝ × ℝ`. -/
def hopfMap (z : ℂ × ℂ) : ℝ × ℝ × ℝ :=
  (2 * (z.1 * starRingEnd ℂ z.2).re,
   2 * (z.1 * starRingEnd ℂ z.2).im,
   Complex.normSq z.1 - Complex.normSq z.2)

/-- Squared Euclidean norm on `ℝ³`. -/
def normSq3 (p : ℝ × ℝ × ℝ) : ℝ :=
  p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2

/-- Cross product on `ℝ³`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Dot product on `ℝ³`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

theorem main : ∀ (z w : ℂ × ℂ) (p : ℝ × ℝ × ℝ) (u v x : Fin 3 → ℝ) (t : ℂ), (normSq3 (hopfMap z) = (Complex.normSq z.1 + Complex.normSq z.2) ^ 2) ∧ (Complex.normSq t = 1 → hopfMap (t * z.1, t * z.2) = hopfMap z) ∧ (Complex.normSq z.1 + Complex.normSq z.2 = 1 → Complex.normSq w.1 + Complex.normSq w.2 = 1 → (hopfMap z = hopfMap w ↔ ∃ a : ℂ, Complex.normSq a = 1 ∧ w.1 = a * z.1 ∧ w.2 = a * z.2)) ∧ (normSq3 p = 1 → ∃ q : ℂ × ℂ, Complex.normSq q.1 + Complex.normSq q.2 = 1 ∧ hopfMap q = p) ∧ (cross3 u v + cross3 v u = 0) ∧ (cross3 u (cross3 v x) + cross3 v (cross3 x u) + cross3 x (cross3 u v) = 0) ∧ (dot3 (cross3 u v) (cross3 u v) + dot3 u v ^ 2 = dot3 u u * dot3 v v) ∧ (dot3 u (cross3 v x) = dot3 v (cross3 x u) ∧ dot3 v (cross3 x u) = dot3 x (cross3 u v)) := by sorry

end OMA.S_mo_220886
