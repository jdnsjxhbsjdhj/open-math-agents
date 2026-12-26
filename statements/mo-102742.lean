import Mathlib

/-!
# Sectional Curvature of the Product Metric on S^2 x S^2 (Weak Hopf Context)

Source: https://mathoverflow.net/q/102742 (question title, tags, and comments).

The thread concerns the weak Hopf conjecture on compact manifolds with
nonnegative sectional curvature (in particular `S^2 × S^2`, whose standard
product metric has `K >= 0` with zero-curvature mixed 2-planes).

We formalize the exact algebraic sectional-curvature geometry of the standard
product metric on `S^2 × S^2` (embedded with tangent vectors `(u₁, u₂), (v₁, v₂)`
in `ℝ^3 × ℝ^3`):
1. Unnormalized sectional curvature `prodCurv u v = (‖u₁‖² ‖v₁‖² - ⟨u₁, v₁⟩²) +
   (‖u₂‖² ‖v₂‖² - ⟨u₂, v₂⟩²)` is nonnegative for all tangent pairs `(u, v)`
   (Lagrange / Cauchy-Schwarz identity `‖a‖² ‖b‖² - ⟨a, b⟩² = ‖a × b‖² >= 0`).
2. Zero-curvature locus: `prodCurv u v = 0` iff both cross products vanish
   (`u₁ × v₁ = 0` and `u₂ × v₂ = 0`, i.e., both factor projections are linearly
   dependent); in particular, `prodCurv` vanishes identically on every mixed
   2-plane `u = (a, 0), v = (0, b)` with `a ≠ 0, b ≠ 0` (which IS a genuine
   2-plane!).
3. On any pure-factor orthonormal pair `((a, 0), (b, 0))` or `((0, a), (0, b))`
   with `‖a‖ = ‖b‖ = 1` and `⟨a, b⟩ = 0`, `prodCurv = 1` (unit-sphere curvature).
4. Product Euler characteristic: `χ(S^2 × S^2) = χ(S^2) * χ(S^2) = 4` (and more
   generally for `S^{2a} × S^{2b}`, `χ = 4`).

Not stated: existence or non-existence of positively curved Riemannian metrics
on `S^2 × S^2` (the open Hopf conjecture).

Credit: @yhay81
-/

namespace OMA.S_mo_102742

/-- Standard dot product on `ℝ^3`. -/
def dot3 (a b : Fin 3 → ℝ) : ℝ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

/-- Unnormalized sectional curvature of a factor `S^2` on two vectors in `ℝ^3`. -/
def s2Curv (a b : Fin 3 → ℝ) : ℝ :=
  dot3 a a * dot3 b b - dot3 a b ^ 2

/-- Unnormalized sectional curvature of the product metric on `S^2 × S^2`. -/
def prodCurv (u v : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  s2Curv u.1 v.1 + s2Curv u.2 v.2

/-- 3D cross product used in Lagrange's identity. -/
def cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => a 1 * b 2 - a 2 * b 1
  | 1 => a 2 * b 0 - a 0 * b 2
  | 2 => a 0 * b 1 - a 1 * b 0

theorem main : (∀ a b : Fin 3 → ℝ, s2Curv a b = dot3 (cross3 a b) (cross3 a b) ∧ 0 ≤ s2Curv a b ∧ (s2Curv a b = 0 ↔ cross3 a b = 0)) ∧ (∀ u v : (Fin 3 → ℝ) × (Fin 3 → ℝ), 0 ≤ prodCurv u v ∧ (prodCurv u v = 0 ↔ cross3 u.1 v.1 = 0 ∧ cross3 u.2 v.2 = 0)) ∧ (∀ a b : Fin 3 → ℝ, prodCurv (a, 0) (0, b) = 0 ∧ (dot3 a a = 1 → dot3 b b = 1 → dot3 a b = 0 → prodCurv (a, 0) (b, 0) = 1 ∧ prodCurv (0, a) (0, b) = 1)) ∧ ((2 : ℤ) * 2 = 4 ∧ ∀ a b : ℕ, ((1 + (-1 : ℤ) ^ (2 * a)) * (1 + (-1 : ℤ) ^ (2 * b))) = 4) := by sorry

end OMA.S_mo_102742
